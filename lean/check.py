"""Independent, dependency-ordered build and kernel replay of the FixedQuery target."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
from graphlib import TopologicalSorter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                    help="pinned Lake package directory after cache get")
parser.add_argument("--jobs", type=int, default=3, choices=(1, 2, 3, 4),
                    help="Prover processes for independent modules. Use 1 for low memory.")
parser.add_argument("--write", action="store_true", help="refresh theorem registry after successful audit")
args = parser.parse_args()
packages = args.packages.resolve()
build = ROOT / "build"
build.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS="1")
manifest = json.loads(Path("lake-manifest.json").read_text())
version = sp.check_output(["lean", "--version"], text=True).strip()
if Path("lean-toolchain").read_text().strip().split(":v")[-1] != version.split()[2].strip(","):
    raise SystemExit("Incorrect Lean version")
print(version, flush=True)
paths = []
for pkg in manifest["packages"]:
    dep = packages / pkg["name"]
    rev = sp.check_output(["git", "-C", dep, "rev-parse", "HEAD"], text=True).strip()
    if rev != pkg["rev"]:
        raise SystemExit(f"Wrong revision in {pkg['name']}")
    paths.append(dep / ".lake/build/lib/lean")

sp.run([sys.executable, "-I", "-S", "-B", "vendor/check.py"], check=True)
local = sorted(Path("FixedQuery").glob("*.lean"))
upstream = sorted(Path("OAI/NumberTheory/SingleFold").glob("*.lean"))
files = [*local, *upstream, Path("FixedQuery.lean")]
sources = {str(f.with_suffix("")).replace("/", "."): f for f in files}
deps = {m: {line.split()[1] for line in f.read_text().splitlines()
            if line.startswith(("import FixedQuery.", "import OAI."))} for m, f in sources.items()}
if deps["FixedQuery"] != {f"FixedQuery.{f.stem}" for f in local}:
    raise SystemExit("Every local module must occur in the umbrella")
reachable = {"FixedQuery"}
for mod in reversed(tuple(TopologicalSorter(deps).static_order())):
    if mod in reachable:
        reachable.update(deps[mod])
if reachable != set(sources):
    raise SystemExit("Local or vendor module missing from the imported closure")
inputs = files + list(map(Path, ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                "Audit.lean", "check.py", "vendor/check.py",
                                "vendor/manifest.json", "vendor/LICENSE")))
def hashes():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}

before = hashes()
with tempfile.TemporaryDirectory(dir=build) as temp:
    out = Path(temp)
    for directory in {p.parent for p in files}:
        (out / directory).mkdir(exist_ok=True, parents=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *paths]))
    flags = ["lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false"]
    def compile_module(mod):
        f = sources[mod]
        sp.run([*flags, "-o", out / f.with_suffix(".olean"), f], check=True, env=env)
        return mod

    order = TopologicalSorter(deps)
    order.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = set()
        ready = set()
        while order.is_active():
            ready.update(order.get_ready())
            # Minimize idle time on the long dependency chain in SingleFold.
            for mod in sorted(ready, key=lambda x: (not x.startswith("OAI."), x)):
                if len(running) >= args.jobs:
                    break
                ready.remove(mod)
                running.add(pool.submit(compile_module, mod))
            done, running = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                mod = task.result()
                print("Checked", mod, flush=True)
                order.done(mod)
    with (build / "audit.txt").open("w") as log:
        sp.run([*flags, "Audit.lean"], env=env, stdout=log, check=True)
    records = [json.loads(line[6:]) for line in (build / "audit.txt").read_text().splitlines()
               if line.startswith("AUDIT ")]
    rows = sorted(records, key=lambda x: (x["module"], x["name"]))
    if not rows or len(set(r["name"] for r in rows)) != len(rows):
        raise SystemExit("Missing or repeated audit rows")
    print("Replaying from an empty environment", flush=True)
    sp.run(["leanchecker", "--fresh", "-v", "FixedQuery"], env=env, check=True)
    print("Kernel replay passed", flush=True)
if (hashes() != before or sorted(Path("FixedQuery").glob("*.lean")) != local or
        sorted(Path("OAI/NumberTheory/SingleFold").glob("*.lean")) != upstream):
    raise SystemExit("Sources changed during replay")
vendor_count = sum(r["module"].startswith("OAI.") for r in rows)
data = {"files": before, "modules": len(local), "vendor_modules": len(upstream),
        "public_rows": len(rows), "vendor_rows": vendor_count,
        "replay": "leanchecker --fresh -v FixedQuery", "theorems": rows}
payload = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
registry = Path("theorems.json")
if args.write:
    registry.write_text(payload)
elif payload != registry.read_text():
    (build / "actual.json").write_text(payload)
    raise SystemExit("Mismatch against theorems.json. Inspect build/actual.json")
print(f"{len(local)} FixedQuery modules, {len(rows)-vendor_count} public rows. "
      f"{len(upstream)} OpenAI modules, {vendor_count} public rows. All declarations audited.")
