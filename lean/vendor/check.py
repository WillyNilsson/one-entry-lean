"""Check vendored SingleFold sources, optionally replaying the port from a pinned Git checkout."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
source = parser.add_mutually_exclusive_group()
source.add_argument("--source", type=Path, help="Local copy of the upstream lean/ directory")
source.add_argument("--upstream", type=Path, help="Local openai/math Git checkout containing the pinned commit")
parser.add_argument("--root", type=Path, default=HERE.parent, help="Lean project root containing OAI/")
parser.add_argument("--restore", type=Path, help="Also write verified reconstructions into a new directory")
args = parser.parse_args()
if args.restore and not (args.upstream or args.source):
    parser.error("--restore requires --upstream or --source")
data = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
files = data["files"]
local = {p.relative_to(args.root).as_posix() for p in (args.root / "OAI/NumberTheory/SingleFold").rglob("*.lean")}
if local != set(files) - {"LICENSE"}:
    raise SystemExit(f"Unexpected SingleFold file set {local ^ (set(files) - {'LICENSE'})}")


def verify(label, contents, digest):
    if hashlib.sha256(contents).hexdigest() != digest:
        raise SystemExit(f"SHA256 mismatch for {label}")


def reconstruct(path, row):
    src = f"{data['commit']}:{data['upstream_root']}/{path}"
    if args.source:
        contents = (args.source / path).read_bytes()
    else:
        contents = subprocess.check_output(["git", "-C", str(args.upstream), "show", src])
    verify(src, contents, row["source_sha256"])
    oid = hashlib.sha1(f"blob {len(contents)}\0".encode() + contents).hexdigest()
    if oid != row["git_blob"]:
        raise SystemExit(f"Git object mismatch for {src}")
    lines = contents.decode().splitlines(keepends=True)
    for start, end, replacement in reversed(row["edits"]):
        lines[start:end] = [replacement]
    result = "".join(lines).encode()
    verify(path, result, row["port_sha256"])
    return result


rebuilt = {}
for path, row in files.items():
    installed = (HERE if path == "LICENSE" else args.root) / path
    verify(str(installed), installed.read_bytes(), row["port_sha256"])
    if args.upstream or args.source:
        rebuilt[path] = reconstruct(path, row)
if args.restore:
    args.restore.mkdir(parents=True, exist_ok=False)
    for path, contents in rebuilt.items():
        dest = args.restore / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(contents)
print(f"Verified {len(local)} Lean modules and LICENSE. Reconstructed {len(rebuilt)} files from upstream.")
