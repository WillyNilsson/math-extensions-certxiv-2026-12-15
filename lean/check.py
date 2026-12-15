"""Independent, sequential build and kernel replay of the FixedQuery target."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                    help="pinned Lake package directory after cache get")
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

files = [*sorted(Path("FixedQuery").glob("*.lean")), Path("FixedQuery.lean")]
sources = {str(f.with_suffix("")).replace("/", "."): f for f in files}
deps = {m: {line.split()[1] for line in f.read_text().splitlines()
            if line.startswith("import FixedQuery.")} for m, f in sources.items()}
if deps["FixedQuery"] != set(sources) - {"FixedQuery"}:
    raise SystemExit("Every local module must occur in the umbrella")
inputs = files + list(map(Path, ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                "Audit.lean", "check.py")))
def hashes():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}

before = hashes()
with tempfile.TemporaryDirectory(dir=build) as temp:
    out = Path(temp)
    (out / "FixedQuery").mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *paths]))
    flags = ["lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false"]
    for mod in TopologicalSorter(deps).static_order():
        print("Checking", mod, flush=True)
        f = sources[mod]
        sp.run([*flags, "-o", out / f.with_suffix(".olean"), f], check=True, env=env)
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
if hashes() != before:
    raise SystemExit("Sources changed during replay")
data = {"files": before, "modules": len(files) - 1, "public_rows": len(rows),
        "replay": "leanchecker --fresh -v FixedQuery", "theorems": rows}
payload = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
registry = Path("theorems.json")
if args.write:
    registry.write_text(payload)
elif payload != registry.read_text():
    (build / "actual.json").write_text(payload)
    raise SystemExit("Mismatch against theorems.json. Inspect build/actual.json")
print(f"{len(files)-1} modules, {len(rows)} public theorem rows. All local declarations audited.")
