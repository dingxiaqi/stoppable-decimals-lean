"""Check the source snapshot and rebuild each proof in a temporary directory."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,tempfile

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--mathlib",type=Path,help="path to a prebuilt Mathlib checkout")
parser.add_argument("--lean",default="lean",help="Lean executable")
args=parser.parse_args()
def reject(s):raise SystemExit(s)
for row in (root/"SHA256SUMS").read_text(encoding="utf8").splitlines():
    digest,name=row.split("  ",1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
        reject("Source checksum mismatch: "+name)

lock=json.loads((root/"lake-manifest.json").read_text(encoding="utf8"))
packages=root/".lake"/"packages"
if args.mathlib:
    lib=args.mathlib.resolve()
    packages=lib/".lake"/"packages"
else:
    lib=packages/"mathlib"
paths=[]
for entry in lock["packages"]:
    dep=lib if entry["name"]=="mathlib" else packages/entry["name"]
    if not dep.is_dir():reject(f"Missing checkout {dep.name}. Follow the setup in README.md.")
    if not args.mathlib:
        actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=dep,text=True).strip()
        if actual!=entry["rev"]:reject("Wrong dependency revision for "+dep.name)
    paths.append(dep/".lake"/"build"/"lib")
if not (lib/".lake/build/lib/Mathlib/Data/Real/Hyperreal.olean").is_file():
    reject("Build Mathlib.Data.Real.Hyperreal first.")
if args.mathlib:
    print("External cache mode. Dependency git revisions are not checked.")
version=subprocess.check_output([args.lean,"--version"],cwd=root,text=True).strip()
print(version,flush=True)
if "version 4.12.0," not in version:reject("Wrong Lean toolchain.")
seen=set()
count=0
allowed={"propext","Classical.choice","Quot.sound"}
with tempfile.TemporaryDirectory(prefix="stopdigits-") as tmp:
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tmp,*paths])))
    def check(file):
        global count
        if file in seen:return
        text=(root/file).read_text(encoding="utf8")
        for name in re.findall(r"^import (Hyper\.\w+)",text,re.M):
            check(name.replace(".","/")+".lean")
        seen.add(file)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",text):
            reject("Disallowed declaration or tactic in "+file)
        names=re.findall(r"^theorem\s+(\w+)",text,re.M)
        audits=re.findall(r"^#print axioms\s+(\w+)",text,re.M)
        if sorted(names)!=sorted(audits) or (file.startswith("Hyper/") and not names):
            reject("Missing axiom checks in "+file)
        target=Path(tmp)/Path(file).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True,parents=True)
        r=subprocess.run([args.lean,"-o",target,file],cwd=root,env=env,
                         encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode or "warning:" in r.stdout or "sorryAx" in r.stdout:
            reject(file+" failed\n"+r.stdout)
        for name in names:
            hit=re.search(r"'[^']*\."+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",r.stdout)
            if not hit or (hit[1] and set(hit[1].split(", ")) - allowed):
                reject("Axiom report failure: "+name)
        if file.startswith("Experiments/"):
            print(r.stdout.strip())
            if "27846 signed decimal cases passed" not in r.stdout or "nested re-use and division across zero passed" not in r.stdout:
                reject("Missing check results")
        print(file,len(names),"theorems",flush=True)
        count+=len(names)
    check("Hyper.lean")
    check("Experiments/UnifiedChecks.lean")
    if any(f.relative_to(root).as_posix() not in seen for f in (root/"Hyper").glob("*.lean")):
        reject("Unlisted formalization module")
print("PASS:",count,"theorem reports checked.")
