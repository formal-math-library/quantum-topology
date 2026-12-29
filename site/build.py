"""Build the published site from the generated folders wiki/, browse/ and third_party/, which are only read.
Usage: python3 -I site/build.py OUT      (OUT must not exist yet)"""
import hashlib,re,shutil,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent; REPO=HERE.parent
BASE='eaa3d0f07c4db83e1fd7f2febb0ecf956a32b163f35dcc0b53c812240819460f'   # sha256 of the generated wiki/index.html that site/index.html was made from
out=Path(sys.argv[1]).resolve()
if out.exists(): sys.exit('%s already exists'%out)
out.mkdir(parents=True)
if hashlib.sha256((REPO/'wiki/index.html').read_bytes()).hexdigest()!=BASE:
    print('::warning::wiki/index.html has changed since site/index.html was made from it; site/index.html is published. Carry the change over, then update BASE in site/build.py.',flush=True)
runs=[subprocess.Popen([sys.executable,'-I','-B',str(HERE/f),str(REPO),str(out)]) for f in ('data.py','browse.py')]
if any([r.wait() for r in runs]): sys.exit('build failed')
for f in (REPO/'wiki').iterdir():   # anything else the generator puts in wiki/
    if f.name not in ('data','papers','index.html'): (shutil.copytree if f.is_dir() else shutil.copy)(f,out/'wiki'/f.name)
shutil.copy(HERE/'index.html',out/'wiki/index.html'); shutil.copytree(REPO/'third_party',out/'third_party')
shutil.move(out/'wiki',out/'site')
(out/'wiki').mkdir()
(out/'wiki/index.html').write_text('<!DOCTYPE html><script>location.replace("../site/"+location.hash)</script><noscript><meta http-equiv="refresh" content="0; url=../site/"></noscript>\n')
(out/'index.html').write_text('<!DOCTYPE html><meta http-equiv="refresh" content="0; url=site/">\n')
for src,dst in ((REPO/'wiki/data',out/'site/data'),(REPO/'wiki/papers',out/'site/papers'),(REPO/'browse',out/'browse')):   # nothing may go missing
    a,b=({p.relative_to(r) for p in r.rglob('*') if p.is_file()} for r in (src,dst))
    if a!=b: sys.exit('%s: files differ: %s'%(src.relative_to(REPO),sorted(map(str,a^b))[:5]))
print('built',out)
