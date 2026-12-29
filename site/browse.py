"""browse/: typeset plain mathematics.  Run by build.py."""
import re,sys,html,shutil
from pathlib import Path
from multiprocessing import Pool
sys.path.insert(0,str(Path(__file__).resolve().parent)); import mathify
C,O=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
KEEP=re.compile(r'(<pre\b.*?</pre>|<code\b.*?</code>|<script\b.*?</script>|<style\b.*?</style>|<head\b.*?</head>|<header\b.*?</header>|<[^>]+>)',re.S)
SUBSUP=re.compile(r'<(sub|sup)>([^<]*)</\1>')
def script(m):
    c='_' if m[1]=='sub' else '^'; return c+(m[2] if re.fullmatch(r'[A-Za-z0-9*∗]',m[2]) else '{%s}'%m[2])
CONF="""<script>window.MathJax={tex:{inlineMath:[['\\\\(','\\\\)']],displayMath:[['\\\\[','\\\\]']]},svg:{fontCache:'global'}};</script><script defer src="%sthird_party/mathjax/mathjax.js"></script><style>mjx-container{max-width:100%%;overflow-x:auto;overflow-y:hidden}</style>"""
def page(f):
    try: return convert(f)
    except Exception as e:
        print('::warning::%s published unchanged: %r'%(f.relative_to(C),e),flush=True); d=O/f.relative_to(C); d.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(f,d); return False
BLOB='https://github.com/formal-math-library/quantum-topology/blob/main/'
def links(t):
    """the wiki is published at site/, and the Lean files are not part of the site: link to them on GitHub"""
    t=re.sub(r'(href=")((?:\.\./)+)wiki/',r'\1\2site/',t)
    return re.sub(r'(href=")(?:\.\./)+(library/)',lambda m:m[1]+BLOB+m[2],t)
def convert(f):
    old=f.read_text(encoding='utf-8'); t=links(old); out=[]
    body=re.split(r'((?:<pre\b.*?</pre>|<code\b.*?</code>|<head\b.*?</head>))',t,flags=re.S)
    u=''.join(x if i%2 else SUBSUP.sub(script,SUBSUP.sub(script,x)) for i,x in enumerate(body))
    for i,x in enumerate(KEEP.split(u)):
        if i%2==0 and x.strip():
            y=html.unescape(x); x=mathify.tex(y,strongonly=bool(re.search(r'\(\d{4}\)|, p\. \d|pdf p\.',y)),esc=True)
        out.append(x)
    n=''.join(out)
    if '\\(' in n: n=n.replace('</head>',CONF%('../'*(len(f.relative_to(C).parts)-1))+'</head>',1)
    d=O/f.relative_to(C); d.parent.mkdir(parents=True,exist_ok=True)
    if n!=old: d.write_text(n,encoding='utf-8')
    else: shutil.copyfile(f,d)
    return n!=old
if __name__=='__main__':
    fs=sorted((C/'browse').rglob('*.html')); rest=[f for f in (C/'browse').rglob('*') if f.is_file() and f.suffix!='.html']
    with Pool(6) as p: n=sum(p.imap_unordered(page,fs,chunksize=40))
    for f in rest:
        d=O/f.relative_to(C); d.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(f,d)
    print('pages changed',n,'of',len(fs))
