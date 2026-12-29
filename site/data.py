"""wiki/data and wiki/papers: add the subject list, typeset plain mathematics, correct the spelling of names.
Run by build.py.  Lean code, links and file paths are not altered."""
import re,base64,gzip,json,sys,collections,html,shutil
from pathlib import Path
from multiprocessing import Pool
sys.path.insert(0,str(Path(__file__).resolve().parent)); import mathify
C,O=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
NAMES={'Ozsvath':'Ozsváth','Szabo':'Szabó','Muger':'Müger','Teichmuller':'Teichmüller','Poincare':'Poincaré','Juhasz':'Juhász','Stosic':'Stošić',
 'Balagovic':'Balagović','Mirkovic':'Mirković','Kunneth':'Künneth','Schrodinger':'Schrödinger','Bezout':'Bézout','Marino':'Mariño','Marche':'Marché',
 'Crampe':'Crampé','Negut':'Neguț','Plucker':'Plücker','Cech':'Čech',
 'Müller':'Muller'}   # Greg Muller (skein and cluster algebras) has no umlaut
# Werner Müller, of the Cheeger–Müller theorem, does have one
R=re.compile(r'(?<![\w./_\\])(?<!Cheeger[–-])(?<!Cheeger and )('+'|'.join(NAMES)+r')(?![\w/_]|\.\w)')
count=collections.Counter()
def fix(t):
    def f(m): count[m[1]]+=1; return NAMES[m[1]]
    return R.sub(f,t)
SKIP=re.compile(r'(<pre\b.*?</pre>|<code\b.*?</code>|<script\b.*?</script>|<style\b.*?</style>|<!--.*?-->|<[^>]+>)',re.S)
RAW=re.compile(r"[\u0370-\u03ff\u2070-\u209c\u00b2\u00b3\u00b9\u2100-\u214f\u2190-\u21ff\u2200-\u220d\u220f-\u22ff\u27e8\u27e9\U0001d400-\U0001d7ff×]|(?<![\w.])[A-Za-z]{1,3}[_^][\w{*(+−-]|(?<![\w.])[A-Z]\([A-Za-z]")
PIECE=re.compile(r'(<pre\b.*?</pre>|<code\b.*?</code>|<script\b.*?</script>|<style\b.*?</style>|<head\b.*?</head>|<a [^>]*leanonly.*?</a>|<span class="modname">.*?</span>|<!--.*?-->|<[^>]+>)',re.S)
def mathhtml(t):
    """typeset plain mathematics left in the text of an article or paper"""
    out=[]; intro=False
    for i,x in enumerate(PIECE.split(t)):
        if i%2:
            if x.startswith('<p'): intro='class="preamble"' in x or 'class="pre"' in x
            elif x.startswith('</p'): intro=False
            out.append(x); continue
        if x.strip() and (intro or RAW.search(re.sub(r'\\\(.*?\\\)|\\\[.*?\\\]','',x,flags=re.S))) and '\\[' not in x:
            u=html.unescape(x); x=mathify.tex(u,strongonly=bool(re.search(r'\(\d{4}\)|, p\. \d',u)),esc=True)
        out.append(x)
    return ''.join(out)
def fixhtml(t): return mathhtml(''.join(x if i%2 else fix(x) for i,x in enumerate(SKIP.split(t))))
def typeset(j):
    """site.json: statements and notes as HTML with TeX, short strings as text with TeX"""
    t=mathify.tex
    for p in j['pinnacles']:
        p['title']=t(p['title'])
        for r in p['results']:
            r['html']=mathify.block(r['text'])
            if r.get('note'): r['notehtml']=mathify.block(r['note'])
            r['name']=t(r['name'])
            for k in ('source','first'):
                if r.get(k): r[k]=t(r[k],strongonly=True)
    for v in j['volumes']: v['title']=t(v['title']); v['blurb']=t(v['blurb'])
    for p in j['papers'].values(): p['title']=t(p['title'])
    for c in j['chapters'].values():
        c['title']=t(c['title']); c['summary']=t(c['summary'])
        for s in c['secs']: s['t']=t(s['t'])
CODE={'lean','sfile','pfile','code','slug','mods','id','src','refuted','printed','item','paper','vol','papers','chapters','principal'}
def fixjson(x,k=None):
    if isinstance(x,dict): return {a:(b if a in CODE and not isinstance(b,(dict,)) and k!='S' else fixjson(b,a)) for a,b in x.items()}
    if isinstance(x,list): return [fixjson(y,k) for y in x]
    return fix(x) if isinstance(x,str) else x
def subjects(slugs):
    s=(C/'browse/index.html').read_text(encoding='utf-8'); out=[]
    for d in re.findall(r'<details><summary><span class="area">.*?</details>',s,re.S):
        t=html.unescape(re.search(r'class="area">(.*?)</span>',d,re.S)[1]); p=[x for x in re.findall(r'href="p/([^"]+)\.html"',d) if x in slugs]
        if p: out.append({'title':t,'slug':re.sub(r'[^a-z0-9]+','-',t.lower().replace('ü','u')).strip('-'),'pins':p})
    got={p for s in out for p in s['pins']}; rest=sorted(set(slugs)-got)
    if rest: warn('pinnacles with no subject in browse/index.html, listed under Other: '+', '.join(rest)); out.append({'title':'Other','slug':'other','pins':rest})
    return out
AREAS={'Knots and links':['Knots, links and braids','Knot polynomials and skein theory','Knot homologies and categorification','Finite-type invariants'],
 'Manifolds':['Geometry and topology of manifolds','3-manifold invariants','Floer and gauge theory','Character varieties, Teichmüller and cluster theory'],
 'Algebra and categories':['Quantum groups and representation theory','Tensor and fusion categories','Subfactors and planar algebras','Geometric Langlands and geometric representation theory'],
 'Field theory and physics':['Topological field theory and higher categories','Physics: anyons, phases and field theory','Complexity and computation']}
def warn(m): print('::warning::'+m,flush=True)
def arrange(subs):
    by={x['title']:x for x in subs}; out=[{**by.pop(t),'area':a} for a,ts in AREAS.items() for t in ts if t in by]
    new=[t for t in by if t!='Other']
    if new: warn('new subjects, shown under Other subjects until added to AREAS in site/data.py: '+', '.join(new))
    return out+[{**x,'area':'Other subjects'} for x in by.values()]
def pack(t): return base64.b64encode(gzip.compress(t.encode(),mtime=0)).decode()
def unpack(t): return gzip.decompress(base64.b64decode(t)).decode()
def put(rel,new):
    d=O/rel; d.parent.mkdir(parents=True,exist_ok=True)
    if d.is_symlink() or d.exists(): d.unlink()
    if new is None: shutil.copyfile(C/rel,d)
    else: d.write_text(new,encoding='utf-8')
def data(f):
    s=f.read_text(encoding='utf-8'); m=re.search(r'WIKI_DATA\((.*)\)',s,re.S); name,body=json.loads('['+m[1]+']'); new=None
    if name.endswith('.json'):
        j=json.loads(unpack(body))
        if name=='site.json':
            for k in ('volumes','papers','chapters','pinnacles'): j[k]=({a:fixjson(b) for a,b in j[k].items()} if isinstance(j[k],dict) else [fixjson(b) for b in j[k]])
            typeset(j); j['subjects']=arrange(subjects({p['slug'] for p in j['pinnacles']})); new=j
        elif name=='glossary.json':
            g=[[mathify.tex(fix(x[0])) if RAW.search(re.sub(r'\\\(.*?\\\)','',x[0])) else fix(x[0])]+x[1:] for x in j]; new=g if g!=j else None
        if new is not None: new=pack(json.dumps(new,ensure_ascii=False,separators=(',',':')))
    else:
        t=unpack(body) if name.endswith('.txt') else body; u=fixhtml(t)
        if u!=t: new=pack(u) if name.endswith('.txt') else u
    if new is not None: new='WIKI_DATA('+json.dumps(name)+','+json.dumps(new,ensure_ascii=False)+');\n'
    put(f.relative_to(C),new); return new is not None,count
PLAIN=re.compile(r'(\\\(.*?\\\)|<[^>]+>|(?<=, )[A-Z]\. (?=[A-Z][a-z]+(?:,| and ))|#P\b)',re.S)   # not touched: formulas, tags, initials of a name in a list, #P
def abstract(t):
    """the abstract of a paper: typeset the mathematics that is written as plain text"""
    def body(m): return m[1]+''.join(x if i%2 or not x.strip() else mathify.tex(html.unescape(x),esc=True) for i,x in enumerate(PLAIN.split(m[2]))).replace('\\(II_{1}\\)','\\(\\mathrm{II}_{1}\\)')
    return re.sub(r'(class="abstract">)(.*?)(?=</(?:div|p|section)>)',body,t,count=1,flags=re.S)
def paper(f):
    t=f.read_text(encoding='utf-8') if f.suffix=='.html' else None; u=abstract(fixhtml(t)) if t else t
    put(f.relative_to(C),u if u!=t else None); return u!=t,count
def job(a):
    count.clear()
    try: ok,c=(data if a[0]=='d' else paper)(a[1])
    except Exception as e:
        if a[1].name.startswith('site.json'): raise   # the front page needs this one
        warn('%s published unchanged: %r'%(a[1].relative_to(C),e)); put(a[1].relative_to(C),None); return False,{}
    return ok,dict(c)
if __name__=='__main__':
    jobs=[('d',f) for f in sorted((C/'wiki/data').rglob('*.js'))]+[('p',f) for f in sorted((C/'wiki/papers').rglob('*')) if f.is_file()]
    jobs.sort(key=lambda a:-a[1].stat().st_size); total=collections.Counter(); changed=0
    with Pool(4) as pool:
        for ok,c in pool.imap_unordered(job,jobs): changed+=ok; total.update(c)
    print('files changed',changed,'of',len(jobs)); print('names corrected',sum(total.values()),total.most_common())
