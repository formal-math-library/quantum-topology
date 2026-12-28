"""Turn plain-text mathematics (B_k, α⁻¹γα, H_1(M;Z) → Z) into TeX between \\( \\) and \\[ \\].
Wording is never changed: every source character is consumed exactly once, in order (see Run.src)."""
import re,unicodedata as U,html
GREEK=dict(zip('αβγδεζηθικλμνξπρςστυφχψωΓΔΘΛΞΠΣΥΦΨΩϑϕϖϵµ',r'\alpha \beta \gamma \delta \varepsilon \zeta \eta \theta \iota \kappa \lambda \mu \nu \xi \pi \rho \varsigma \sigma \tau \upsilon \varphi \chi \psi \omega \Gamma \Delta \Theta \Lambda \Xi \Pi \Sigma \Upsilon \Phi \Psi \Omega \vartheta \phi \varpi \epsilon \mu'.split()))
REL={'∈':r'\in','∉':r'\notin','∋':r'\ni','→':r'\to','↦':r'\mapsto','≥':r'\geq','≤':r'\leq','⩾':r'\geq','⩽':r'\leq','≠':r'\neq','≅':r'\cong','≃':r'\simeq','≈':r'\approx','≡':r'\equiv','≢':r'\not\equiv','∼':r'\sim','~':r'\sim','⊂':r'\subset','⊆':r'\subseteq','⊃':r'\supset','⊇':r'\supseteq','⊄':r'\not\subset','⊊':r'\subsetneq','≪':r'\ll','≫':r'\gg','≺':r'\prec','≼':r'\preceq','≻':r'\succ','∣':r'\mid','∤':r'\nmid','⊥':r'\perp','⊢':r'\vdash','⊣':r'\dashv','⇒':r'\Rightarrow','⇔':r'\Leftrightarrow','⟺':r'\Longleftrightarrow','←':r'\leftarrow','↔':r'\leftrightarrow','↪':r'\hookrightarrow','↠':r'\twoheadrightarrow','⟶':r'\longrightarrow','⇉':r'\rightrightarrows','⇝':r'\rightsquigarrow','⇢':r'\dashrightarrow','⇀':r'\rightharpoonup','↼':r'\leftharpoonup','≐':r'\doteq','∝':r'\propto','⊲':r'\lhd','⊳':r'\rhd','◁':r'\lhd','▷':r'\rhd','=':'=','<':'<','>':'>','↑':r'\uparrow','↓':r'\downarrow'}
BIN={'×':r'\times','⊗':r'\otimes','⊠':r'\boxtimes','⊕':r'\oplus','⊖':r'\ominus','⊙':r'\odot','⊛':r'\circledast','∘':r'\circ','○':r'\circ','·':r'\cdot','•':r'\bullet','∩':r'\cap','∪':r'\cup','⊔':r'\sqcup','∧':r'\wedge','∨':r'\vee','∖':r'\setminus','−':'-','±':r'\pm','∓':r'\mp','⋊':r'\rtimes','⋉':r'\ltimes','⋈':r'\bowtie','⋆':r'\star','+':'+','/':'/'}
SYM={'∞':r'\infty','∂':r'\partial','∅':r'\emptyset','∇':r'\nabla','∑':r'\sum','∏':r'\prod','∫':r'\int','⋂':r'\bigcap','⋃':r'\bigcup','⋁':r'\bigvee','⋀':r'\bigwedge','∀':r'\forall','∃':r'\exists','ℓ':r'\ell','ℏ':r'\hbar','ħ':r'\hbar','…':r'\dots','⋯':r'\cdots','‖':r'\|','℘':r'\wp','♯':r'\sharp','♭':r'\flat','♮':r'\natural','♠':r'\spadesuit','□':r'\square','†':r'\dagger','∗':r'\ast','Ш':r'\text{Ш}','ı':r'\imath','𝟙':r'\mathbb{1}','¼':r'\tfrac14','½':r'\tfrac12','⅙':r'\tfrac16','√':r'\sqrt','∛':r'\sqrt[3]','∜':r'\sqrt[4]','∴':r'\therefore','°':r'^{\circ}'}
OPEN={'(':'(','[':'[','{':r'\{','⟨':r'\langle ','⟦':r'[\![','⌊':r'\lfloor ','⌈':r'\lceil '}; CLOSE={')':')',']':']','}':r'\}','⟩':r'\rangle ','⟧':r']\!]','⌋':r'\rfloor ','⌉':r'\rceil '}
MATE=dict(zip('([{⟨⟦⌊⌈',')]}⟩⟧⌋⌉'))
SUP=dict(zip('⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱᵏᵐᵗˢʳʲᵀ','0123456789+-=()nikmtsrjT')); SUB=dict(zip('₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₙᵢⱼₖₘₜᵣₛₓₐₑ','0123456789+-=()nijkmtrsxae'))
ACC={'\u0302':r'\hat','\u0304':r'\bar','\u0305':r'\bar','\u0303':r'\tilde','\u0307':r'\dot','\u0308':r'\ddot','\u030c':r'\check','\u20d7':r'\vec','\u0306':r'\breve','\u030a':r'\mathring','\u0338':r'\not'}
FUN=set('log ln dim deg det ker coker tr Tr exp sin cos tan sinh cosh tanh arg gcd lcm id Id Hom End Aut Ext Tor Ind Res Spec Rep Vect Mod Fun Map Lie Out Inn Gal Pic Br Diff Homeo Mod MCG Conf UConf Emb Bord Cob Sym im Im Re sgn sign rk cd vol Vol Area cone Cone ob Ob Obj mor Mor FPdim Irr Inv ord wt lk Lk Arf sl gl so su sp SU SO SL GL PSL PGL PSU Sp Spin Pin CP RP HP Kh KhR HF HFK CF CFK HOMFLY'.split())
STD=set('lim sup inf max min log ln dim deg det ker exp sin cos tan sinh cosh tanh arg gcd'.split())
PROSEFUN=set('im cone Cone sign vol Mod Map so sp Fun Area Br Pin Spin HOMFLY Res Re Lie Diff Inv Irr'.split())
LIEALG={'sl','gl','so','su','sp','psl','osp'}
SHORT=set('in of is be to on by as at an or if it we no so up do us me my he am go vs cf ie eg pp ff st nd rd th ad et al Ko Le Li Ng Lu Wu Xu Yu Ma Hu In On An If It Is To By As At Or We No So Up Do He My Go Of Be Ph Dr'.split())
LABELS=set('Theorem Theorems Conjecture Conjectures Case Cases Part Parts Property Question Condition Conditions Proposition Lemma Corollary Definition Appendix Chapter Section Problem Axiom Table Figure Move'.split())
isw=lambda c:c not in SUP and c not in SUB and c.isalpha() and U.name(c,'').startswith('LATIN') and ord(c)<0x2000 and c!='ı' and c not in 'ħ'
def fancy(c):
    n=U.name(c,'')
    if c in 'ℂℍℕℙℚℝℤ': return r'\mathbb{%s}'%U.normalize('NFKD',c)
    if ord(c)>=0x1d400 or c in 'ℬℰℱℋℐℒℳℛℯℊℴℌℑℜℨℭ':
        b=U.normalize('NFKD',c); f='mathbb' if 'DOUBLE-STRUCK' in n else 'mathfrak' if ('FRAKTUR' in n or 'BLACK-LETTER' in n) else 'mathcal' if 'SCRIPT' in n else 'mathbf' if 'BOLD' in n else 'mathsf' if 'SANS' in n else 'mathit'
        b=GREEK.get(b,b); return '\\%s{%s}'%(f,b)
LONE={**REL,**{k:v for k,v in BIN.items() if k!='•'},**{k:v for k,v in SYM.items() if k not in '…°Ш‖'}}
class A:   # an atom: kind m(ath) w(eak letter) n(umber) t(ext word) o(perator) s(pace) p(unctuation) g(roup)
    __slots__=('k','src','tex','info')
    def __init__(s,k,src,tex=None,info=None): s.k,s.src,s.tex,s.info=k,src,tex,info
def match(s,i):
    st=[]
    for j in range(i,min(len(s),i+900)):
        c=s[j]
        if c in MATE: st.append(MATE[c])
        elif c in CLOSE:
            if not st or (st[-1]!=c and not (st[-1] in ')]' and c in ')]')): return -1     # (0,1] is allowed
            st.pop()
            if not st: return j
    return -1
ENG=set('for all and odd not the any max min with is in or if of as to by on at an a be no are has but its one two set we it so e even every some each where when then over from'.split())
def allmath(s,force=False):
    """TeX for a stretch that is known to be mathematics; English words inside go into \\text."""
    out=[]; ats=atoms(s,True)
    i=0
    while i<len(ats):
        a=ats[i]
        if a.k=='t':
            j=i; w=a.src
            while j+2<len(ats) and ats[j+1].k=='s' and ats[j+2].k=='t': w+=' '+ats[j+2].src; j+=2
            pre=' ' if i and ats[i-1].k=='s' else ''; post=' ' if j+1<len(ats) and ats[j+1].k=='s' else ''
            nb=ats[j+1].src[:1] if j+1<len(ats) else ''
            if j==i and w.isalpha() and w not in ENG and (nb=='(' or w!=w.lower() or len(w)<=3): out.append(w if len(w)<=3 and w.isascii() and nb!='(' else r'\operatorname{%s}'%w); i+=1; continue
            if j==i and not pre and not post and len(w)==2 and w in('it','is','at','as') and len(ats)>1: out.append(w); i+=1; continue
            out.append(r'\text{%s%s%s}'%(pre,w.replace('_',r'\_').replace('^',r'\^{}'),post)); i=j+1; continue
        if a.k=='s': out.append(' ' )
        elif a.k=='p': out.append({'%':r'\%','&':r'\&','#':r'\#','$':r'\$','_':r'\_','|':'|'}.get(a.src,a.src)+(' ' if a.src in ',;' else ''))
        else: out.append(a.tex)
        i+=1
    return re.sub(r'  +',' ',''.join(out)).strip()
def script(s,i,inner):
    """scripts starting at s[i]; returns (tex, next index, kind)"""
    c=s[i]
    for D,k in ((SUP,'^'),(SUB,'_')):
        if c in D:
            j=i
            while j<len(s) and s[j] in D: j+=1
            return ''.join(D[x] for x in s[i:j]),j,k
    if i+1>=len(s): return None
    d=s[i+1]
    if d=='{':
        e=match(s,i+1)
        if e<0: return None
        return allmath(s[i+2:e]),e+1,c
    if d in '([':
        e=match(s,i+1)
        if e<0: return None
        return OPEN[d]+allmath(s[i+2:e])+CLOSE[s[e]],e+1,c
    if d in '*∗#~!' :
        j=i+1
        while j<len(s) and s[j]==d: j+=1
        return {'*':'*','∗':'*','#':r'\#','~':r'\sim','!':'!'}[d]*(j-i-1),j,c
    m=re.match(r"[−\-+±]?(?:\d+(?:/\d+)?|[A-Za-z]+\d*)|[*∗†∘○∨∧♯♭♮+−±∓×•⊥∞′∅⊗ℓ!·-](?![A-Za-z0-9])|[∞ℓ⊥∨∧×]",s[i+1:])
    if m:
        t=m[0]
        q=re.match(r"([a-z]{1,2})[A-Z]$",t)
        if q and s[i+1+len(t):i+2+len(t)] in tuple("_^'′"): t=q[1]      # K_iK_i' is K_i K_i'
        x=t.replace('−','-').replace('±',r'\pm ')
        if re.fullmatch(r'[A-Za-z]{2,}\d*',t): x=r'\mathrm{%s}'%t if (len(t)>2 or t in FUN or t in('op','ab','rt','PL','TL','ev')) else t
        elif len(t)==1 and not t.isalnum(): x={'−':'-','-':'-','+':'+','*':'*','∗':'*','!':'!','′':r'\prime'}.get(t) or BIN.get(t) or SYM.get(t) or REL.get(t) or t
        j=i+1+len(t)
        return x,j,c
    if d=='√' and i+2<len(s): return r'\sqrt{%s}'%(GREEK.get(s[i+2]) or fancy(s[i+2]) or s[i+2]),i+3,c
    if d in GREEK or d in SYM or fancy(d) or d in SUB or d in SUP:
        j=i+2; x=GREEK.get(d) or fancy(d) or SYM.get(d) or SUP.get(d) or SUB.get(d);
        while j<len(s) and s[j] in ACC: x='%s{%s}'%(ACC[s[j]],x); j+=1
        while j<len(s) and s[j] in SUB: x+='_{%s}'%SUB[s[j]]; j+=1
        return x,j,c
    if d in REL or d in BIN and d not in '/+': return REL.get(d) or BIN[d],i+2,c
    b=U.normalize('NFD',d)
    if len(b)==2 and b[1] in ACC and b[0].isascii(): return '%s{%s}'%(ACC[b[1]],b[0]),i+2,c
    return None
HATTED=re.compile(r'(?<![A-Za-z])(?:HFK|HFL|HF|CFK|CFL|CFDA|CFD|CFA|CF|SFH)$')   # HF^(Y) is the hat version, not a power
def tail(s,i,tex,inner,word=False):
    """scripts, primes, stars and attached brackets after a base; returns (tex,next,strong)"""
    strong=False; have=set()
    while i<len(s):
        c=s[i]
        if c in ACC: tex='%s{%s}'%({r'\hat':r'\widehat',r'\tilde':r'\widetilde',r'\bar':r'\overline'}.get(ACC[c],ACC[c]),tex); i+=1; strong=True; continue
        if c=='^' and (re.match(r'\^(?=[\s,.;:)]|$)',s[i:]) or s[i+1:i+2]=='(' and HATTED.search(s[:i])): tex=r'\widehat{%s}'%tex; i+=1; strong=True; continue
        if c in SUP or c in SUB or (c in '_^' and i+1<len(s)):
            r=script(s,i,inner)
            if not r: break
            x,j,k=r
            if k in have or (k=='^' and 'p' in have): tex='{%s}'%tex; have=set()
            tex+='%s{%s}'%(k,x); have.add(k); i=j; strong=True; continue
        if c in "′'" or c=='″':
            if c=="'" and (word or re.match(r"'(s|t|re|ll)\b",s[i:])) : break
            if '^' in have or ('p' in have and s[i-1] not in "′'″"): tex='{%s}'%tex; have=set()
            tex+={'″':"''"}.get(c,"'"); have.add('p'); i+=1; strong=True; continue
        if c in '*∗' and not word and (i+1>=len(s) or not re.match(r"[^\W_⁰-₎]|[⟨\[{\\]|[*∗](?=\w)"+(r"|\(" if s[i-1:i]==')' else ''),s[i+1:i+3]) or s[i+1:i+2] in '-'):
            j=i
            while j<len(s) and s[j] in '*∗': j+=1
            if '^' in have: tex='{%s}'%tex; have=set()
            tex+='^{%s}'%('*'*(j-i)); have.add('^'); i=j; strong=True; continue
        if c in '+−±' and not inner and re.match(r'[+−±](?=[,.;:)]|$|\s+[A-Za-z]{2,}|\s+[⊔⊗⊕])',s[i:]): tex+='{%s}'%BIN[c]; i+=1; strong=True; continue
        if c in '([⟨⟦' or (c=='{' and strong):
            e=match(s,i)
            if e<0: break
            b=s[i+1:e]
            if word and (b in('s','es','ren') or not b): break
            if c=='(' and re.search(r'[A-Za-z]{4,} [A-Za-z]{2,} ',b): break
            tex+=OPEN[c]+allmath(b)+CLOSE[s[e]]; i=e+1; strong=True; have=set(); continue
        break
    return tex,i,strong
def latinrun(w,after):
    """TeX for a run of two or more Latin letters used as mathematics"""
    if re.fullmatch(r'([a-z])[a-z]\1|i?t[A-Z]',w): return w      # ghg^{-1}, e^{itH}
    if w in LIEALG: return r'\mathfrak{%s}'%w
    if w in STD: return '\\'+w+' '
    if w in FUN or len(w)>2 or (w[0].isupper() and len(w)>1 and not w.isupper()) : return r'\operatorname{%s}'%w
    return w
def atoms(s,inner=False):
    s0=s; out=[]; i=0; n=len(s)
    def add(k,j,tex=None,info=None):
        nonlocal i; out.append(A(k,s[i:j],tex,info)); i=j
    while i<n:
        c=s[i]
        if c.isspace():
            j=i
            while j<n and s[j].isspace(): j+=1
            add('s',j); continue
        if c=='\\':
            m=re.match(r'\\(bar|hat|wh|tilde|widecheck|widetilde|widehat|overline|mathcal|mathbb|mathfrak|mathrm|sqrt|check|dot|vec|underline)\s*',s[i:])
            if m:
                j=i+len(m[0])
                if j<n and s[j]=='{' and match(s,j)>0: e=match(s,j); arg=allmath(s[j+1:e]); j=e+1
                elif j<n: arg=GREEK.get(s[j]) or SYM.get(s[j]) or fancy(s[j]) or s[j]; j+=1
                else: arg=''
                m={1:{'wh':'widehat','widecheck':'check'}.get(m[1],m[1])}
                tex,j,_=tail(s,j,'\\%s{%s}'%(m[1],arg),inner); add('m',j,tex); continue
            m=re.match(r'\\([A-Za-z]{2,})',s[i:])
            if m: tex,j,_=tail(s,i+len(m[0]),m[0]+' ',inner); add('m',j,tex); continue
            add('m',i+1,r'\setminus ',info='op'); continue
        if c in '0123456789':
            m=re.match(r'\d+(?:[.,]\d+)*',s[i:]); t=m[0]; j=i+len(t)
            if ',' in t and (inner or not re.fullmatch(r'\d{1,3}(,\d{3})+',t)): t=re.match(r'\d+(?:\.\d+)?',s[i:])[0]; j=i+len(t)
            if not inner and re.match(r'(st|nd|rd|th|d|D|s)(?![\w^_(])',s[j:]): add('t',j+len(re.match(r'[A-Za-z]+',s[j:])[0])); continue
            tex,j2,strong=tail(s,j,t,inner) if j<n and (s[j] in '^_!' or s[j] in SUP) else (t,j,False)
            add('m' if strong else 'n',j2,tex); continue
        m=re.match(r"(?:i\.e|e\.g|a\.e|a\.s|s\.t|w\.r\.t|w\.l\.o\.g|resp|cf|ii\.[a-z])\.?(?![\w^_(])",s[i:]) if c in 'ieaswrc' and not (i and (isw(s[i-1]) or s[i-1].isdigit())) else None
        if m and '.' in m[0]: add('t',i+len(m[0])); continue
        if c in "'’" and i and not s[i-1].isspace():
            m=re.match(r"['’]s(?!\w)",s[i:])
            if m: add('t',i+2); continue
        m=re.match(r"(?:[dlnsjmtcDLNSJMTC]|qu|Qu)['’](?=[^\W\d_]{2,})",s[i:]) if not inner and not (i and isw(s[i-1])) else None
        if m:      # l'équivalence, d'une
            j=i+len(m[0])
            while j<n and isw(s[j]): j+=1
            add('t',j); continue
        m=re.match(r'([ℤℝℕℚ])([≥>≤<])\s?(\d+)(?![\w.])',s[i:])
        if m: add('m',i+len(m[0]),'%s_{%s %s}'%(fancy(m[1]),REL[m[2]],m[3])); continue
        m=re.match(r'([A-Z])∞',s[i:]) if not (i and (isw(s[i-1]))) else None
        if m: tex,j,_=tail(s,i+2,m[1]+r'_{\infty}',inner); add('m',j,tex); continue
        m=re.match(r'\|\|([^|]{1,40}?)\|\|',s[i:]) if c=='|' else None
        if m and not m[1][0].isspace(): tex,j,_=tail(s,i+len(m[0]),r'\|%s\|'%allmath(m[1]),inner); add('m',j,tex); continue
        if s.startswith('sqrt(',i) and not (i and isw(s[i-1])) and match(s,i+4)>0:
            e=match(s,i+4); add('m',e+1,r'\sqrt{%s}'%allmath(s[i+5:e])); continue
        m=re.match(r'(IndCoh|Coh|Kh|Tr|tr|Hom|CS|kEnd|comFrob)_([A-Za-z]+)(?![\w.])',s[i:]) if not (i and (isw(s[i-1]) or s[i-1] in '._')) else None
        if m: tex,j,_=tail(s,i+len(m[0]),(r'k\operatorname{End}' if m[1]=='kEnd' else r'\operatorname{%s}'%m[1])+r'_{%s}'%(m[2] if len(m[2])==1 else r'\mathrm{%s}'%m[2]),inner); add('m',j,tex); continue
        m=re.match(r'(?:coCartesian|nilHecke|biCartesian)(?!\w)',s[i:])
        if m: add('t',i+len(m[0])); continue
        if isw(c):
            m=re.match(r"[^\W\d_]+",s[i:]); j=i
            while j<n and isw(s[j]): j+=1
            w=s[i:j]; acc=j<n and s[j] in ACC
            if acc and len(w)>1: j-=1; w=s[i:j]      # the accent belongs to the last letter only
            base=U.normalize('NFD',w)
            if len(w)==1:
                tex=base[0]
                for x in base[1:]: tex='%s{%s}'%(ACC.get(x,r'\hat'),tex) if x in ACC else tex
                while j<n and s[j] in ACC: tex='%s{%s}'%(ACC[s[j]],tex); j+=1
                if len(base)>1 and base[1] not in ACC: add('t',j); continue
                strong0=len(base)>1 or j>i+1
                # x1, t2, E8: a digit straight after the letter is an index
                m2=re.match(r'\d+(?![\w])',s[j:])
                if m2 and (w.islower() or w not in 'SRCT'): tex+='_{%s}'%m2[0]; j+=len(m2[0]); strong0=True
                elif m2: j+=len(m2[0]); tex+=m2[0];
                tex,j,strong=tail(s,j,tex,inner); add('m' if strong or strong0 else 'w',j,tex,info=w); continue
            if len(w)<=4 and any(x in '\u0302\u0307\u0304\u0303' for x in base) and not re.search('[a-z]ñ|ñ[a-z]|ê|ô|â|î|û|ã|õ',w):
                tex=''.join(('%s{%s}'%(ACC[U.normalize('NFD',y)[1]],U.normalize('NFD',y)[0]) if len(U.normalize('NFD',y))>1 and U.normalize('NFD',y)[1] in ACC else y) for y in w); tex,j,_=tail(s,j,tex,inner); add('m',j,tex); continue
            if j<n and s[j] in "'’" and re.match(r"['’](s|t|re|ll|ve)?(?!\w)",s[j:]) and w not in FUN: j+=len(re.match(r"['’](s|t|re|ll|ve)?",s[j:])[0]); add('t',j); continue
            # Lean identifiers
            m2=re.match(r"[A-Za-z]+[₀-₉]+_[A-Za-z]{2,}[\w']*",s[i:])
            if m2: add('t',i+len(m2[0]),info='code'); continue
            m2=re.match(r"[A-Za-z][\w']*(?:\.[A-Za-z_][\w']*)+|[A-Za-z]{2,}(?:_[A-Za-z]{3,})+[\w']*|[a-z]+[A-Z][a-z]\w{3,}",s[i:])
            if m2 and not re.match(r'[ie]\.[eg]',m2[0]) and not (m2[0].count('.')==1 and re.search(r'\.[A-Z][a-z]',m2[0])): add('t',i+len(m2[0]),info='code'); continue
            if w=='Bn' : tex,j,_=tail(s,j,'B_{n}',inner); add('m',j,tex); continue
            nxt=s[j:j+1]
            if nxt and (nxt in '_^([' or nxt in SUB or nxt in SUP or nxt in '0123456789') and not (nxt in '([' and w.islower() and len(w)>4) and not (nxt=='[' and len(w)>4):
                b=latinrun(w,nxt)
                if nxt in '0123456789':
                    m3=re.match(r'\d+(?!\w)',s[j:])
                    if m3 and w in LIEALG|{'SL','GL','SU','SO'}: tex,j,_=tail(s,j+len(m3[0]),b+'_{%s}'%m3[0],inner); add('m',j,tex); continue
                else:
                    if nxt in '_^' or nxt in SUB or nxt in SUP or w in FUN or any(x.isupper() for x in w) or len(w)<=4:
                        tex,j2,strong=tail(s,j,b,inner,word=nxt=='(')
                        if strong: add('m',j2,tex); continue
            if inner and (w in FUN or len(w)==2 and w not in SHORT and w.isascii()): add('m',j,latinrun(w,nxt)); continue
            if w in FUN and w not in PROSEFUN: add('f',j,latinrun(w,nxt),info=w); continue
            if len(w)==2 and w not in SHORT and w.isascii():
                if re.match(r'[+−](?=[\s,.;:)]|$)',s[j:]): add('m',j+1,latinrun(w,nxt)+'^{%s}'%BIN[s[j]]); continue
                add('2',j,w); continue
            add('t',j); continue
        if c not in GREEK and U.normalize('NFD',c)[0] in GREEK and len(U.normalize('NFD',c))>1:
            b=U.normalize('NFD',c); x=GREEK[b[0]]
            for y in b[1:]: x='%s{%s}'%(ACC.get(y,r'\bar'),x)
            tex,j,_=tail(s,i+1,x,inner); add('m',j,tex); continue
        if c in 'ΣΠ' and re.match(r'.(_\{[^{}]*(=|∈|<|≤|≥)|_\{(edges|vertices|states|faces) )',s[i:]):
            tex,j,_=tail(s,i+1,{'Σ':r'\sum','Π':r'\prod'}[c],inner); add('m',j,tex,info='pre'); continue
        x=GREEK.get(c) or fancy(c) or (SYM.get(c) if c not in '√∛∜' else None)
        if c in '√∛∜':
            j=i+1
            if j<n and s[j] in '({[':
                e=match(s,j);
                if e>0: add('m',e+1,SYM[c]+'{%s}'%allmath(s[j+1:e])); continue
            m=re.match(r'\d+|.',s[j:],re.S); a=m[0] if m else ''
            add('m',j+len(a),SYM[c]+'{%s}'%(GREEK.get(a) or fancy(a) if a and not a.isascii() else a)); continue
        if x:
            j=i+1
            while j<n and s[j] in ACC: x='%s{%s}'%(ACC[s[j]],x); j+=1
            if x[-1].isalpha(): x+=' '
            m2=re.match(r'\d+(?![A-Za-z0-9])',s[j:]) if c in GREEK else None
            if m2: x+='_{%s}'%m2[0]; j+=len(m2[0])
            if c in '…⋯': add('e',j,x); continue
            tex,j,_=tail(s,j,x,inner); add('m',j,tex,info='pre' if c in '∑∏∫∂∀∃' else None); continue
        if s.startswith(':=',i): add('o',i+2,':=',info='='); continue
        if s.startswith('->',i) or s.startswith('=>',i): add('o',i+2,r'\to ' if c=='-' else r'\Rightarrow ',info='→'); continue
        if c=='<' and i+1<n and not s[i+1].isspace():
            m=re.match(r'<([^<>]{1,40})>',s[i:])
            if m and ',' in m[1]: tex,j,_=tail(s,i+len(m[0]),r'\langle %s\rangle '%allmath(m[1]),inner); add('m',j,tex); continue
        if s.startswith('...',i): add('e',i+3,r'\dots '); continue
        if c in REL or c in BIN:
            t=REL.get(c) or BIN[c]
            tex=t+(' ' if t[-1].isalpha() else ''); j=i+1
            if c in '⊗∘→×⋆⊕⊔∪∩⊠∧∼≃≅≡=≤' and j<n and (s[j] in SUB or s[j] in SUP or (s[j] in '_^' and j+1<n)): tex,j,_=tail(s,j,{'⊕':r'\bigoplus','⊔':r'\bigsqcup'}.get(c,t),inner)
            add('o',j,tex,info=c); continue
        if c in '*∗': add('o',i+1,r'\ast ',info='*'); continue
        if c=='-': add('o',i+1,'-',info='-'); continue
        if c=='#': add('o',i+1,r'\#',info='#'); continue
        m=re.match(r'\|([^|⟩⟨]{1,24})⟩|⟨([^|⟩⟨]{1,24})\|(?![^⟨]{1,24}⟩)',s[i:]) if c in '|⟨' else None
        if m: tex,j,_=tail(s,i+len(m[0]),'|%s\\rangle '%allmath(m[1]) if m[1] else '\\langle %s|'%allmath(m[2]),inner); add('m',j,tex); continue
        if c in '|':
            m=re.match(r'\|([^|]{1,60}?)\|(?!\|)',s[i:])
            if m and not re.search(r'\b(?!Aut |Hom |End |Vol |vol |det |dim |Tor |Ext |Mod |Out |Tors |Crit |coker |rank |Pic |Irr )[A-Za-z]{3,} ',m[1]) and not m[1].startswith(' '):
                tex,j,_=tail(s,i+len(m[0]),'|%s|'%allmath(m[1]),inner); add('m',j,tex); continue
            add('o',i+1,r'\mid ' if s[i-1:i]==' ' else '|',info='|'); continue
        if c in SUP or c in SUB or (c in '^_' and i+1<n):
            r=script(s,i,inner)
            if r: tex,j,_=tail(s,r[1],'{{}%s{%s}}'%(r[2],r[0]),inner); add('m',j,tex); continue
        if c in OPEN:
            e=match(s,i)
            if e>0:
                b=s[i+1:e]; sub=atoms(b,True); words=[a for a in sub if a.k=='t']
                ismath=False
                if c in '⟨⟦⌊⌈': ismath=True
                elif c=='{': ismath=True
                elif inner: ismath=not words
                elif c=='[': ismath=not words and (not CITE or bool(re.search(r'[^\d,–\- ]|^[01−-].*,',b)) and len(b)>1)
                else:
                    core=[a for a in sub if a.k not in 'sp']
                    label=re.fullmatch(r"\d+|[a-zA-Z]|[ivx]+|\d+\.\d+|[a-zA-Z]?\d*['′]?",b)
                    ismath=not words and not label and (',' in b or any(a.k in 'mo' for a in core)) and not re.search(r'\d{4}',b)
                    if ismath and not (',' in b or (e+1<n and s[e+1] in '^_·*/⊗×-') or (e+1<n and s[e+1] in SUP) or (i and s[i-1] in '·/×⊗−+)')or (e+1<n and s[e+1].isalnum())): ismath=False   # "(n ≥ 3)" is a parenthesis in the prose
                    L=s[:i].rstrip()[-1:]; N=s[e+1:].lstrip()[:1]; OPS=set(REL)|set(BIN)-{'/','•'}|({'*','∗'} if s[i-2:i]==')*' or s[i-2:i]==')∗' else set())
                    if not words and core and not re.search(r'\d{4}',b) and (L and L in OPS or N and N in OPS) and any(a.k in 'mwon' for a in core) and not (label and not (L and L in OPS) and re.search(r'(^|[.;:,] )$',s[:i])): ismath=True
                    if b in ('−','·','-','∗','−,−','·,·','−, −','·, ·'): ismath=True
                if ismath:
                    tex,j,_=tail(s,e+1,OPEN[c]+allmath(b)+CLOSE[s[e]],inner); add('m',j,tex); continue
            if inner: add('m',i+1,OPEN[c]); continue
            add('p',i+1); continue
        if c in CLOSE and inner: add('m',i+1,CLOSE[c]); continue
        add('p',i+1)
    return out
CITE=False   # in citations, single letters and bracketed numbers are left alone
def runs(s,strongonly=False):
    """split prose into ('t',src) and ('m',src,tex)"""
    a=atoms(s); n=len(a); res=[]; i=0
    def nx(j,d=1):
        j+=d
        while 0<=j<n and a[j].k=='s': j+=d
        return j
    MATH='mwfn2e'
    def op_ok(j):
        """is the operator at j mathematical here?"""
        o=a[j]; l,r=nx(j,-1),nx(j); lm=l>=0 and a[l].k in MATH; rm=r<n and (a[r].k in MATH or (a[r].k=='o' and a[r].info in '−-+±*'))
        sp=(j>0 and a[j-1].k=='s') and (j+1<n and a[j+1].k=='s'); tight=(j>0 and a[j-1].k!='s') and (j+1<n and a[j+1].k!='s')
        if o.info in ('-',):
            if not lm and rm and r==j+1 and a[r].k in 'nmw' and (j==0 or a[j-1].k=='s' or a[j-1].src=='(') and not (r+1<n and a[r+1].k in 'to' and a[r+1].src[0] in '-–' or r+1<n and a[r+1].k=='t'): return True
            return lm and rm and (sp or (tight and (a[r].k in 'nm' and a[l].k in 'wm' or a[l].k in 'wmn2' and a[r].k=='w' and not (r+1<n and a[r+1].k=='t')))) and not (a[l].k=='n' and a[r].k=='n')
        if o.info in '+±−' and rm and a[r].k in 'nm' and r==j+1 and (j==0 or a[j-1].k in 'sp') and not lm: return True
        if o.info in '/+<>|#*~': return lm and rm and not(o.info=='/' and a[l].k==a[r].k=='n' and False)
        if o.info in '−±∓': return rm
        return True
    def isart(j):
        """a letter that is really an English word or a label"""
        x=a[j]
        if x.k!='w': return False
        p,q=nx(j,-1),nx(j)
        if p>=0 and a[p].k=='t' and a[p].src in LABELS: return True
        if x.src in('a','A'):
            if q<n and a[q].k=='o' and op_ok(q) and not(a[q].info in '−±' ): return False
            if q<n and a[q].k=='p' and a[q].src in ',.;:)': return False
            if q<n and a[q].k=='t' and a[q].src in('be','is','denotes','and','or','has','are','acts','to','with','of','as','for','over','in','into','from','itself','by','does','can','on','such','if','then','when','which','that'): return x.src=='a' and a[q].src in('to','of','for','on','with') and False
            return True
        if j>0 and j+1<n and a[j-1].src=='(' and a[j+1].src==')': return True      # a label: (a)
        if q<n and a[q].src=='.' and p>=0 and x.src in 'pn' and nx(q)<n and a[nx(q)].k=='n': return True
        return False
    while i<n:
        x=a[i]
        start=False
        if x.k=='m': start=True
        elif x.k=='w': start=not isart(i) and not strongonly
        elif x.k=='o': start=op_ok(i) and not (x.info in '−±-' and i>0 and a[i-1].k=='t')
        elif x.k in 'nf2e':
            q=nx(i); adj=i+1<n and a[i+1].k in 'mw' and x.k=='n' and not isart(i+1) and not strongonly or (i+1<n and a[i+1].k=='m')
            start=adj or (q<n and a[q].k=='o' and op_ok(q) and not(a[q].info=='-' )) or (x.k=='n' and q<n and a[q].k=='o' and op_ok(q)) or (x.k=='f' and q<n and (a[q].k in 'm' or a[q].k=='w' and not isart(q))) or (x.k=='e' and q<n and a[q].k=='p' and a[q].src==',' and nx(q)<n and a[nx(q)].k in 'mwn')
            if not start and x.k in 'n2w' and q<n and a[q].src==',' and nx(q)<n and a[nx(q)].k=='e': start=True
            if x.k=='f' and x.info in('id','Hom'): start=True
        elif x.k=='p' and x.src==':' : start=False
        if not start: res.append(['t',x.src,x.info]); i+=1; continue
        j=i; last=i
        while True:
            q=j+1
            if q<n and a[q].k in 'mwfn2' and not (a[q].k in 'w2' and a[j].k in 'n' and False): j=last=q; continue           # attached
            q=nx(j)
            if q>=n: break
            if a[j].k=='f' and a[q].k in 'mwf' and not isart(q): j=last=q; continue
            if a[j].info=='pre' and a[q].k in 'mw': j=last=q; continue
            if a[q].k=='o' and op_ok(q):
                r=nx(q)
                if r<n and a[r].k in 'mwnf2e' : j=last=r; continue
                if r<n and a[r].k=='o' and nx(r)<n and a[nx(r)].k in 'mwnf': j=last=nx(r); continue
                if a[q].info in REL or q==j+1 or a[q].info in '⊗×∘·': j=last=q
                break
            if a[j].k=='o' and a[q].k in 'mwnf2e' : j=last=q; continue
            if a[q].k=='p' and a[q].src==',' :
                r=nx(q)
                if r<n and (a[r].k=='e' or (a[j].k=='e' and a[r].k in 'mwn2')): j=last=r; continue
            if a[q].k=='e': j=last=q; continue
            if a[j].k=='e' and a[q].k in 'mwn': j=last=q; continue
            if a[q].k=='p' and a[q].src==':':
                r=nx(q); r2=nx(r) if r<n else n
                if r<n and a[r].k in 'mwn2f' and (a[q-1].k=='s' or (r2<n and a[r2].k=='o' and a[r2].info in '→↪↠⟶↦')) and a[r].k!='n' : j=last=r; continue
            break
        seg=a[i:last+1]; tex=''
        for y in seg:
            tex+=' ' if y.k=='s' else (y.src+' ' if y.k=='p' and y.src==',' else r'\colon ' if y.k=='p' and y.src==':' else y.tex or y.src)
        res.append(['m',''.join(y.src for y in seg),re.sub(r'  +',' ',tex).strip()]); i=last+1
    res2=[]
    for r in res:
        if r[0]=='t' and r[2]!='code' and r[1] in LONE and not (r[1]=='/' or strongonly and r[1] in '<>+'): res2.append(['m',r[1],LONE[r[1]].strip()])
        else: res2.append(r)
    res=res2; out=[]
    for r in res:
        if out and r[0]=='t' and out[-1][0]=='t' and r[2]!='code' and out[-1][2]!='code': out[-1][1]+=r[1]
        else: out.append(list(r))
    assert ''.join(r[1] for r in out)==s
    return out
def tex(s,strongonly=False,display=False,esc=False,code=False):
    """prose with formulas as TeX. display: put long formulas on their own line. esc: escape for HTML."""
    if not s: return s
    if '\\(' in s or '`' in s:     # already partly typeset, or with code in it
        f=(lambda t:html.escape(t,quote=False)) if esc else (lambda t:t)
        q=re.split(r'(\\\(.*?\\\)|`[^`]*`)',s,flags=re.S)
        if len(q)==1: return f(s)      # an unpaired delimiter: leave it alone
        return ''.join(f(x) if i%2 else tex(x,strongonly,display,esc,code) for i,x in enumerate(q))
    global CITE
    CITE=strongonly; r=runs(s,strongonly); CITE=False; out=''; e=(lambda t:html.escape(t,quote=False)) if esc else (lambda t:t); depth=0; k=0
    while k<len(r):
        x=r[k]
        if x[0]=='t':
            depth+=x[1].count('(')-x[1].count(')'); out+='<code>%s</code>'%e(x[1]) if code and x[2]=='code' else e(x[1])
        else:
            long=len(x[1])>46 and depth<=0 and re.search(r'[=<>≤≥≅≃→∈⊂]',x[1])
            if display and long:
                p=''
                if k+1<len(r) and r[k+1][0]=='t':
                    m=re.match(r'[.,;:]',r[k+1][1])
                    if m: p=m[0]; r[k+1][1]=r[k+1][1][1:]
                out=out.rstrip()+' \\['+e(x[2]+p)+'\\] '
            else: out+='\\('+e(x[2])+'\\)'
        k+=1
    return out
# --- numbered conditions become lists
SEQ=[[str(i) for i in range(1,30)],list('abcdefghijklmnop'),['i','ii','iii','iv','v','vi','vii','viii','ix','x','xi','xii'],list('ABCDEFGH')]
def items(s):
    """find '(1) … (2) … (3) …'; returns (before,[(label,text)],after) or None"""
    best=None
    for seq in SEQ:
        pos=[]; at=0
        for lab in seq:
            m=None
            for q in re.finditer(r"(?:(?<=[.;:,] )|(?<=\band )|(?<=\bor )|^|(?<=— ))\(%s\) (?!and\b|or\b|to\b|holds?\b|is\b|are\b|implies\b|follows\b|below\b|above\b|through\b|for (?:all|every) of)(?=[\S])"%re.escape(lab),s[at:]):
                pre=s[:at+q.start()]
                if re.search(r"(?:\([\w]+\)|conditions?|items?|parts?|statements?|properties|axioms?|cases?|in|of|from|by|with|under|and|or|that)[, ]*(?:and |or )?$",pre) and not re.search(r"[;:,.] (?:and |or )?$",pre): continue
                if re.search(r"\(\w+\),? (?:and |or )?$",pre): continue
                m=q; break
            if not m: break
            pos.append((at+m.start(),at+m.end(),lab)); at=at+m.end()
        if len(pos)>=2 and (best is None or pos[0][0]<best[0][0]): best=pos
    if not best: return None
    out=[]
    for k,(a,b,lab) in enumerate(best):
        if k+1<len(best): out.append((lab,s[b:best[k+1][0]].strip())); continue
        rest=s[b:]; end=lastitem(rest)
        out.append((lab,rest[:end].strip())); after=rest[end:].strip()
    return s[:best[0][0]].strip(),out,after
def lastitem(rest):
        """where the last item of a list stops: after its first sentence, not counting a run-in head or a 'Let …' sentence"""
        d=0; at=0
        for m in re.finditer(r'[()\[\]{}]|[.](?= +[A-Z“‘(Α-Ω])',rest):
            c=m[0]
            if c in '([{': d+=1
            elif c in ')]}': d-=1
            elif d<=0 and not re.search(r'\b(?:resp|cf|e\.g|i\.e|p|pp|Thm|Prop|Def|vs|St)$',rest[:m.start()]):
                x=rest[at:m.start()].strip(); at=m.end()
                if len(x.split())<=3 or re.match(r'(?:Let|Suppose|Assume|Fix|Given|Write|Put|Set|Define|Denote|Consider|There (?:is|are)|If)\b(?!.*\bthen\b)',x): continue
                return m.end()
        return len(rest)
HEAD=re.compile(r'(?:(?<=[.;:)] )|^)(Theorem|Definitions?|Conventions?|Notation|Setup|Set-up|Statement|Conclusion|Claim|Conjecture|Hypotheses|Assumptions|Background|Terminology)([.:]) (?=[A-Z(Α-Ω]|\()')
def block(s,**k):
    return re.sub(r'\*\*([^*<>]{2,60}?)\*\*',r'<b>\1</b>',block0(re.sub(r'\*\*([A-Z][^*\n]{2,60}?[.:])\*\*',r'\1',s) if False else s))
def block0(s):
    """HTML for one statement: paragraphs, run-in heads, lists, displays"""
    out=''
    for para in re.split(r'\n\s*\n',s):
        cut=[m.start() for m in HEAD.finditer(para)]; parts=[para[a:b] for a,b in zip([0]+cut,cut+[len(para)])] if cut else [para]
        for p in parts:
            p=p.strip()
            if not p: continue
            m=HEAD.match(p); h=''
            if m: h='<b>%s%s</b> '%(m[1],m[2]); p=p[m.end():]
            out+=body(p,h)
    return out
def bullets(p,h,t):
    for mark in (r'(?:^|\s)• ',r'(?:^|(?<=[.;:,])|(?<=[a-z]{4})(?= - [\[(][^;]*; - ))\s+- (?=\S)',r'(?:^|\n)- '):
        q=re.split(mark,p)
        if len(q)>=3:
            e=lastitem(q[-1]); after=q[-1][e:].strip(); q[-1]=q[-1][:e]
            return ('<p>%s%s</p>'%(h,t(q[0].strip())) if q[0].strip() or h else '')+'<ul>'+''.join('<li>%s</li>'%t(x.strip()) for x in q[1:])+'</ul>'+(body(after) if after else '')
def body(p,h=''):
    t=lambda x:tex(x,display=True,esc=True,code=True)
    it=items(p); b=bullets(p,h,t)
    if b and (not it or it[0] is not None and p.find('• ')>=0 and p.find('• ')<p.find('(%s) '%it[1][0][0])): return b
    if it and b: b=None
    if not it: return '<p>%s%s</p>'%(h,t(p)) if p or h else ''
    a,L,z=it; o='<p>%s%s</p>'%(h,t(a)) if a or h else ''
    o+='<ul class="conds">'
    for lab,x in L:
        n=items(x); o+='<li><span class="lab">(%s)</span> %s</li>'%(lab,t(x) if not n else body(x))
    return o+'</ul>'+(body(z) if z else '')
