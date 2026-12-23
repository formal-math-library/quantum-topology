#!/usr/bin/env python3
"""Refuse material that must not be published: machine paths, chat and page identifiers, private-drive paths,
e-mail addresses, confidentiality notices, credential-shaped strings, bundled papers, oversized files.

usage: python3 -I tools/scrub_check.py <tree> [--extra PATTERNS.json] [--allow ALLOW.tsv] [--quiet]

Exit status 0 when nothing is found, 1 otherwise. One line per hit: path:line: [rule] excerpt
(only the length of the match on a line where a credential rule matches). File and folder names are checked too, as line 0.
A file of the form WIKI_DATA("name","base64"); is unpacked (base64, gzip) and the unpacked text is checked instead, as is the name;
hits in the unpacked text show the path with the suffix (unpacked), and --allow still matches the plain path.

--extra  a JSON object {rule name: regular expression}: patterns a maintainer keeps outside the repository
         (names of people, names of private services).
--allow  a tab-separated file: path glob, rule name, reason. A hit on a listed path and rule is not reported.
         Without this option no allow file is used.

The patterns below are assembled from fragments so that this file passes its own check.
"""
import base64, fnmatch, gzip, io, json, os, re, sys, zlib

MAX_BYTES = 50 * 1024 * 1024
MAX_UNPACKED = 200 * 1024 * 1024
WIKI_DATA = re.compile(r'\s*WIKI_DATA\("([^"]*)","([A-Za-z0-9+/=]*)"\);\s*')
SKIP_DIRS = {".git"}
SECRET_RULES = {"credential"}  # no excerpt is printed for a line that one of these matches
CONTROL = re.compile(r"[\x00-\x1f\x7f-\x9f]")
BINARY_REFUSED = (".pdf", ".djvu", ".ps", ".epub", ".pyc", ".bak", ".zip", ".tar", ".gz", ".xz", ".7z")

def _p(*parts):
    return "".join(parts)

RULES = {
    "home-path": _p(r"/ho", r"me/[a-z][a-z0-9_-]*|~/", r"claude\b|~/\.", r"claude/projects/[\w-]|/Us", r"ers/[A-Za-z]"),
    "chat-id": _p(r"\b[CDFUG]0[A-Z0-9]{8,}\b|\bDr0[A-Z0-9]{6,}\b"),
    "page-link": _p(r"claude\.", r"ai/|\bartifact/[A-Za-z0-9]{12,}"),
    "uuid": r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b",
    "private-drive": _p(r"\brcl", r"one\b|google-", r"drive:|drive\.goo", r"gle\.com|docs\.goo", r"gle\.com"),
    "e-mail": _p(r"\b[A-Za-z0-9._%+-]+@", r"(?!(example\.(org|com)|[A-Za-z0-9.-]+\.(txt|lean))(?!\.?[\w-]))",
                 r"[A-Za-z0-9-]+(\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b"),
    "notice": _p(r"CONFI", r"DENTIAL|[Dd]o not for", r"ward|for (?!Lean )[A-Z][a-z]+ on", r"ly\b"),
    "ruling-number": _p(r"\b[Rr]ul", r"ing \d+|rulings/in", r"box"),
    "credential": _p(r"xox[bpas]-|sk-a", r"nt-|gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
                     r"Bearer [A-Za-z0-9._-]{20,}|-----BEGIN [A-Z ]*PRIVATE KEY|"
                     r"(?i:api[_-]?key|passw(or)?d|secret[_-]?key)\s*[:=]\s*['\"]?[A-Za-z0-9/+_-]{12,}"),
}

def load_allow(path):
    allow = []
    if path and os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) < 3 or not cols[2].strip():
                sys.exit(f"{path}: every line needs a path glob, a rule and a reason: {line!r}")
            allow.append((cols[0], cols[1]))
    return allow

def allowed(allow, rel, rule):
    return any(fnmatch.fnmatch(rel, g) and r in (rule, "*") for g, r in allow)

def unpack(data):
    """Decode base64 and gunzip; ValueError when the output exceeds MAX_UNPACKED."""
    with gzip.GzipFile(fileobj=io.BytesIO(base64.b64decode(data, validate=True))) as f:
        out = f.read(MAX_UNPACKED + 1)
    if len(out) > MAX_UNPACKED:
        raise ValueError(f"more than {MAX_UNPACKED} bytes")
    return out.decode("utf-8")

def scan(text, rel, compiled, allow, first=1, suffix=""):
    """Print the hits in text, numbering its lines from first, and return how many there are."""
    hits = 0
    active = {k: rx for k, rx in compiled.items() if rx.search(text)}
    for n, line in enumerate(text.split("\n"), first):
        for rule, rx in active.items():
            m = rx.search(line)
            if m and not allowed(allow, rel, rule):
                hits += 1
                if any(k in SECRET_RULES and r.search(line) for k, r in active.items()):
                    print(f"{rel}{suffix}:{n}: [{rule}] {m.end() - m.start()} characters")
                    continue
                a = max(0, m.start() - 30)
                print(f"{rel}{suffix}:{n}: [{rule}] …{CONTROL.sub('?', line[a:m.end() + 30].strip())}…")
    return hits

def main(argv):
    args, extra, allow_path, quiet, i = [], [], None, False, 0
    while i < len(argv):
        a = argv[i]
        if a == "--extra":
            extra.append(argv[i + 1]); i += 1
        elif a == "--allow":
            allow_path = argv[i + 1]; i += 1
        elif a == "--quiet":
            quiet = True
        else:
            args.append(a)
        i += 1
    if len(args) != 1:
        sys.exit(__doc__)
    tree = args[0].rstrip("/")
    rules = dict(RULES)
    for e in extra:
        rules.update(json.load(open(e, encoding="utf-8")))
    allow = load_allow(allow_path)
    compiled = {k: re.compile(v, re.M) for k, v in rules.items()}  # re.M: scan() also searches whole texts
    hits = files = 0
    for root, dirs, names in os.walk(tree):
        rel_root = os.path.relpath(root, tree)
        for d in list(dirs):
            path = os.path.join(root, d)
            hits += scan(d, os.path.relpath(path, tree), compiled, allow, 0)
            if os.path.islink(path):
                hits += 1
                print(f"{os.path.relpath(path, tree)}: [link] symbolic link")
                dirs.remove(d)
            elif d in SKIP_DIRS and rel_root == ".":
                dirs.remove(d)
            elif d in (".git", "__pycache__"):
                hits += 1
                print(f"{os.path.join(rel_root, d)}: [clutter] folder must not be published")
                dirs.remove(d)
        dirs.sort()
        for name in sorted(names):
            path = os.path.join(root, name)
            rel = os.path.relpath(path, tree)
            files += 1
            hits += scan(name, rel, compiled, allow, 0)
            if os.path.islink(path):
                hits += 1
                print(f"{rel}: [link] symbolic link")
                continue
            size = os.path.getsize(path)
            if size > MAX_BYTES and not allowed(allow, rel, "size"):
                hits += 1
                print(f"{rel}: [size] {size} bytes")
            if name.lower().endswith(BINARY_REFUSED) and not allowed(allow, rel, "file-type"):
                hits += 1
                print(f"{rel}: [file-type] not published in this form")
                continue
            try:
                text = open(path, encoding="utf-8").read()
            except UnicodeDecodeError:
                if not allowed(allow, rel, "binary"):
                    hits += 1
                    print(f"{rel}: [binary] not text; list it in the allow file with a reason")
                continue
            suffix = ""
            packed = WIKI_DATA.fullmatch(text)
            if packed:
                hits += scan(packed.group(1), rel, compiled, allow, text.count("\n", 0, packed.start(1)) + 1)
                try:
                    text, suffix = unpack(packed.group(2)), " (unpacked)"
                except (ValueError, OSError, EOFError, zlib.error) as e:
                    if not allowed(allow, rel, "packed"):
                        hits += 1
                        print(f"{rel}: [packed] cannot be unpacked: {e}")
                    continue
            elif _p("H4", "sI") in text and not allowed(allow, rel, "packed"):  # how gzip data begins in base64
                hits += 1
                print(f"{rel}: [packed] gzip data in a file not of the WIKI_DATA form")
            hits += scan(text, rel, compiled, allow, suffix=suffix)
    if not quiet:
        print(f"scrub check: {files} files read, {hits} hits", file=sys.stderr)
    return 1 if hits else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
