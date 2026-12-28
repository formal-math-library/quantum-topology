# Published site

`build.py` makes the site that GitHub Pages serves. It reads the generated folders `wiki/`, `browse/` and `third_party/` and never changes them, so they can be regenerated freely. `.github/workflows/pages.yml` runs it on every push to `main` that touches them.

## Turning the site on (once)

1. On GitHub: Settings → Pages → Source: GitHub Actions.
2. Unpack `pinnacle-wiki-site.zip` in the top folder of the copy of the repository you push from. It adds `site/` and `.github/workflows/pages.yml` and changes nothing else.
3. Commit and push to `main`. When the run "Publish wiki" is green, the site is at <https://formal-math-library.github.io/quantum-topology/site/>.

If the push came before step 1: Actions → Publish wiki → Run workflow.

After that, every push to `main` that changes the wiki updates the site. Keep these files in the copy you push from.

## Files

- `index.html`: the wiki's page, published at `site/index.html`
- `data.py`: subject list, names, mathematics in `wiki/data` and `wiki/papers`
- `browse.py`: mathematics in `browse/`
- `mathify.py`: plain text to TeX

To try it: `python3 -I site/build.py OUT`, then open `OUT/site/index.html`. Python 3.9 or later, nothing to install.

A new subject appears under "Other subjects" until it is added to `AREAS` in `data.py`. A file that cannot be converted is published as generated. Both give a warning in the Actions log.
