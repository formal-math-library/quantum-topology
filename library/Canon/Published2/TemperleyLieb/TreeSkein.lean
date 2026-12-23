/-
The skeins of coloured planar trees.
-/
import Canon.Published2.TemperleyLieb.Fork
import Canon.Published2.TemperleyLieb.HomBasis
import Canon.TemperleyLieb.JonesWenzl

/-!
# Skeins of coloured trees

A coloured planar tree gives an element of the Temperley–Lieb category: an edge of colour `a` stands
for the Jones–Wenzl idempotent on `a` strands, and the strands are joined at the vertices.  The
elements of the trees of one shape with fixed leaves are the tree basis.

## Main definition

* `Published2.TemperleyLieb.ColouredTree.skein k δ t`: the skein of the coloured tree `t`.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

/-- The Jones–Wenzl idempotent on `c` strands as a morphism of the Temperley–Lieb category. -/
noncomputable def clasp (k : Type u) [CommRing k] (δ : k) (c : ℕ) :
    TLCat.obj k δ c ⟶ TLCat.obj k δ c :=
  jonesWenzl k δ c

/-- The **skein of a coloured tree**: every edge of colour `a` is replaced by `a` parallel strands
with the Jones–Wenzl idempotent inserted, and the strands are joined at the vertices.  It is a
morphism of the Temperley–Lieb category from the strands of the root edge to the strands of the
leaves.  The dual basis element, which merges the leaves, is its reflection.

See more: gilmer-masbaum-integral-lattices-tqft p.5
See more: freedman-walker-wang p.10
See more: freedman-walker-wang p.11
Convention: the tree lies in the plane and its root and leaves are open, so the skein is a morphism, not a vector of a handlebody; every colour is allowed, and one without a Jones–Wenzl idempotent at this loop value gets the default value of that idempotent. -/
noncomputable def ColouredTree.skein (k : Type u) [CommRing k] (δ : k) :
    {c n : ℕ} → ColouredTree c n → (TLCat.obj k δ c ⟶ TLCat.obj k δ n)
  | _, _, .edge c => clasp k δ c
  | c, _, .vertex ha hb hc he l r =>
    clasp k δ c ≫ homBasis k δ _ _ (fork ha hb hc he) ≫ tensorLin (l.skein k δ) (r.skein k δ)

end Published2.TemperleyLieb
