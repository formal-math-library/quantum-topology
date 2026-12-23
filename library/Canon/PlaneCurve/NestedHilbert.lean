/-
The nested punctual Hilbert schemes of a plane curve germ.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety
import Canon.PlaneCurve.Germ
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Nested punctual Hilbert schemes of a plane curve germ

Let `R = ℂ{x, y}/(f)` be the local ring of a plane curve germ and `𝔪` its maximal ideal.  A point
of the nested punctual Hilbert scheme `C^{[l ≤ l+m]}` is a pair of ideals `J ⊆ I` of `R` of
colengths `l + m` and `l` with `𝔪 I ⊆ J`.  These ideals contain `𝔪^(l+m)`, so the pair is recorded
in the finite-dimensional algebra `R/𝔪^(l+m)`, where it gives a point of a product of two
Grassmannians; this gives the variety structure and the classical topology.

## Main definitions

* `PlaneCurve.nestedPairs f l m`: the pairs `(I, J)`.
* `PlaneCurve.Truncation f N`, `PlaneCurve.truncate f N I`: `R/𝔪^N` and the image of an
  ideal in it.
* `PlaneCurve.nestedHilbertImage f l m N`: the pairs as points of a product of Grassmannians.
* `PlaneCurve.nestedHilbertSpaceAt f l m N`, `PlaneCurve.nestedHilbertSpace f l m`: the space of
  complex points of `C^{[l ≤ l+m]}` with its classical topology.
-/

open Module

namespace PlaneCurve

/-- The points of the **nested punctual Hilbert scheme** `C^{[l ≤ l+m]}` of the germ of `f = 0`:
the pairs `(I, J)` of ideals of `R = ℂ{x, y}/(f)` with `𝔪 I ⊆ J ⊆ I`, `dim R/I = l` and
`dim R/J = l + m`.

See more: ors-hilbert-scheme-plane p.3
Convention: the containments are `𝔪 I ⊆ J ⊆ I`, the larger ideal having colength `l`, as in Oblomkov–Shende's definition (the page prints them with the letters interchanged). -/
def nestedPairs (f : convergentSeries) (l m : ℕ) : Set (Ideal (LocalRing f) × Ideal (LocalRing f)) :=
  {p | p.2 ≤ p.1 ∧ maximalIdeal f * p.1 ≤ p.2 ∧
    Module.rank ℂ (LocalRing f ⧸ p.1) = l ∧ Module.rank ℂ (LocalRing f ⧸ p.2) = (l + m : ℕ)}

/-- The truncated local ring `R/𝔪^N` of the germ, written as the quotient
`ℂ{x, y}/((f) + (x, y)^N)`.

See more: standard textbooks -/
abbrev Truncation (f : convergentSeries) (N : ℕ) : Type :=
  convergentSeries ⧸ (Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N)

/-- The image of an ideal of `R` in `R/𝔪^N`, as a complex subspace.

See more: standard textbooks -/
noncomputable def truncate (f : convergentSeries) (N : ℕ) (I : Ideal (LocalRing f)) :
    Submodule ℂ (Truncation f N) :=
  ((I.comap (Ideal.Quotient.mk (Ideal.span {f}))).map
    (Ideal.Quotient.mk (Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N))).restrictScalars ℂ

/-- The pairs of the nested punctual Hilbert scheme seen in `R/𝔪^N`: the points of the product
of the Grassmannians of subspaces of codimensions `l` and `l + m` of `R/𝔪^N` that are the images
of pairs of `nestedPairs f l m`.

See more: standard textbooks
Convention: defined for every exponent `N`; it is in bijection with the pairs of ideals when `N ≥ l + m`. -/
def nestedHilbertImage (f : convergentSeries) (l m N : ℕ) :
    Set (Grassmannian ℂ (Truncation f N) l × Grassmannian ℂ (Truncation f N) (l + m)) :=
  {W | ∃ p ∈ nestedPairs f l m,
    truncate f N p.1 = W.1.toSubmodule ∧ truncate f N p.2 = W.2.toSubmodule}

/-- The space of complex points of the nested punctual Hilbert scheme `C^{[l ≤ l+m]}`, realised
in `R/𝔪^K` for the exponent `K = max N (l + m)`, the least one from `N` on that serves: the points
of `nestedHilbertImage f l m K`, with the classical topology induced from the product of the two
Grassmannians.

See more: standard textbooks
Convention: a topological space, the variety structure being no part of it. `N` only chooses the presentation: an exponent below `l + m` is replaced by `l + m`, so every value gives the space of the pairs of ideals, up to homeomorphism the same one (test `nestedHilbertSpaceAt_homeomorph`). -/
noncomputable def nestedHilbertSpaceAt (f : convergentSeries) (l m N : ℕ) : TopCat :=
  letI := Grassmannian.classicalTopology ℂ (Truncation f (max N (l + m))) l
  letI := Grassmannian.classicalTopology ℂ (Truncation f (max N (l + m))) (l + m)
  TopCat.of (nestedHilbertImage f l m (max N (l + m)))

/-- The space of complex points of the nested punctual Hilbert scheme `C^{[l ≤ l+m]}` with its
classical topology: the pairs of ideals seen in `R/𝔪^(l+m)`, as a subspace of the product of the
two Grassmannians.  For `m = 0` it is the space of points of the punctual Hilbert scheme of `l`
points.

See more: ors-hilbert-scheme-plane p.3
Convention: a topological space, the variety structure being no part of it (Zariski closedness of the pairs is `IsZariskiClosedPair`, proved separately). It is realised at the exponent `N = l + m`, the least that serves for every germ; a larger one gives a homeomorphic space. -/
noncomputable def nestedHilbertSpace (f : convergentSeries) (l m : ℕ) : TopCat :=
  letI := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) l
  letI := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) (l + m)
  TopCat.of (nestedHilbertImage f l m (l + m))

end PlaneCurve
