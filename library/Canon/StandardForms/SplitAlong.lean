/-
Links split along a partition of their components, and split unions of sublinks.
-/
import Canon.Knot.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splittings of a link along a partition of its components

A map `c` on the components of a link sorts them into classes.  The link is split along `c` when
an isotopy brings the classes into pairwise disjoint balls.  A split union of the sublinks of a
link `K` along `c` is a link split along `c` whose class sublinks are those of `K`.

## Main definitions

* `StandardForms.IsSplitAlong L c`: the link `L` of `ℝ³` is split along `c`.
* `StandardForms.IsSplitUnionOfSublinks K c K'`: the link `K'` of the 3-sphere is the split union
  `⊔ K^(a)` of the sublinks of `K` on the fibres of `c`.
-/

open scoped Manifold
open Metric

namespace StandardForms

/-- The link `L` of `ℝ³` is split along the map `c` of its components: it is the split (disjoint)
union of its sublinks on the fibres of `c`.  In full, an isotopy takes `L` to a link `L'` and
there is a closed ball for every value of `c`, the balls of two different values having no point
in common, such that the component `i` of `L'` lies in the ball of the value `c i`.

See more: cdm-vassiliev-book p.59
See more: batson-seed-link-splitting-spectral p.2
Convention: the balls are round closed balls of `ℝ³`; isotopy is `Knot.Link.IsotopicB`, so numbering and orientations are kept; stated for any number of classes, the source's two links being the case of two values; a map with one value imposes nothing. -/
def IsSplitAlong {n : ℕ} {ι : Type*} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : Fin n → ι) : Prop :=
  ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (p : ι → EuclideanSpace ℝ (Fin 3))
    (r : ι → ℝ), L.IsotopicB L' ∧
      (Set.range c).Pairwise (fun a b => Disjoint (closedBall (p a) (r a)) (closedBall (p b) (r b))) ∧
      ∀ i t, L' i t ∈ closedBall (p (c i)) (r (c i))

/-- The link `K'` of the 3-sphere is the split union `⊔ K^(a)` of the sublinks of `K` on the
fibres of `c`, where `K^(a)` is formed by the components `i` with `c i = a`: `K'` is isotopic to
a link of `ℝ³`, the sphere without a point, that is split along `c` and whose sublink on every
fibre is isotopic in the sphere to the sublink of `K` on that fibre.  So the sublinks `K^(a)` are
placed in pairwise disjoint balls.

See more: batson-seed-link-splitting-spectral p.2
Convention: the component `i` of `K'` corresponds to the component `i` of `K`, with its orientation; the balls avoid the pole of the sphere and are round in `ℝ³`; a fibre is listed by any injection with this image, and an empty fibre imposes nothing. -/
def IsSplitUnionOfSublinks {n : ℕ} {ι : Type*}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (c : Fin n → ι)
    (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, K'.IsotopicB L'.toSphere ∧
    IsSplitAlong L' c ∧
      ∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ι), Set.range f = c ⁻¹' {a} →
        (L'.sublink f).toSphere.IsotopicB (K.sublink f)

end StandardForms
