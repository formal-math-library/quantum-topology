/-
Framed immersed Whitney discs.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Framed immersed Whitney discs

Two meetings of two sheets in a 4-manifold are paired by a Whitney disc: an immersed disc whose
boundary runs from one meeting to the other along the first sheet and back along the second, with
a normal vector field tangent to one sheet and normal to the other along the boundary.  Such a
framed disc is the same as an immersed copy of a model, a neighbourhood of the bigon between a
plane and a bent plane meeting it twice, in which the two sheets are the two planes.

The model space has coordinates `((t, u, v), r)`.  The plane is `v = 0`, `r = 0`, the bent plane is
`u = 0`, `r = t² - 1`, and the bigon is `t² - 1 ≤ r ≤ 0` in the plane `u = v = 0`; its corners
are `t = ±1`.

## Main definitions

* `TopologicalFour.WhitneyDisc IA IB I f k p p'`: the framed immersed Whitney discs pairing the
  meetings `p`, `p'` of `f` and `k`.
* `TopologicalFour.WhitneyDisc.core`: the image of the bigon.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA) {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A **framed immersed Whitney disc** pairing the meetings `p = (x, y)` and `p' = (x', y')` of
the maps `f` and `k` of two surfaces in the 4-manifold `M`.  It is a map `toFun` of the model
space, a local diffeomorphism on an open set `domain` around the bigon, which is injective near
the two arcs bounding the bigon, together with smooth parametrisations `stripA`, `stripB` of
neighbourhoods of arcs in the two surfaces, carrying the corner `t = 1` to `x`, `y` and the
corner `t = -1` to `x'`, `y'`, in which `f` is `toFun` on the plane and `k` is `toFun` on the
bent plane.  The disc is the image of the bigon, and may meet itself and the surfaces.

See more: cot-knot-concordance-whitney p.53
Convention: the framing (normal field tangent to one sheet along one arc, normal to the other along the other) is given by the immersed model it exponentiates to; corners and arcs are straight in the model, the first map is the plane; for one map take `k = f`, disjointness of the strips being extra. -/
structure WhitneyDisc (f : A → M) (k : B → M) (p p' : A × B) where
  /-- The immersed model. -/
  toFun : (ℝ × ℝ × ℝ) × ℝ → M
  /-- The open set around the bigon on which the model is immersed. -/
  domain : Set ((ℝ × ℝ × ℝ) × ℝ)
  /-- The strip of the first surface, parametrised by `(t, u)`. -/
  stripA : OpenPartialHomeomorph (ℝ × ℝ) A
  /-- The strip of the second surface, parametrised by `(t, v)`. -/
  stripB : OpenPartialHomeomorph (ℝ × ℝ) B
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The bigon lies in the domain. -/
  bigon_subset : ∀ t r : ℝ, t ^ 2 - 1 ≤ r → r ≤ 0 → ((t, 0, 0), r) ∈ domain
  /-- The model is a local diffeomorphism on the domain. -/
  isLocalDiffeomorphAt : ∀ z ∈ domain,
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) I ∞ toFun z
  /-- The model is injective near the boundary of the bigon. -/
  exists_injOn : ∃ V, IsOpen V ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, ((t, 0, 0), 0) ∈ V ∧ ((t, 0, 0), t ^ 2 - 1) ∈ V) ∧ InjOn toFun V
  /-- The first strip is smooth. -/
  contMDiffOn_stripA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IA ∞ stripA stripA.source
  /-- The inverse of the first strip is smooth. -/
  contMDiffOn_stripA_symm : ContMDiffOn IA 𝓘(ℝ, ℝ × ℝ) ∞ stripA.symm stripA.target
  /-- The second strip is smooth. -/
  contMDiffOn_stripB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IB ∞ stripB stripB.source
  /-- The inverse of the second strip is smooth. -/
  contMDiffOn_stripB_symm : ContMDiffOn IB 𝓘(ℝ, ℝ × ℝ) ∞ stripB.symm stripB.target
  /-- The first strip contains the arc between the corners. -/
  arcA_subset : ∀ t ∈ Icc (-1 : ℝ) 1, (t, 0) ∈ stripA.source
  /-- The second strip contains the arc between the corners. -/
  arcB_subset : ∀ t ∈ Icc (-1 : ℝ) 1, (t, 0) ∈ stripB.source
  /-- The first strip starts and ends at the first points of the meetings. -/
  cornerA : stripA (1, 0) = p.1 ∧ stripA (-1, 0) = p'.1
  /-- The second strip starts and ends at the second points of the meetings. -/
  cornerB : stripB (1, 0) = p.2 ∧ stripB (-1, 0) = p'.2
  /-- On the first strip the first map is the model on the plane. -/
  eq_plane : ∀ a ∈ stripA.source,
    ((a.1, a.2, 0), 0) ∈ domain ∧ f (stripA a) = toFun ((a.1, a.2, 0), 0)
  /-- On the second strip the second map is the model on the bent plane. -/
  eq_bentPlane : ∀ b ∈ stripB.source,
    ((b.1, 0, b.2), b.1 ^ 2 - 1) ∈ domain ∧ k (stripB b) = toFun ((b.1, 0, b.2), b.1 ^ 2 - 1)

variable {IA IB I}

/-- The Whitney disc itself: the image of the bigon. -/
def WhitneyDisc.core {f : A → M} {k : B → M} {p p' : A × B}
    (W : WhitneyDisc IA IB I f k p p') : Set M :=
  W.toFun '' {z | z.1.2 = 0 ∧ z.1.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0}

end TopologicalFour
