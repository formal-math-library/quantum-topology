/-
Full twists of links in a solid cylinder.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Links2.CylinderTwist.Basic

/-!
# Full twists of links

The strands of a link that run through a disc are given some full twists.

## Main definition

* `Published2.CylinderTwist.twistedLink`: a link with full twists on the strands in a solid
  cylinder.

Surgery on the boundary circle of the disc, as a component with framing `±1` of a framed link, is
`Kirby.IsFennRourkeBlowDown`.
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.CylinderTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {c : ℂ × ℝ → M} {φ : ℝ → ℝ}

variable (I c) in
/-- The map `c` is a smooth embedding of `ℂ × ℝ` as an open subset of the manifold `M`. -/
def IsCylinder : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) I ∞ c ∧ Function.Injective c

/-- A smooth embedding as an open subset is an open embedding. -/
theorem IsCylinder.isOpenEmbedding (hc : IsCylinder I c) : IsOpenEmbedding c :=
  hc.1.isLocalHomeomorph.isOpenEmbedding_of_injective hc.2

/-- A twist is a local diffeomorphism at the points of a link that misses the wall. -/
private theorem isLocalDiffeomorphAt (hc : IsCylinder I c) (hφ : IsProfile φ) (k : ℤ)
    (L : Knot.Link I M n) {i : Fin n} {t : ℝ} (hL : L i t ∉ c '' (sphere 0 1 ×ˢ Icc 0 1)) :
    IsLocalDiffeomorphAt I I ∞ (twistMap hc.isOpenEmbedding φ k) (L i t) :=
  have := L.t2Space
  isLocalDiffeomorphAt_twistMap hc.isOpenEmbedding hc.1 hφ hL

/-- The link obtained from the link `L` in the manifold `M` by **`k` full twists** on the strands in
the solid cylinder `c (D × [0, 1])`, `D` the closed unit disc.  The link runs through the top and
the bottom of the cylinder but misses its wall `c (∂D × [0, 1])`; the strands in the cylinder are
turned about its axis, a strand `c (x, t)` becoming `c (exp (2π i k φ(t)) x, t)`, and the rest of
the link stays where it is.  So `L` is twisted `k` times along the disc `c (D × {0})`, whose
boundary is an unknot in the complement of `L`.

See more: kegel-legendrian-knot-complement p.4 ; kegel-legendrian-knot-complement p.3
Convention: the link of the source is `L` with the boundary circle of the disc as a further component, which the twist leaves in place; any manifold instead of the 3-sphere; `k > 0` turns counterclockwise in `D` as `t` grows, so it gives right-handed twists where `c` preserves the orientation. -/
noncomputable def twistedLink (hc : IsCylinder I c) (hφ : IsProfile φ) (k : ℤ)
    (L : Knot.Link I M n) (hL : ∀ i t, L i t ∉ c '' (sphere 0 1 ×ˢ Icc 0 1)) : Knot.Link I M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i t :=
    haveI := L.t2Space
    (twist hc.isOpenEmbedding hφ k ⟨L i t, hL i t⟩ : M)
  contMDiff' i t := (isLocalDiffeomorphAt hc hφ k L (hL i t)).contMDiffAt.comp t (L.contMDiff i t)
  periodic' i t := congrArg (twistMap _ φ k) (L.periodic i t)
  mfderiv_ne_zero' i t := mfderiv_comp_ne_zero (isLocalDiffeomorphAt hc hφ k L (hL i t))
    ((L.contMDiff i).mdifferentiable (by simp) t) (L.mfderiv_ne_zero i t)
  injective' _ _ _ _ h := L.injective (twistMap_injective _ h)

end Published2.CylinderTwist
