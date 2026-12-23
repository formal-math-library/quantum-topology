/-
The group of gauge transformations of the trivial principal bundle of a group of matrices.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Links2.Gauge.RingInverse

/-!
# The group of gauge transformations

Let `M` be a smooth manifold and `G` a group of matrices, given as a submonoid of a real normed
algebra `𝔸`.  The gauge transformations of the trivial principal `G`-bundle over `M`, the smooth
maps from `M` to `G` (`Gauge.GaugeTransformation`), form a group under pointwise multiplication.
The constant maps are the constant gauge transformations.  For a group `G'` that contains `G` the
trivial `G'`-bundle is the extension of the trivial `G`-bundle, and gauge transformations and
connections of the one extend to the other.

## Main definitions

* `Published2.GaugeTheory.gaugeGroup I M G`: the group of gauge transformations.
* `Published2.GaugeTheory.constantGauge I M a ha ha'`: the constant gauge transformation `a`.
* `Published2.GaugeTheory.extendGauge h g`: the extension of a gauge transformation to a larger
  structure group.
* `Published2.GaugeTheory.extendConnection h A`: the extension of a connection to a larger
  structure group.
-/

noncomputable section

namespace Published2.GaugeTheory

open Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

private theorem gauge_ext {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {G : Submonoid 𝔸} {g g' : GaugeTransformation I M G}
    (h : g.toFun = g'.toFun) : g = g' := by
  cases g
  cases g'
  congr

/-- The **group of gauge transformations** of the trivial principal `G`-bundle over the manifold
`M`, for a group `G` of matrices: the smooth maps `g` from `M` to `G`, with the product
`x ↦ g x * g' x`, the constant map `1` as neutral element and the inverse `x ↦ (g x)⁻¹`.

See more: freed-classical-chern-simons p.8
Convention: on the trivial bundle, where a gauge transformation is a map to the group and composition is the pointwise product; inverses are Mathlib's `Ring.inverse`, taken only at invertible elements; the algebra is complete, as algebras of matrices are, so that the inverse of a smooth map is smooth. -/
@[reducible] def gaugeGroup [CompleteSpace 𝔸] (G : Submonoid 𝔸) :
    Group (GaugeTransformation I M G) where
  mul g g' :=
    { toFun := fun x => g x * g' x
      smooth' := contDiff_mul.comp_contMDiff (g.smooth'.prodMk_space g'.smooth')
      mem' := fun x => G.mul_mem (g.mem' x) (g'.mem' x)
      isUnit' := fun x => (g.isUnit' x).mul (g'.isUnit' x)
      inverse_mem' := fun x => by
        rw [ringInverse_mul_of_isUnit (g.isUnit' x) (g'.isUnit' x)]
        exact G.mul_mem (g'.inverse_mem' x) (g.inverse_mem' x) }
  one :=
    { toFun := fun _ => 1
      smooth' := contMDiff_const
      mem' := fun _ => G.one_mem
      isUnit' := fun _ => isUnit_one
      inverse_mem' := fun _ => by rw [Ring.inverse_one]; exact G.one_mem }
  inv g :=
    { toFun := fun x => Ring.inverse (g x)
      smooth' := contMDiff_ringInverse g.smooth' g.isUnit'
      mem' := g.inverse_mem'
      isUnit' := fun x => (g.isUnit' x).ringInverse
      inverse_mem' := fun x => by
        rw [ringInverse_ringInverse_of_isUnit (g.isUnit' x)]
        exact g.mem' x }
  mul_assoc g g' g'' := gauge_ext (funext fun x => mul_assoc (g x) (g' x) (g'' x))
  one_mul g := gauge_ext (funext fun x => one_mul (g x))
  mul_one g := gauge_ext (funext fun x => mul_one (g x))
  inv_mul_cancel g := gauge_ext (funext fun x => Ring.inverse_mul_cancel (g x) (g.isUnit' x))

variable {G : Submonoid 𝔸}

/-- The **constant gauge transformation** `x ↦ a` of the trivial principal `G`-bundle over the
manifold `M`, for an element `a` of the group `G` of matrices.

See more: kronheimer-mrowka-unknot-detector p.21
Convention: the element is given as an invertible element of the algebra that lies in `G` together with its inverse; the source takes the elements `1` and `-1` of the centre of `SU(2)`. -/
def constantGauge (a : 𝔸ˣ) (ha : (a : 𝔸) ∈ G) (ha' : (↑a⁻¹ : 𝔸) ∈ G) :
    GaugeTransformation I M G where
  toFun _ := a
  smooth' := contMDiff_const
  mem' _ := ha
  isUnit' _ := a.isUnit
  inverse_mem' _ := by rwa [Ring.inverse_unit]

variable {I M} {G' : Submonoid 𝔸}

/-- The **extension of a gauge transformation** of the trivial principal `G`-bundle to the trivial
principal `G'`-bundle, for a group `G'` of matrices that contains `G`: the gauge transformation
given by the same map to `G ⊆ G'`.

See more: freed-classical-chern-simons p.8
Convention: on the trivial bundle; the inclusion of groups is that of two groups of matrices in one algebra. -/
def extendGauge (h : G ≤ G') (g : GaugeTransformation I M G) : GaugeTransformation I M G' where
  toFun := g
  smooth' := g.smooth'
  mem' x := h (g.mem' x)
  isUnit' := g.isUnit'
  inverse_mem' x := h (g.inverse_mem' x)

/-- The **extension of a connection** on the trivial principal `G`-bundle to the trivial principal
`G'`-bundle, for a group `G'` of matrices that contains `G`: the connection with the same form,
whose values lie in the Lie algebra of `G` and so in that of `G'`.

See more: freed-classical-chern-simons p.9
Convention: on the trivial bundle, where a connection is given by its form on the base; the inclusion of groups is that of two groups of matrices in one algebra. -/
def extendConnection (h : G ≤ G') (A : Connection I M G) : Connection I M G' where
  toFun := A
  smooth' := A.smooth'
  mem_lieAlgebra' x v t := h (A.mem_lieAlgebra' x v t)

end Published2.GaugeTheory
