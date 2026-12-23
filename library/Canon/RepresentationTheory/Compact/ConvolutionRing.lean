import Canon.RepresentationTheory.Compact.GroupAlgebra

/-!
# The complex group algebra of a compact group

For a compact group `G` with a Haar measure `μ`, the continuous functions `G → ℂ` form a ring
under pointwise addition and convolution. `ContinuousMap.groupAlgebra μ` is this ring structure
on `C(G, ℂ)`.
-/

noncomputable section

namespace ContinuousMap

open MeasureTheory Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The complex group algebra `ℂ[G]` of a compact group `G` with Haar measure `μ`, as a ring
structure on the continuous functions `G → ℂ`: the sum is pointwise and the product is
convolution, `(f₁ * f₂)(x) = ∫ f₁(x g⁻¹) f₂(g) dμ(g)`, which is the pushforward of `f₁ ⊗ f₂`
under the multiplication `G × G → G` when functions are read as densities against `μ`. A unit
is not part of the structure: an infinite Hausdorff group has none.

See more: fhlt-tqft-compact-lie-groups p.6
Convention: `G` is any compact second countable group, not only a Lie group; on a finite discrete group every function is continuous. `μ` is any Haar measure: rescaling it rescales the product. The topology is that of `C(G, ℂ)`, given by the sup norm. -/
@[instance_reducible]
def groupAlgebra (μ : Measure G) [μ.IsHaarMeasure] : NonUnitalRing C(G, ℂ) :=
  { (inferInstance : AddCommGroup C(G, ℂ)) with
    mul := fun f₁ f₂ => groupConvolution μ f₁ f₂
    left_distrib := fun f₁ f₂ f₃ => groupConvolution_add_right μ f₁ f₂ f₃
    right_distrib := fun f₁ f₂ f₃ => groupConvolution_add_left μ f₁ f₂ f₃
    zero_mul := fun f => groupConvolution_zero_left μ f
    mul_zero := fun f => groupConvolution_zero_right μ f
    mul_assoc := fun f₁ f₂ f₃ => groupConvolution_assoc μ f₁ f₂ f₃ }

end ContinuousMap

end
