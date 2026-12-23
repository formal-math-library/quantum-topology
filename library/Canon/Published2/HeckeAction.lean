import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The action of the Hecke algebra on the invariant vectors

The vectors of a representation of a topological group `G` that an open subgroup `K` fixes are in
general not permuted by `G`. The `K`-bi-invariant functions on `G` with compact support act on them
by convolution.
-/

namespace Published2.HeckeAction

open Function

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) (K : OpenSubgroup G)

/-- The values of the function `h ↦ f(h) ρ(h) v` on the cosets `hK`. -/
private def term (f : (K : Subgroup G).sphericalHeckeAlgebra k)
    (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype)) (y : G ⧸ (K : Subgroup G)) :
    V :=
  Quotient.liftOn' y (fun h => f.1 h • ρ h v.1) fun a b h => by
    have hab := QuotientGroup.leftRel_apply.1 h
    have hf := f.2.2.2 _ hab a
    have hv : ρ (a⁻¹ * b) v.1 = v.1 := v.2 ⟨_, hab⟩
    rw [mul_inv_cancel_left] at hf
    change f.1 a • ρ a v.1 = f.1 b • ρ b v.1
    rw [hf, ← hv, ← Module.End.mul_apply, ← map_mul, hv, mul_inv_cancel_left]

private theorem finite_support_term (f : (K : Subgroup G).sphericalHeckeAlgebra k)
    (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype)) :
    (support (term ρ K f v)).Finite := by
  have hc : IsCompact ((QuotientGroup.mk : G → G ⧸ (K : Subgroup G)) '' tsupport f.1) :=
    IsCompact.image f.2.1.1 QuotientGroup.continuous_mk
  refine (isCompact_iff_finite.1 hc).subset fun y hy => ?_
  induction y using QuotientGroup.induction_on with
  | H h =>
    refine ⟨h, subset_tsupport _ fun h0 => hy ?_, rfl⟩
    change f.1 h • ρ h v.1 = 0
    rw [h0, zero_smul]

private theorem sum_term_mem (f : (K : Subgroup G).sphericalHeckeAlgebra k)
    (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype)) :
    ∑ᶠ y, term ρ K f v y ∈ Representation.invariants (ρ.comp (K : Subgroup G).subtype) := by
  intro a
  refine ((ρ a.1).toAddMonoidHom.map_finsum (finite_support_term ρ K f v)).trans
    ((finsum_congr fun y => ?_).trans (finsum_comp_equiv (MulAction.toPerm a.1)))
  induction y using QuotientGroup.induction_on with
  | H h =>
    change ρ a.1 (f.1 h • ρ h v.1) = f.1 (a.1 * h) • ρ (a.1 * h) v.1
    rw [map_smul, f.2.2.1 _ a.2, map_mul, Module.End.mul_apply]

/-- The action of the *Hecke algebra* `H(G, K)`, the functions on `G` with compact support that are
invariant under left and right translation by the open subgroup `K`, on the vectors of the
representation `ρ` of `G` that `K` fixes: `f ⋆ v` is the integral of `f(h) ρ(h) v` over `G`. The
integrand is constant on every coset `hK`, and it vanishes on all but finitely many of them. So the
integral is the sum of its values on the cosets.

See more: frenkel-langlands-loop-groups p.322
Convention: the Haar measure is normalised such that `K` has volume one. -/
noncomputable def action : (K : Subgroup G).sphericalHeckeAlgebra k →ₗ[k]
    Module.End k (Representation.invariants (ρ.comp (K : Subgroup G).subtype)) :=
  LinearMap.mk₂ k (fun f v => ⟨∑ᶠ y, term ρ K f v y, sum_term_mem ρ K f v⟩)
    (fun f g v => Subtype.ext <| by
      refine Eq.trans (finsum_congr fun y => ?_) (finsum_add_distrib (finite_support_term ρ K f v)
        (finite_support_term ρ K g v))
      induction y using QuotientGroup.induction_on with
      | H h => exact add_smul (f.1 h) (g.1 h) (ρ h v.1))
    (fun c f v => Subtype.ext <| by
      refine Eq.trans (finsum_congr fun y => ?_) (smul_finsum' c (finite_support_term ρ K f v)).symm
      induction y using QuotientGroup.induction_on with
      | H h => exact mul_smul c (f.1 h) (ρ h v.1))
    (fun f v w => Subtype.ext <| by
      refine Eq.trans (finsum_congr fun y => ?_) (finsum_add_distrib (finite_support_term ρ K f v)
        (finite_support_term ρ K f w))
      induction y using QuotientGroup.induction_on with
      | H h => exact (congrArg (f.1 h • ·) (map_add (ρ h) v.1 w.1)).trans (smul_add _ _ _))
    (fun c f v => Subtype.ext <| by
      refine Eq.trans (finsum_congr fun y => ?_) (smul_finsum' c (finite_support_term ρ K f v)).symm
      induction y using QuotientGroup.induction_on with
      | H h => exact (congrArg (f.1 h • ·) (map_smul (ρ h) c v.1)).trans (smul_comm _ _ _))

end Published2.HeckeAction
