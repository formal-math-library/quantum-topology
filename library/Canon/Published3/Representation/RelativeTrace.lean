import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Intertwining

/-!
# From `H`-linear to `G`-linear maps

Let `H` be a subgroup of finite index in a group `G`, and let `V` and `W` be representations of `G`.
For an `H`-linear map `f : V → W`, the sum of the conjugates `g f g⁻¹` over representatives `g` of
the left cosets `gH` does not depend on the representatives, and is `G`-linear.

## Main definitions

* `Published3.relativeTrace`: the linear map `Hom_H(V, W) → Hom_G(V, W)`, `f ↦ ∑ g f g⁻¹`.
* `Published3.relativeAverage`: this map divided by the index of `H`.
-/

open Representation

namespace Published3

variable {R G V W : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] (ρ : Representation R G V) (σ : Representation R G W) (H : Subgroup G)

/-- The conjugate `g f g⁻¹` of an `H`-linear map `f`, which depends on the coset `gH` only. -/
def cosetConjugate (f : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) (q : G ⧸ H) :
    V →ₗ[R] W :=
  Quotient.liftOn' q (fun g => σ g ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹) fun a b hab => by
    have h : f.toLinearMap ∘ₗ ρ (a⁻¹ * b) = σ (a⁻¹ * b) ∘ₗ f.toLinearMap :=
      f.isIntertwining' ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩
    calc σ a ∘ₗ f.toLinearMap ∘ₗ ρ a⁻¹
        = σ a ∘ₗ (f.toLinearMap ∘ₗ ρ (a⁻¹ * b)) ∘ₗ ρ b⁻¹ := by
          rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp (ρ _), ← map_mul,
            mul_inv_cancel_right]
      _ = σ b ∘ₗ f.toLinearMap ∘ₗ ρ b⁻¹ := by
          rw [h, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp (σ _),
            ← map_mul, mul_inv_cancel_left, LinearMap.comp_assoc]

private theorem comp_cosetConjugate (f : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype))
    (g : G) (q : G ⧸ H) :
    cosetConjugate ρ σ H f (g • q) ∘ₗ ρ g = σ g ∘ₗ cosetConjugate ρ σ H f q := by
  induction q using QuotientGroup.induction_on with | H a => ?_
  change (σ (g * a) ∘ₗ f.toLinearMap ∘ₗ ρ (g * a)⁻¹) ∘ₗ ρ g = σ g ∘ₗ σ a ∘ₗ f.toLinearMap ∘ₗ ρ a⁻¹
  ext v
  simp [← Module.End.mul_apply, ← map_mul]

/-- The **relative trace map** `Hom_H(V, W) → Hom_G(V, W)` for a subgroup `H` of finite index in the
group `G` and representations `V` and `W` of `G`: it sends an `H`-linear map `f` to the sum of the
maps `g f g⁻¹` over representatives `g` of the left cosets `gH`.

See more: webb-finite-group-rep-theory p.202 -/
noncomputable def relativeTrace [H.FiniteIndex] :
    IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) →ₗ[R] IntertwiningMap ρ σ where
  toFun f :=
    letI := H.fintypeQuotientOfFiniteIndex
    { toLinearMap := ∑ q : G ⧸ H, cosetConjugate ρ σ H f q
      isIntertwining' := fun g => by
        ext v
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply,
          map_sum, ← Equiv.sum_comp (MulAction.toPerm g)]
        exact Finset.sum_congr rfl fun q _ =>
          LinearMap.congr_fun (comp_cosetConjugate ρ σ H f g q) v }
  map_add' f f' := by
    let := H.fintypeQuotientOfFiniteIndex
    refine IntertwiningMap.ext ?_
    rw [IntertwiningMap.add_toLinearMap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact LinearMap.ext fun v => map_add (σ a) _ _
  map_smul' c f := by
    let := H.fintypeQuotientOfFiniteIndex
    refine IntertwiningMap.ext ?_
    refine Eq.trans ?_ (Finset.smul_sum (s := Finset.univ) (r := c)).symm
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact LinearMap.ext fun v => map_smul (σ a) _ _

/-- The **average** of the conjugates `g f g⁻¹` of an `H`-linear map `f : V → W` over the left
cosets `gH`, for a subgroup `H` whose index in the group `G` is invertible in the ring of scalars.

See more: standard textbooks -/
noncomputable def relativeAverage [H.FiniteIndex] [Invertible (H.index : R)] :
    IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) →ₗ[R] IntertwiningMap ρ σ :=
  ⅟(H.index : R) • relativeTrace ρ σ H

end Published3
