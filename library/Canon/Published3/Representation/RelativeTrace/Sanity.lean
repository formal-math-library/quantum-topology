import Canon.Published3.Representation.RelativeTrace
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# From `H`-linear to `G`-linear maps: properties and examples
-/

namespace Published3

open Representation

variable {R G V W U : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup U] [Module R U] {ρ : Representation R G V} {σ : Representation R G W}
  {τ : Representation R G U} (H : Subgroup G)

variable [H.FiniteIndex]

/-- The value in terms of representatives of the left cosets. -/
theorem relativeTrace_apply [Fintype (G ⧸ H)]
    (f : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) {r : G ⧸ H → G}
    (hr : ∀ q, (r q : G ⧸ H) = q) (v : V) :
    relativeTrace ρ σ H f v = ∑ q, σ (r q) (f (ρ (r q)⁻¹ v)) := by
  have h (q : G ⧸ H) : cosetConjugate ρ σ H f q v = σ (r q) (f (ρ (r q)⁻¹ v)) :=
    congrArg (cosetConjugate ρ σ H f · v) (hr q).symm
  rw [← Finset.sum_congr rfl fun q _ => h q]
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext
  simp

/-- The map is compatible with the composition with a `G`-linear map on the right. -/
theorem relativeTrace_comp (f : IntertwiningMap (σ.comp H.subtype) (τ.comp H.subtype))
    (α : IntertwiningMap ρ σ) :
    (relativeTrace σ τ H f).comp α =
      relativeTrace ρ τ H (f.comp ⟨α.toLinearMap, fun h => α.isIntertwining' h⟩) := by
  let := H.fintypeQuotientOfFiniteIndex
  refine DFunLike.ext _ _ fun v => ?_
  rw [IntertwiningMap.comp_apply, relativeTrace_apply H f Quotient.out_eq',
    relativeTrace_apply H _ Quotient.out_eq']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← α.isIntertwining]
  rfl

/-- The map is compatible with the composition with a `G`-linear map on the left. -/
theorem comp_relativeTrace (f : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype))
    (γ : IntertwiningMap σ τ) :
    γ.comp (relativeTrace ρ σ H f) =
      relativeTrace ρ τ H (.comp ⟨γ.toLinearMap, fun h => γ.isIntertwining' h⟩ f) := by
  let := H.fintypeQuotientOfFiniteIndex
  refine DFunLike.ext _ _ fun v => ?_
  rw [IntertwiningMap.comp_apply, relativeTrace_apply H f Quotient.out_eq',
    relativeTrace_apply H _ Quotient.out_eq', map_sum]
  exact Finset.sum_congr rfl fun q _ => γ.isIntertwining _ _ _ _

/-- On `G`-linear maps, the map is the multiplication by the index. -/
theorem relativeTrace_of_intertwiningMap (f : IntertwiningMap ρ σ) :
    relativeTrace ρ σ H ⟨f.toLinearMap, fun h => f.isIntertwining' h⟩ = (H.index : R) • f := by
  let := H.fintypeQuotientOfFiniteIndex
  refine DFunLike.ext _ _ fun v => ?_
  rw [relativeTrace_apply H _ Quotient.out_eq']
  have h (q : G ⧸ H) : σ q.out (f (ρ q.out⁻¹ v)) = f v :=
    (congrArg (σ q.out) (f.isIntertwining _ _ q.out⁻¹ v)).trans (σ.self_inv_apply _ _)
  refine (Finset.sum_congr rfl fun q _ => h q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact (Nat.cast_smul_eq_nsmul R _ _).symm

/-- On `G`-linear maps, the average is the identity. -/
theorem relativeAverage_of_intertwiningMap [Invertible (H.index : R)] (f : IntertwiningMap ρ σ) :
    relativeAverage ρ σ H ⟨f.toLinearMap, fun h => f.isIntertwining' h⟩ = f := by
  rw [relativeAverage, LinearMap.smul_apply, relativeTrace_of_intertwiningMap, smul_smul,
    invOf_mul_self, one_smul]

/-- The sign representation of the group of order two. -/
def orderTwoSignRep : Representation ℤ ℤˣ ℤ :=
  (Algebra.lmul ℤ ℤ : ℤ →* Module.End ℤ ℤ).comp (Units.coeHom ℤ)

/-- The identity of the integers is not linear over the group of order two from the trivial to the
sign representation; the sum of its two conjugates is zero. -/
theorem relativeTrace_orderTwoSignRep :
    relativeTrace (Representation.trivial ℤ ℤˣ ℤ) orderTwoSignRep ⊥
      ⟨LinearMap.id, fun g => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩ = 0 := by
  let := (⊥ : Subgroup ℤˣ).fintypeQuotientOfFiniteIndex
  refine DFunLike.ext _ _ fun v => ?_
  rw [relativeTrace_apply ⊥ _ (r := QuotientGroup.quotientBot) fun q => by
    induction q using QuotientGroup.induction_on; rfl]
  refine (Equiv.sum_comp QuotientGroup.quotientBot.toEquiv fun u : ℤˣ => (u : ℤ) * v).trans ?_
  rw [UnitsInt.univ]
  simp

end Published3
