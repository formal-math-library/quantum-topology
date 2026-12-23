import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Published2.Haagerup.IzumiSystem
import Canon.Published2.Izumi.System

/-!
# Tests for Izumi systems

* Examples: the systems of the Haagerup subfactor and of the Fibonacci category. A commutative algebra has
  no system.
* The intertwiners of `ρ ρ`, the dimension of `ρ` and the rotation of the isometries `t g`.
* The endomorphism is injective, and the action is by automorphisms.
-/

namespace Published2.IzumiSystemSanity

/-! ### Examples -/

/-- Example. The system of the Haagerup subfactor. -/
theorem nonempty_order_three : Nonempty (IzumiSystem (ZMod 3) (CuntzAlgebra (Option (ZMod 3)))) :=
  ⟨Haagerup.izumiSystem⟩

/-- Example. The Fibonacci category: for the trivial group `ρ ρ` is the direct sum of the identity and of
`ρ`. -/
theorem nonempty_unit : Nonempty (IzumiSystem Unit (CuntzAlgebra (Option Unit))) := by
  have h0 := Izumi.dim_inv_eq Unit
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h0
  have hA : Izumi.IsSolution fun _ _ : Unit => -(Izumi.dim Unit : ℂ)⁻¹ := by
    refine ⟨by simp, by simp, by simp, fun h k m => ?_, fun h x z => ?_⟩
    · simp [Subsingleton.elim m 0, Subsingleton.elim h k]
      linear_combination h0
    · simp [Subsingleton.elim x 0, Subsingleton.elim z 0]
      linear_combination ((Izumi.dim Unit : ℂ)⁻¹ ^ 2 - (Izumi.dim Unit : ℂ)⁻¹) * h0
  exact ⟨{
    s := CuntzAlgebra.gen none
    t := fun g => CuntzAlgebra.gen (some g)
    isCuntzFamily := by
      convert CuntzAlgebra.isCuntzFamily_gen (ι := Option Unit) with i
      cases i <;> rfl
    rho := Izumi.endo hA
    alpha := Izumi.action
    alpha_zero := DFunLike.congr_fun Izumi.action_zero
    alpha_add := fun g h => DFunLike.congr_fun (Izumi.action_add g h)
    alpha_s := fun g => Izumi.action_gen g none
    alpha_t := fun g h => Izumi.action_gen g (some h)
    alpha_rho := fun g => DFunLike.congr_fun (Izumi.action_endo hA g)
    rho_rho := fun x => by
      have h := DFunLike.congr_fun (Izumi.endo_endo hA fun _ => ⟨0, rfl⟩) x
      rw [IsCuntzFamily.sumHom_apply, Fintype.sum_option] at h
      exact h
    rho_s := Izumi.endo_gen hA none }⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Non-example. A commutative algebra other than zero has no system. -/
theorem isEmpty_of_comm (𝔄 : Type*) [CommRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [Nontrivial 𝔄] :
    IsEmpty (IzumiSystem G 𝔄) := ⟨fun S => by
  have h1 := S.isCuntzFamily.star_mul_self none
  have h2 := S.isCuntzFamily.star_mul_self (some 0)
  have h3 := S.isCuntzFamily.star_mul_of_ne (i := none) (j := some 0) (by simp)
  simp only [Option.elim_none, Option.elim_some] at h1 h2 h3
  refine one_ne_zero (α := 𝔄) ?_
  calc (1 : 𝔄) = (star S.s * S.s) * (star (S.t 0) * S.t 0) := by rw [h1, h2, one_mul]
    _ = (star S.s * S.t 0) * (star (S.t 0) * S.s) := by ring
    _ = 0 := by rw [h3, zero_mul]⟩

/-! ### Properties -/

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] (S : IzumiSystem G 𝔄)

/-- The isometries are intertwiners from the identity and from `α g ρ` to `ρ ρ`. -/
theorem intertwiners (x : 𝔄) : S.rho (S.rho x) * S.s = S.s * x ∧
    ∀ g, S.rho (S.rho x) * S.t g = S.t g * S.alpha g (S.rho x) := by
  have h1 := S.isCuntzFamily.star_mul_self
  have h2 := fun i j h => S.isCuntzFamily.star_mul_of_ne (i := i) (j := j) h
  rw [S.rho_rho]
  refine ⟨?_, fun g => ?_⟩
  · have h3 : ∀ g, star (S.t g) * S.s = 0 := fun g => h2 (some g) none (by simp)
    have h4 : star S.s * S.s = 1 := h1 none
    simp [add_mul, Finset.sum_mul, mul_assoc, h3, h4]
  · have h3 : star S.s * S.t g = 0 := h2 none (some g) (by simp)
    have h4 : star (S.t g) * S.t g = 1 := h1 (some g)
    rw [add_mul, mul_assoc, h3, mul_zero, zero_add, Finset.sum_mul, Finset.sum_eq_single g, mul_assoc, h4,
      mul_one]
    · intro h _ hg
      rw [mul_assoc, show star (S.t h) * S.t g = 0 from h2 (some h) (some g) (by simpa using hg), mul_zero]
    · simp

/-- The dimension of `ρ` is `d`, and the isometries `t g` are fixed by the rotation. -/
theorem star_mul_rho_s : star S.s * S.rho S.s = (Izumi.dim G : ℂ)⁻¹ • 1 ∧
    ∀ g, star (S.t g) * S.rho S.s = (√(Izumi.dim G) : ℂ)⁻¹ • S.t g := by
  have h1 := S.isCuntzFamily.star_mul_self
  have h2 := fun i j h => S.isCuntzFamily.star_mul_of_ne (i := i) (j := j) h
  rw [S.rho_s]
  refine ⟨?_, fun g => ?_⟩
  · have h3 : ∀ g, star S.s * S.t g = 0 := fun g => h2 none (some g) (by simp)
    have h4 : star S.s * S.s = 1 := h1 none
    simp [mul_add, Finset.mul_sum, ← mul_assoc, h3, h4]
  · have h3 : star (S.t g) * S.s = 0 := h2 (some g) none (by simp)
    have h4 : star (S.t g) * S.t g = 1 := h1 (some g)
    rw [mul_add, mul_smul_comm, h3, smul_zero, zero_add, mul_smul_comm, Finset.mul_sum,
      Finset.sum_eq_single g, ← mul_assoc, h4, one_mul]
    · intro h _ hg
      rw [← mul_assoc, show star (S.t g) * S.t h = 0 from h2 (some g) (some h) (by simpa using hg.symm),
        zero_mul]
    · simp

/-- The endomorphism is injective. -/
theorem rho_injective : Function.Injective S.rho := fun x y h => by
  have h1 : ∀ x, star S.s * (S.rho (S.rho x) * S.s) = x := fun x => by
    rw [(intertwiners S x).1, ← mul_assoc]
    exact (congrArg (· * x) (S.isCuntzFamily.star_mul_self none)).trans (one_mul x)
  rw [← h1 x, ← h1 y, h]

/-- The group acts by automorphisms. -/
theorem alpha_bijective (g : G) : Function.Bijective (S.alpha g) := by
  refine Function.bijective_iff_has_inverse.2 ⟨S.alpha (-g), fun x => ?_, fun x => ?_⟩
  · rw [← S.alpha_add, neg_add_cancel, S.alpha_zero]
  · rw [← S.alpha_add, add_neg_cancel, S.alpha_zero]

end Published2.IzumiSystemSanity
