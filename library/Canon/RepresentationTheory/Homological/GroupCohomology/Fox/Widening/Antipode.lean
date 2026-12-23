import Canon.RepresentationTheory.Homological.GroupCohomology.Fox

noncomputable section

namespace FoxWidening.Antipode

open MonoidAlgebra

theorem antipode_rat_zmod3_of :
    HopfAlgebra.antipode ℚ (of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) =
      of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 2) := by
  have hinv : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by decide
  rw [of_apply, of_apply, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
    LinearMap.id_apply, hinv]

theorem antipode_rat_zmod3_of_ne :
    HopfAlgebra.antipode ℚ (of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) ≠
      of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) := by
  rw [antipode_rat_zmod3_of, of_apply, of_apply, Ne, single_left_inj one_ne_zero]
  decide

theorem rat_not_int : ¬ Nonempty (ℚ ≃+* ℤ) := by
  rintro ⟨e⟩
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.2 two_ne_zero
  have h := h2.map e
  rw [map_ofNat] at h
  rcases Int.isUnit_iff.1 h with h | h <;> omega

theorem antipode_int_single {G : Type*} [Group G] (σ : G) (n : ℤ) :
    HopfAlgebra.antipode ℤ (single σ n) = single σ⁻¹ n := by
  rw [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]

end FoxWidening.Antipode
