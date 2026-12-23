import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity


noncomputable section

namespace QuantumSl2

namespace Agreement

variable {k : Type*} [Field k]

open HalfLetter

theorem gen_relations (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    UqTilde.gen q kHalf * UqTilde.gen q kHalfInv = 1 ∧
    UqTilde.gen q kHalfInv * UqTilde.gen q kHalf = 1 ∧
    UqTilde.gen q E * UqTilde.gen q kHalf =
      ((q⁻¹ : kˣ) : k) • (UqTilde.gen q kHalf * UqTilde.gen q E) ∧
    UqTilde.gen q F * UqTilde.gen q kHalf = (q : k) • (UqTilde.gen q kHalf * UqTilde.gen q F) ∧
    UqTilde.gen q E * UqTilde.gen q F - UqTilde.gen q F * UqTilde.gen q E =
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ •
        (UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2) := by
  have rel {a b} (h : HalfRel q a b) := RingQuot.mkAlgHom_rel k h
  have h1 := rel .kHalf_mul_inv
  have h2 := rel .inv_mul_kHalf
  have hE := rel .E_kHalf
  have hF := rel .F_kHalf
  have hEF := rel .E_F
  simp only [map_mul, map_one, map_smul, map_sub, map_pow] at h1 h2 hE hF hEF
  refine ⟨h1, h2, hE, hF, ?_⟩
  change ((q : k) - ((q⁻¹ : kˣ) : k)) • (UqTilde.gen q E * UqTilde.gen q F -
    UqTilde.gen q F * UqTilde.gen q E) = UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2 at hEF
  rw [← hEF, smul_smul, inv_mul_cancel₀ hq, one_smul]

theorem gen_relations_cleared (q : kˣ) :
    UqTilde.gen q kHalf * UqTilde.gen q kHalfInv = 1 ∧
    UqTilde.gen q kHalfInv * UqTilde.gen q kHalf = 1 ∧
    UqTilde.gen q E * UqTilde.gen q kHalf =
      ((q⁻¹ : kˣ) : k) • (UqTilde.gen q kHalf * UqTilde.gen q E) ∧
    UqTilde.gen q F * UqTilde.gen q kHalf = (q : k) • (UqTilde.gen q kHalf * UqTilde.gen q F) ∧
    ((q : k) - ((q⁻¹ : kˣ) : k)) •
        (UqTilde.gen q E * UqTilde.gen q F - UqTilde.gen q F * UqTilde.gen q E) =
      UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2 := by
  have rel {a b} (h : HalfRel q a b) := RingQuot.mkAlgHom_rel k h
  have h1 := rel .kHalf_mul_inv
  have h2 := rel .inv_mul_kHalf
  have hE := rel .E_kHalf
  have hF := rel .F_kHalf
  have hEF := rel .E_F
  simp only [map_mul, map_one, map_smul, map_sub, map_pow] at h1 h2 hE hF hEF
  exact ⟨h1, h2, hE, hF, hEF⟩

theorem exists_algHom_iff (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) {A : Type*} [Ring A]
    [Algebra k A] (e f a b : A) :
    (∃ φ : UqTilde q →ₐ[k] A, φ (UqTilde.gen q E) = e ∧ φ (UqTilde.gen q F) = f ∧
      φ (UqTilde.gen q kHalf) = a ∧ φ (UqTilde.gen q kHalfInv) = b) ↔
    (a * b = 1 ∧ b * a = 1 ∧ e * a = ((q⁻¹ : kˣ) : k) • (a * e) ∧ f * a = (q : k) • (a * f) ∧
      e * f - f * e = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (a ^ 2 - b ^ 2)) := by
  constructor
  · rintro ⟨φ, rfl, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, hE, hF, hEF⟩ := gen_relations q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_mul, h1, map_one]
    · rw [← map_mul, h2, map_one]
    · rw [← map_mul, hE, map_smul, map_mul]
    · rw [← map_mul, hF, map_smul, map_mul]
    · rw [← map_mul, ← map_mul, ← map_sub, hEF, map_smul, map_sub, map_pow, map_pow]
  · rintro ⟨h1, h2, hE, hF, hEF⟩
    refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
      | E => e
      | F => f
      | kHalf => a
      | kHalfInv => b, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y r
      cases r <;> simp only [map_mul, map_one, map_sub, map_smul, map_pow,
        FreeAlgebra.lift_ι_apply]
      · exact h1
      · exact h2
      · exact hE
      · exact hF
      · rw [hEF, smul_smul, mul_inv_cancel₀ hq, one_smul]
    all_goals
      simp only [UqTilde.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem adjoin_gen_eq_top (q : kˣ) :
    Algebra.adjoin k {UqTilde.gen q E, UqTilde.gen q F, UqTilde.gen q kHalf,
      UqTilde.gen q kHalfInv} = ⊤ := by
  have hs : ({UqTilde.gen q E, UqTilde.gen q F, UqTilde.gen q kHalf,
      UqTilde.gen q kHalfInv} : Set (UqTilde q)) =
      RingQuot.mkAlgHom k (HalfRel q) '' Set.range (FreeAlgebra.ι k) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      rcases g with _ | _ | _ | _
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rw [hs, Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 (RingQuot.mkAlgHom_surjective k _)

theorem algHom_ext_gen (q : kˣ) {A : Type*} [Semiring A] [Algebra k A]
    {φ ψ : UqTilde q →ₐ[k] A} (h : ∀ g, φ (UqTilde.gen q g) = ψ (UqTilde.gen q g)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  exact FreeAlgebra.hom_ext (funext h)

theorem existsUnique_algHom_iff (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) {A : Type*}
    [Ring A] [Algebra k A] (e f a b : A) :
    (∃! φ : UqTilde q →ₐ[k] A, φ (UqTilde.gen q E) = e ∧ φ (UqTilde.gen q F) = f ∧
      φ (UqTilde.gen q kHalf) = a ∧ φ (UqTilde.gen q kHalfInv) = b) ↔
    (a * b = 1 ∧ b * a = 1 ∧ e * a = ((q⁻¹ : kˣ) : k) • (a * e) ∧ f * a = (q : k) • (a * f) ∧
      e * f - f * e = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (a ^ 2 - b ^ 2)) := by
  rw [← exists_algHom_iff q hq]
  refine ⟨fun h => h.exists, ?_⟩
  rintro ⟨φ, hφ⟩
  refine ⟨φ, hφ, fun ψ hψ => algHom_ext_gen q ?_⟩
  obtain ⟨hφE, hφF, hφa, hφb⟩ := hφ
  obtain ⟨hψE, hψF, hψa, hψb⟩ := hψ
  rintro (_ | _ | _ | _)
  · rw [hψE, hφE]
  · rw [hψF, hφF]
  · rw [hψa, hφa]
  · rw [hψb, hφb]

end Agreement

end QuantumSl2

end
