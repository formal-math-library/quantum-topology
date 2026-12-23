import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble


noncomputable section

namespace QuantumSl2

namespace UqTilde

variable {k : Type*} [Field k]

theorem boundaryQuot_gen_relations (q : kˣ)
    (c : BorelGenerator →
      RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1))
    (hc : ∀ g, c g = RingQuot.mkAlgHom k
      (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q g)) :
    c .kHalf * c .kHalfInv = 1 ∧ c .kHalfInv * c .kHalf = 1 ∧
    c .lHalf * c .lHalfInv = 1 ∧ c .lHalfInv * c .lHalf = 1 ∧
    c .kHalf * c .lHalf = c .lHalf * c .kHalf ∧
    c .E * c .kHalf = ((q⁻¹ : kˣ) : k) • (c .kHalf * c .E) ∧
    c .E * c .lHalf = (q : k) • (c .lHalf * c .E) ∧
    c .F * c .kHalf = (q : k) • (c .kHalf * c .F) ∧
    c .F * c .lHalf = ((q⁻¹ : kˣ) : k) • (c .lHalf * c .F) ∧
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (c .E * c .F - c .F * c .E) = c .kHalf ^ 2 - c .lHalf ^ 2 ∧
    c .kHalfInv * c .lHalfInv = 1 := by
  obtain rfl : c = fun g => RingQuot.mkAlgHom k
      (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q g) := funext hc
  set m := RingQuot.mkAlgHom k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
  have rel {a b} (h : BorelRel q a b) :
      m (RingQuot.mkAlgHom k (BorelRel q) a) = m (RingQuot.mkAlgHom k (BorelRel q) b) :=
    congrArg m (RingQuot.mkAlgHom_rel k h)
  have r1 := rel .kHalf_mul_inv
  have r2 := rel .inv_mul_kHalf
  have r3 := rel .lHalf_mul_inv
  have r4 := rel .inv_mul_lHalf
  have r5 := rel .kHalf_lHalf
  have r6 := rel .E_kHalf
  have r7 := rel .E_lHalf
  have r8 := rel .F_kHalf
  have r9 := rel .F_lHalf
  have r10 := rel .E_F
  simp only [map_mul, map_one, map_smul, map_sub, map_pow] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  have hH : m (BorelDouble.gen q .kHalfInv) * m (BorelDouble.gen q .lHalfInv) = 1 := by
    rw [← map_mul, ← map_one m]
    exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩
  simp only [BorelDouble.gen] at hH ⊢
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, hH⟩

theorem boundaryQuot_existsUnique_algHom_iff (q : kˣ) {A : Type*} [Ring A] [Algebra k A]
    (v : BorelGenerator → A) :
    (∃! φ : RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        →ₐ[k] A, ∀ g, φ (RingQuot.mkAlgHom k
          (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
            (BorelDouble.gen q g)) = v g) ↔
    (v .kHalf * v .kHalfInv = 1 ∧ v .kHalfInv * v .kHalf = 1 ∧
      v .lHalf * v .lHalfInv = 1 ∧ v .lHalfInv * v .lHalf = 1 ∧
      v .kHalf * v .lHalf = v .lHalf * v .kHalf ∧
      v .E * v .kHalf = ((q⁻¹ : kˣ) : k) • (v .kHalf * v .E) ∧
      v .E * v .lHalf = (q : k) • (v .lHalf * v .E) ∧
      v .F * v .kHalf = (q : k) • (v .kHalf * v .F) ∧
      v .F * v .lHalf = ((q⁻¹ : kˣ) : k) • (v .lHalf * v .F) ∧
      ((q : k) - ((q⁻¹ : kˣ) : k)) • (v .E * v .F - v .F * v .E) = v .kHalf ^ 2 - v .lHalf ^ 2 ∧
      v .kHalfInv * v .lHalfInv = 1) := by
  set m := RingQuot.mkAlgHom k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
  constructor
  · rintro ⟨φ, hφ, -⟩
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
      boundaryQuot_gen_relations q (fun g => m (BorelDouble.gen q g)) (fun _ => rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [map_mul, map_one, hφ] using congrArg φ r1
    · simpa only [map_mul, map_one, hφ] using congrArg φ r2
    · simpa only [map_mul, map_one, hφ] using congrArg φ r3
    · simpa only [map_mul, map_one, hφ] using congrArg φ r4
    · simpa only [map_mul, hφ] using congrArg φ r5
    · simpa only [map_mul, map_smul, hφ] using congrArg φ r6
    · simpa only [map_mul, map_smul, hφ] using congrArg φ r7
    · simpa only [map_mul, map_smul, hφ] using congrArg φ r8
    · simpa only [map_mul, map_smul, hφ] using congrArg φ r9
    · have h10 := congrArg φ r10
      have hsub (x y : RingQuot
          (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)) :
          φ (x - y) = φ x - φ y := map_sub φ x y
      rw [map_smul, hsub, hsub] at h10
      simpa only [map_mul, map_pow, hφ] using h10
    · simpa only [map_mul, map_one, hφ] using congrArg φ r11
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hH⟩
    let ψ : BorelDouble q →ₐ[k] A := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k v, by
      intro x y r
      cases r <;> simp only [map_mul, map_one, map_sub, map_smul, map_pow,
        FreeAlgebra.lift_ι_apply]
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10⟩
    have hψ (g : BorelGenerator) : ψ (BorelDouble.gen q g) = v g := by
      simp only [ψ, BorelDouble.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
    let φ : RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        →ₐ[k] A := RingQuot.liftAlgHom k ⟨ψ, by
      rintro a b ⟨rfl, rfl⟩
      rw [BorelDouble.boundaryElement, map_mul, hψ, hψ, map_one]
      exact hH⟩
    have hφ (g : BorelGenerator) : φ (m (BorelDouble.gen q g)) = v g := by
      rw [← hψ g]
      exact RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _
    refine ⟨φ, hφ, fun φ' hφ' => ?_⟩
    apply RingQuot.ringQuot_ext'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    change φ' (m (BorelDouble.gen q g)) = φ (m (BorelDouble.gen q g))
    rw [hφ' g, hφ g]

end UqTilde

end QuantumSl2

end
