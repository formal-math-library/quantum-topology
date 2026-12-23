import Canon.RingTheory.ClusterAlgebra.QuantumSeed


noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L]

def transvectionAlgEquiv (ω : Rˣ) (β : LinearMap.BilinForm ℤ L) (hβ : ∀ a c, β c a = -β a c)
    (b : L) (ε : ℤˣ) : QuantumTorus R ω β ≃ₐ[R] QuantumTorus R ω β :=
  have hdvd : ∀ e, (β.minPosPairing b : ℤ) * β.pairingDegree b e = β b e := fun e => by
    by_cases h0 : ∃ e, β b e ≠ 0
    · obtain ⟨e₀, he₀⟩ := h0
      have hne : {n : ℕ | 0 < n ∧ ∃ e, β b e = n}.Nonempty := by
        rcases lt_or_gt_of_ne he₀ with h | h
        · exact ⟨(-β b e₀).toNat, by omega, -e₀, by rw [map_neg]; omega⟩
        · exact ⟨(β b e₀).toNat, by omega, e₀, by omega⟩
      obtain ⟨hpos, e₁, he₁⟩ := Nat.sInf_mem hne
      have hmin := fun n hn => Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ∃ e, β b e = n}) (m := n) hn
      rw [LinearMap.BilinForm.pairingDegree]
      refine Int.mul_ediv_cancel' ?_
      rw [LinearMap.BilinForm.minPosPairing, ← he₁]
      by_contra hnd
      set m := β b e₁
      have hm : 0 < m := by omega
      have hr : 0 < β b e % m := by
        rcases Int.emod_nonneg (β b e) hm.ne' |>.lt_or_eq with h | h
        · exact h
        · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hnd
      have hval : β b (e - (β b e / m) • e₁) = β b e % m := by
        rw [map_sub, map_zsmul, smul_eq_mul, Int.emod_def]
        ring
      have hle := hmin (β b e % m).toNat ⟨by omega, e - (β b e / m) • e₁, by rw [hval]; omega⟩
      have hlt := Int.emod_lt_of_pos (β b e) hm
      omega
    · simp only [not_exists, not_not] at h0
      rw [h0, LinearMap.BilinForm.pairingDegree, h0, Int.zero_ediv, mul_zero]
  let f : ℤˣ → L →+ L := fun ε => AddMonoidHom.mk' (fun e => e - ((ε : ℤ) *
    β.pairingDegree b e) • b) fun e c => by
      have h : β.pairingDegree b (e + c) = β.pairingDegree b e + β.pairingDegree b c := by
        rw [LinearMap.BilinForm.pairingDegree, map_add, ← hdvd e, ← hdvd c, ← mul_add]
        rcases Nat.eq_zero_or_pos (β.minPosPairing b) with h | h
        · rw [h, Nat.cast_zero, zero_mul, Int.ediv_zero, LinearMap.BilinForm.pairingDegree,
            LinearMap.BilinForm.pairingDegree, h, Nat.cast_zero, Int.ediv_zero,
            Int.ediv_zero, add_zero]
        · exact Int.mul_ediv_cancel_left _ (by omega)
      simp only [h, mul_add, add_smul]
      abel
  have hbb : β b b = 0 := by have := hβ b b; omega
  have hf : ∀ ε a c, ω ^ β (f ε a) (f ε c) = ω ^ β a c := fun ε a c => by
    congr 1
    simp only [f, AddMonoidHom.mk'_apply, map_sub, map_zsmul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hbb]
    rw [hβ b a, ← hdvd a, ← hdvd c]
    ring
  have hff : ∀ ε e, f (-ε) (f ε e) = e := fun ε e => by
    have h : β.pairingDegree b (f ε e) = β.pairingDegree b e := by
      simp only [f, AddMonoidHom.mk'_apply, LinearMap.BilinForm.pairingDegree, map_sub,
        map_zsmul, smul_eq_mul, hbb, mul_zero, sub_zero]
    rw [show f (-ε) (f ε e) = f ε e - ((-ε : ℤˣ) * β.pairingDegree b (f ε e) : ℤ) • b from rfl, h]
    simp only [f, AddMonoidHom.mk'_apply, Units.val_neg, neg_mul, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  have hid : ∀ ε, (map (f (-ε)) (hf (-ε))).comp (map (f ε) (hf ε)) =
      AlgHom.id R (QuantumTorus R ω β) := fun ε => by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext e
    simp only [AlgHom.comp_apply, Function.comp_apply, AlgHom.id_apply]
    change map _ _ (map _ _ (monomial R ω β e)) = monomial R ω β e
    simp only [map, monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    rw [hff]
  AlgEquiv.ofAlgHom (map (f ε) (hf ε)) (map (f (-ε)) (hf (-ε)))
    (by simpa only [neg_neg] using hid (-ε)) (hid ε)

end LinearMap.BilinForm.QuantumTorus
