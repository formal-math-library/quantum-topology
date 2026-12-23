import Canon.Skein.NonSemisimple.UnrolledModule

namespace QuantumSl2.OddWeightModule

/-- In `V_α` (module `Canon.Skein.NonSemisimple.UnrolledModule`), a nonzero vector `v` with
`F v = 0` and `H v = β v` has weight `β = α/k − N + 1`, the lowest weight of `V_α`.
Catalogue: qt-def-highest-weight-module. -/
theorem typical_weight_eq_of_F_apply_eq_zero {N : ℕ} {k : ℤ} {α β : ℂ} (v : typical N k α)
    (hv : v ≠ 0) (hF : (typical N k α).ρ (Restricted.gen .F) v = 0)
    (hH : (typical N k α).ρ (Restricted.gen .H) v = β • v) :
    β = α / k - N + 1 := by
  have hFa : ∀ w : Fin N → ℂ, (typical N k α).ρ (Restricted.gen .F) w =
      oddTypicalAction N k (α / k + N - 1) .F w := fun w => by
    simp only [oddTypicalRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
  have hHa : ∀ w : Fin N → ℂ, (typical N k α).ρ (Restricted.gen .H) w =
      oddTypicalAction N k (α / k + N - 1) .H w := fun w => by
    simp only [oddTypicalRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hjN : (j : ℕ) + 1 = N := by
    by_contra hne
    have hlt : (j : ℕ) + 1 < N := by have := j.isLt; omega
    have h := congr_fun hF ⟨(j : ℕ) + 1, hlt⟩
    rw [hFa] at h
    simp [oddTypicalAction] at h
    exact hj h
  have hH' := congr_fun hH j
  rw [hHa, Pi.smul_apply, smul_eq_mul] at hH'
  simp [oddTypicalAction] at hH'
  have hβ := hH'.resolve_right fun h => hj h
  have hjc : ((j : ℕ) : ℂ) = (N : ℂ) - 1 := by
    have h1 : (N : ℂ) = ((j : ℕ) : ℂ) + 1 := by exact_mod_cast hjN.symm
    rw [h1]
    ring
  rw [← hβ, hjc]
  ring

end QuantumSl2.OddWeightModule
