import Canon.Skein.Cluster.FockGoncharov.Seed.Sanity


noncomputable section
open Module
namespace ClusterEnsemble.Sanity


theorem quiver_frozen_probe : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    ∃ hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n,
      s.frozen = {0} ∧ Nat.card (@Quiver.Hom _ (s.quiver hint) 0 1) = 1 ∧
        Nat.card (@Quiver.Hom _ (s.quiver hint) 1 0) = 0 := by
  let t : Seed (Fin 2) :=
    { frozen := {0}
      ε := !![0, 1; -1, 0]
      ε_int := fun i j _ => ⟨!![(0 : ℤ), 1; -1, 0] i j, by
        fin_cases i <;> fin_cases j <;> norm_num⟩
      d := ![1, 1]
      d_pos := by decide
      gcd_d := fun _ => by decide
      skew := fun i j => by fin_cases i <;> fin_cases j <;> norm_num }
  have hint : ∀ i j, ∃ n : ℤ,
      t.toLatticeSeed.form (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) = n :=
    fun i j => ⟨!![(0 : ℤ), 1; -1, 0] i j, by
      rw [toLatticeSeed_form_basis]; fin_cases i <;> fin_cases j <;> norm_num [t]⟩
  have e01 : (hint 0 1).choose = 1 := by
    have h : ((hint 0 1).choose : ℚ) = 1 := by
      rw [quiver_hint_cast, toLatticeSeed_form_basis]; norm_num [t]
    exact_mod_cast h
  have e10 : (hint 1 0).choose = -1 := by
    have h : ((hint 1 0).choose : ℚ) = -1 := by
      rw [quiver_hint_cast, toLatticeSeed_form_basis]; norm_num [t]
    exact_mod_cast h
  refine ⟨t.toLatticeSeed, hint, rfl, ?_, ?_⟩
  · rw [quiver_card_hom, e01]; rfl
  · rw [quiver_card_hom, e10]; rfl

end ClusterEnsemble.Sanity
end
