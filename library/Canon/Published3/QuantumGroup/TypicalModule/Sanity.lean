/-
Tests for the typical weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.TypicalModule
import Canon.Lemmas.Checks.UnrolledSl2.SimpleModules
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Tests for `Published3.UnrolledSl2.isTypical`

The typical weight modules are those isomorphic to a module `V_α` with `α` not an integer or a
multiple of `r`; they have dimension `r` and are projective.  The one-dimensional modules and the
simple modules `S_i` with `i + 1 < r` are not typical, and neither is the module with the matrices
of `V_α` for an integer `α` that is no multiple of `r`.
-/

namespace Published3.UnrolledSl2.TypicalModuleSanity

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

variable {r : ℕ}

/-- Example. The module `V_α` with `α` not an integer, or an integer multiple of `r`, is typical. -/
theorem isTypical_typicalModule (hr : 0 < r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) : isTypical r (typicalModule r α) := by
  refine ⟨Checks.UnrolledSl2.simple_highestWeightRep hr _ fun j hj hjr =>
    hwCoeff_typical_ne_zero hα hj hjr, (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ), α, ?_,
    highestWeightRep_E_single_zero _ hr, ?_, hα⟩
  · intro h
    have h1 := congrFun h ⟨0, hr⟩
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · have h := highestWeightRep_H_single (hwCoeff_cast_self r (α + r - 1)) (⟨0, hr⟩ : Fin r)
    simpa [add_sub_assoc] using h

/-- Being typical does not change under isomorphism of weight modules. -/
theorem isTypical_of_iso {V W : WeightModuleB r} (e : V ≅ W) (hV : isTypical r V) :
    isTypical r W := by
  obtain ⟨hs, x, α, hx, hE, hH, hα⟩ := hV
  have hcomm : ∀ (a : UnrolledSl2 ℂ (rootQ r)) (y : V.obj.V),
      W.obj.ρ a (e.hom.hom.1 y) = e.hom.hom.1 (V.obj.ρ a y) := fun a y =>
    (LinearMap.congr_fun (e.hom.hom.2 a) y).symm
  have hs' : Simple ((isWeightModule r).ι.obj V) := hs
  refine ⟨Simple.of_iso ((isWeightModule r).ι.mapIso e).symm, e.hom.hom.1 x, α, fun h => hx ?_,
    by rw [hcomm, hE, map_zero], by rw [hcomm, hH, map_smul], hα⟩
  have h1 := congrArg (fun f : V ⟶ V => f.hom.1 x) e.hom_inv_id
  exact h1.symm.trans ((congrArg e.inv.hom.1 h).trans (map_zero _))

/-- Property. The typical weight modules are exactly those isomorphic to a module `V_α` with `α`
not an integer or an integer multiple of `r`. -/
theorem isTypical_iff_nonempty_iso (hr : 0 < r) (V : WeightModuleB r) :
    isTypical r V ↔ ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
      Nonempty (V ≅ typicalModule r α) := by
  classical
  constructor
  · rintro ⟨hs, x, α, hx, hE, hH, hα⟩
    obtain ⟨-, hV⟩ := (Hopf.FDRep.simple_iff _).mp hs
    have hH' : V.obj.ρ H x = (α + r - 1) • x := by rw [hH, add_sub_assoc]
    have hex : ∃ m, (V.obj.ρ F ^ m) x = 0 := ⟨r, by rw [V.F_pow]; rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
    have hnx : (V.obj.ρ F ^ n) x = 0 := by rw [hn]; exact Nat.find_spec hex
    obtain ⟨h, ⟨e⟩⟩ := Checks.UnrolledSl2.exists_iso_of_highest_weight_vector V hV hx hE hH' hnx
      fun m hm => Nat.find_min hex (hn ▸ hm)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hx hnx
    have hnr : n ≤ r := by
      rw [hn]
      exact Nat.find_min' hex (by rw [V.F_pow]; rfl)
    obtain rfl : n = r := by
      by_contra hne
      exact hwCoeff_typical_ne_zero hα (Nat.pos_of_ne_zero hn0) (lt_of_le_of_ne hnr hne) h
    exact ⟨α, hα, ⟨ObjectProperty.isoMk _ e⟩⟩
  · rintro ⟨α, hα, ⟨e⟩⟩
    exact isTypical_of_iso e.symm (isTypical_typicalModule hr hα)

/-- Property. A typical weight module has dimension `r`. -/
theorem finrank_eq_of_isTypical (hr : 0 < r) {V : WeightModuleB r} (hV : isTypical r V) :
    Module.finrank ℂ V.obj.V = r := by
  obtain ⟨α, -, ⟨e⟩⟩ := (isTypical_iff_nonempty_iso hr V).1 hV
  exact (finrank_eq_of_fdRep_iso ((isWeightModule r).ι.mapIso e)).trans (Module.finrank_fin_fun ℂ)

/-- Property. A typical weight module is a projective object of the category of weight modules. -/
theorem projective_of_isTypical [NeZero r] {V : WeightModuleB r} (hV : isTypical r V) :
    Projective V := by
  obtain ⟨α, hα, ⟨e⟩⟩ := (isTypical_iff_nonempty_iso (NeZero.pos r) V).1 hV
  exact Projective.of_iso e.symm (WeightModuleB.projective_typicalModule hα)

/-- Non-example. The simple module `S_i` of dimension `i + 1 < r` is not typical. -/
theorem not_isTypical_standardModule (i : Fin r) (hi : (i : ℕ) + 1 < r) :
    ¬ isTypical r (standardModule r i) := fun h => by
  have h1 := finrank_eq_of_isTypical i.pos h
  have h2 : Module.finrank ℂ (standardModule r i).obj.V = (i : ℕ) + 1 := Module.finrank_fin_fun ℂ
  omega

/-- Example. The simple module `S_(r-1)` is typical: it has the highest weight of `V_0`. -/
theorem isTypical_standardModule_last (m : ℕ) :
    isTypical (m + 1) (standardModule (m + 1) (Fin.last m)) := by
  refine ⟨Checks.UnrolledSl2.simple_highestWeightRep (Nat.succ_pos _) _ fun j hj hjm =>
    hwCoeff_standard_ne_zero hj (Nat.lt_succ_iff.mp hjm) (Fin.last m).2,
    (Pi.single 0 1 : Fin (m + 1) → ℂ), 0, ?_,
    highestWeightRep_E_single_zero _ (Nat.succ_pos _), ?_, Or.inr ⟨0, by simp⟩⟩
  · intro h
    have h1 := congrFun h 0
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · have h := highestWeightRep_H_single (hwCoeff_natCast_succ (m + 1) m) (0 : Fin (m + 1))
    simpa using h

/-- Non-example. For an integer `a` that is no multiple of `r` the module of dimension `r` and
highest weight `a + r - 1` with the matrices of `V_a` is not typical: it is not simple. -/
theorem not_isTypical_typicalModule_intCast (hr : r ≠ 0) (a : ℤ) (ha : ¬ (r : ℤ) ∣ a) :
    ¬ isTypical r (typicalModule r (a : ℂ)) := by
  classical
  rintro ⟨hs, -⟩
  obtain ⟨-, hV⟩ := (Hopf.FDRep.simple_iff _).mp hs
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  have h1 := Int.emod_nonneg a hr'
  have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < r by omega)
  have h3 : a % r ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 1 : ℕ) : ℤ) = a % r := ⟨(a % r).toNat - 1, by omega⟩
  have hmr : m + 1 < r := by omega
  have hcm : hwCoeff r ((a : ℂ) + r - 1) (m + 1) = 0 :=
    hwCoeff_typical_eq_zero hr (by rw [hm]; exact Int.dvd_self_sub_emod)
  let v : Fin r → ℂ := Pi.single ⟨m + 1, hmr⟩ 1
  have hv : v ≠ 0 := fun h => by
    have h0 := congrFun h ⟨m + 1, hmr⟩
    rw [show v ⟨m + 1, hmr⟩ = 1 from Pi.single_eq_same _ _] at h0
    exact one_ne_zero h0
  have hE : (typicalModule r (a : ℂ)).obj.ρ E v = 0 := by
    rw [show (typicalModule r (a : ℂ)).obj.ρ E v = _ from highestWeightRep_E_single_succ _ hmr, hcm,
      zero_smul]
  have hF : ((typicalModule r (a : ℂ)).obj.ρ F ^ (r - (m + 1))) v = 0 := by
    rw [show v = _ from (highestWeightRep_F_pow_single_zero (hwCoeff_cast_self r _) hmr).symm,
      ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hmr.le, (typicalModule r _).F_pow]
    rfl
  have hex : ∃ n, ((typicalModule r (a : ℂ)).obj.ρ F ^ n) v = 0 := ⟨_, hF⟩
  obtain ⟨h0, ⟨e⟩⟩ := Checks.UnrolledSl2.exists_iso_of_highest_weight_vector _ hV hv hE
    (highestWeightRep_H_single _ _) (Nat.find_spec hex) fun k hk => Nat.find_min hex hk
  have h4 := finrank_eq_of_fdRep_iso e
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h4
  have h5 := Nat.find_min' hex hF
  omega

end Published3.UnrolledSl2.TypicalModuleSanity
