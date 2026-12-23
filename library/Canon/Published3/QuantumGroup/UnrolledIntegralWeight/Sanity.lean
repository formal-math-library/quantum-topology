/-
Tests for modules of the unrolled quantum group of `sl(2)` without integral weights.
-/
import Canon.Published3.QuantumGroup.UnrolledIntegralWeight
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.Lemmas.QuantumGroup.UnrolledSigma

/-!
# Tests for `Published3.UnrolledSl2.HasNoIntegralWeight`

* A highest weight module has no integral weight exactly when its highest weight is no integer: so
  `V_α` has none exactly when `α` is no integer, and the modules `S_i` and `ℂ^H_(k r)` have some.
* A weight module of degree `g` in `ℂ / 2ℤ` has none when `g` lies outside `ℤ / 2ℤ`, and has some
  when `g` lies in `ℤ / 2ℤ` and the module is not zero.
-/

namespace Published3

namespace UnrolledSl2

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

variable {r : ℕ}

/-- A non-zero highest weight module has no integral weight exactly when its highest weight is no
integer. -/
theorem hasNoIntegralWeight_highestWeightRep_iff {n : ℕ} {lam : ℂ} (hn : 0 < n)
    (h : hwCoeff r lam n = 0) :
    HasNoIntegralWeight (highestWeightRep r n lam h) ↔ ∀ m : ℤ, lam ≠ m := by
  constructor
  · rintro hM m rfl
    refine hM m (Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single ⟨0, hn⟩ 1) ?_)
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h₀ => ?_⟩
    · exact (highestWeightRep_H_single h ⟨0, hn⟩).trans (by simp)
    · exact one_ne_zero (((Pi.single_eq_same (M := fun _ : Fin n => ℂ) ⟨0, hn⟩ 1).symm.trans
        (congrFun h₀ ⟨0, hn⟩)))
  · intro hlam m hm
    obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv.2
    have h₁ := (highestWeightRep_H_apply h v j).symm.trans
      (congrFun (Module.End.mem_eigenspace_iff.1 hv.1) j)
    have h₂ : lam - 2 * (j : ℕ) = m := mul_right_cancel₀ hj h₁
    exact hlam (m + 2 * (j : ℕ)) (by push_cast; linear_combination h₂)

/-- The module `V_α` has no integral weight exactly when `α` is no integer. -/
theorem hasNoIntegralWeight_typicalModule_iff [NeZero r] (α : ℂ) :
    HasNoIntegralWeight (typicalModule r α).obj ↔ ∀ m : ℤ, α ≠ m := by
  refine (hasNoIntegralWeight_highestWeightRep_iff (NeZero.pos r) _).trans
    ⟨fun h m hm => h (m + r - 1) (by rw [hm]; push_cast; ring),
      fun h m hm => h (m - r + 1) (by push_cast; linear_combination hm)⟩

/-- At `r = 3` the module `V_{1/2}` has no integral weight. -/
theorem hasNoIntegralWeight_typicalModule_half :
    HasNoIntegralWeight (typicalModule 3 (1 / 2)).obj := by
  refine (hasNoIntegralWeight_typicalModule_iff _).2 fun m hm => ?_
  have h : ((1 : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * hm
  have h' : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

/-- The one-dimensional module of weight `k r` has an integral weight. -/
theorem not_hasNoIntegralWeight_oneDimModule [NeZero r] (k : ℤ) :
    ¬ HasNoIntegralWeight (oneDimModule r k).obj := fun h =>
  (hasNoIntegralWeight_highestWeightRep_iff one_pos _).1 h (k * r) (by push_cast; rfl)

/-- The simple module `S_i` has an integral weight. -/
theorem not_hasNoIntegralWeight_standardModule (i : Fin r) :
    ¬ HasNoIntegralWeight (standardModule r i).obj := fun h =>
  (hasNoIntegralWeight_highestWeightRep_iff (Nat.succ_pos _) _).1 h (i : ℕ) (by push_cast; rfl)

/-- A weight module of a degree outside `ℤ / 2ℤ` has no integral weight. -/
theorem hasNoIntegralWeight_of_hasDegree {V : WeightModuleB r}
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hV : WeightModuleB.hasDegree r g V)
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    HasNoIntegralWeight V.obj := fun n hn => hg ⟨n, hV n hn⟩

/-- A non-zero weight module of a degree in `ℤ / 2ℤ` has an integral weight. -/
theorem not_hasNoIntegralWeight_of_hasDegree {V : WeightModuleB r} [Nontrivial V.obj.V] {m : ℤ}
    (hV : WeightModuleB.hasDegree r ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) V) :
    ¬ HasNoIntegralWeight V.obj := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (V.obj.ρ H)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (hV μ hμ))
  have h : μ = ((m - 2 * k : ℤ) : ℂ) := by
    push_cast
    rw [zsmul_eq_mul] at hk
    linear_combination hk
  rw [h] at hμ
  exact fun h₀ => h₀ _ hμ

end UnrolledSl2

end Published3
