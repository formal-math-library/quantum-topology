import Canon.Lemmas.Links2.SymmetricFunction.Families
import Canon.Published2.SymmetricFunction.IntegralForm

/-!
# Tests for the symmetric functions with coefficients in a subring

In any number of variables such a function is a polynomial with coefficients in the subring.  The
products of Schur functions are a basis.  Power sums have integral coefficients, and so has
`h₂ = (p₁² + p₂) / 2`, but not `p₁² / 2`.
-/

namespace Published2.SymmetricFunction.IntegralFormTests

open MvPolynomial _root_.SymmetricFunction

variable {ι K : Type*} [CommRing K] [Algebra ℚ K]

/-- The complete functions through the power sums. -/
private lemma specializePowerSum_complete (p : ℕ → K) (m : ℕ) :
    specializePowerSum p (complete ℚ m) = completeOfPowerSum p m := by
  cases m with
  | zero => simp [complete, completeOfPowerSum]
  | succ m =>
    rw [complete, if_neg (by omega), if_neg (by omega), specializePowerSum, aeval_X]
    simp

/-- In `N` variables of each family the coefficients lie in the subring. -/
theorem aeval_mem_range (O : Subring K) {F : MvPolynomial (ι × ℕ) K} (hF : F ∈ integralForm O)
    (N : ℕ) : aeval (fun p : ι × ℕ => ∑ a : Fin N, (X (p.1, a) : MvPolynomial (ι × Fin N) K) ^
      (p.2 + 1)) F ∈ (map O.subtype).range := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨JacobiTrudi.completeHom (fun a : Fin N => X (p.1, a)) p.2, ?_⟩
    rw [JacobiTrudi.map_completeHom]
    simp only [map_X]
    rw [completeHom_eq_completeOfPowerSum, specializePowerSum_complete,
      ← AlgHom.restrictScalars_apply ℚ, map_completeOfPowerSum]
    refine completeOfPowerSum_congr (fun j hj => ?_) _
    rw [AlgHom.restrictScalars_apply, aeval_X, Nat.sub_add_cancel hj]
  | algebraMap r =>
    exact ⟨C r, by rw [map_C]; exact (aeval_C _ _).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The power sums have coefficients in every subring. -/
theorem X_mem (O : Subring K) (i : ι) (m : ℕ) :
    (X (i, m) : MvPolynomial (ι × ℕ) K) ∈ integralForm O := by
  set h := completeOfPowerSum fun j => (X (i, j - 1) : MvPolynomial (ι × ℕ) K) with hdef
  have hmem (n : ℕ) : h n ∈ integralForm O :=
    Algebra.subset_adjoin ⟨(i, n), specializePowerSum_complete _ _⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := succ_mul_completeOfPowerSum (fun j => (X (i, j - 1) : MvPolynomial (ι × ℕ) K)) m
    rw [← hdef, Finset.sum_range_succ] at h1
    have h2 : (X (i, m) : MvPolynomial (ι × ℕ) K) =
        ((m : MvPolynomial (ι × ℕ) K) + 1) * h (m + 1) -
          ∑ j ∈ Finset.range m, X (i, j) * h (m - j) := by
      rw [h1]
      simp [hdef, completeOfPowerSum]
    rw [h2]
    refine sub_mem (mul_mem (add_mem (natCast_mem _ m) (one_mem _)) (hmem _))
      (sum_mem fun j hj => ?_)
    exact mul_mem (ih j (Finset.mem_range.1 hj)) (hmem _)

/-- `h₂ = (p₁² + p₂) / 2` has integral coefficients. -/
theorem complete_two_mem (i : ι) :
    C (1 / 2) * (X (i, 0) ^ 2 + X (i, 1) : MvPolynomial (ι × ℕ) ℚ) ∈ integralForm ⊥ := by
  refine Algebra.subset_adjoin ⟨(i, 2), (specializePowerSum_complete _ 2).trans ?_⟩
  simp [completeOfPowerSum, Fin.sum_univ_succ, smul_eq_C_mul]
  ring_nf

/-- `p₁² / 2` does not have integral coefficients. -/
theorem half_sq_notMem (i : ι) :
    C (1 / 2) * (X (i, 0) ^ 2 : MvPolynomial (ι × ℕ) ℚ) ∉ integralForm ⊥ := by
  intro h
  obtain ⟨f, hf⟩ := aeval_mem_range ⊥ h 1
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 (eval (fun _ => 1) f).2
  have h1 := congrArg (eval fun _ => (1 : ℚ)) hf
  have h2 : eval (fun _ => (1 : ℚ)) (map (Subring.subtype ⊥) f) = n := by
    rw [hn, eval_map]
    exact (eval₂_comp_left (Subring.subtype (⊥ : Subring ℚ)) (RingHom.id _) (fun _ => 1) f).symm
  rw [h2] at h1
  have h3 : (n : ℚ) = 1 / 2 := h1.trans (by simp)
  have h4 : 2 * n = 1 := by exact_mod_cast (by linarith : 2 * (n : ℚ) = 1)
  omega

omit [Algebra ℚ K] in
/-- Orthonormal symmetric functions are independent. -/
private lemma linearIndependent_of_hallProduct {α : Type*} [DecidableEq α] (O : Subring K)
    {v : α → MvPolynomial (ι × ℕ) K}
    (h : ∀ a b, hallProduct (v a) (v b : MvPowerSeries (ι × ℕ) K) = if a = b then 1 else 0) :
    LinearIndependent O v := by
  refine linearIndependent_iff'.2 fun s g hg b hb => Subtype.ext ?_
  have h1 : ∑ a ∈ s, (g a : K) * hallProduct (v b) (v a : MvPowerSeries (ι × ℕ) K) = 0 := by
    simp only [hallProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    have h2 := congrArg (coeff n) hg
    simp only [coeff_sum, coeff_zero, Subring.smul_def, coeff_smul, smul_eq_mul] at h2
    have h3 (c : K) : ∑ a ∈ s, c * (g a * (v a).coeff n) = 0 := by
      rw [← Finset.mul_sum, h2, mul_zero]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h3 ((v b).coeff n *
      (n.prod fun p e => (p.2 + 1) ^ e * e.factorial : ℕ)))
    rw [coeff_coe]
    ring
  exact (show (g b : K) = 0 by
    simpa only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hb] using h1)

/-- The products of Schur functions are a basis. -/
theorem exists_basis {k : ℕ} (O : Subring K) :
    ∃ b : Module.Basis (Fin k → YoungDiagram) O (integralForm (ι := Fin k) O), ∀ A,
      (b A : MvPolynomial (Fin k × ℕ) K) =
        ∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (A i)) := by
  classical
  have h := linearIndependent_of_hallProduct O (v := fun A : Fin k → YoungDiagram =>
      (∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (A i)) :
        MvPolynomial (Fin k × ℕ) K)) fun A B => hallProduct_schur_schur A B
  exact ⟨((Module.Basis.span h).map (LinearEquiv.ofEq _ _ (integralForm_eq_span O).symm)).map
    (integralForm O).toSubmoduleEquiv, fun A =>
      congrArg Subtype.val (Module.Basis.span_apply h A)⟩

end Published2.SymmetricFunction.IntegralFormTests
