import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Vacuum
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreMeridianValue

/-!
# The polynomial of the vacuum colour in the solid torus

For a unit `A` whose square has order `2M + 1` or `2M + 2` the product of the `X - μ j` over the
meridian eigenvalues of the colours `0 < j < M`, threaded along the core and along a meridian, is a
nonzero multiple of the empty link.

## Main results

* `Canon.SolidTorus.exists_threadEach_coreMeridian_vacuum`
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.SolidTorus

variable {K : Type*} [Field K] {A : Kˣ} {M : ℕ}

/-- The eigenvalues of a meridian on the colours are those of the square of the parameter. -/
lemma eigenvalue_sq_eq_meridianValue (n : ℕ) :
    ChebyshevVacuum.eigenvalue (A ^ 2) n = meridianValue A n := by
  rw [ChebyshevVacuum.eigenvalue, meridianValue, ← inv_pow, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, inv_pow, zpow_neg, neg_add', mul_add,
    mul_one, show 2 * (n : ℤ) + 2 = ((2 * n + 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

/-- The polynomial of the vacuum colour has a nonzero value on the core and a meridian. -/
theorem exists_threadEach_coreMeridian_vacuum (hM : 1 ≤ M)
    (hq : orderOf (A ^ 2) = 2 * M + 1 ∨ orderOf (A ^ 2) = 2 * M + 2) :
    ∃ c : K, c ≠ 0 ∧ SkeinModule.threadEach orientation A (coreMeridian 1 one_pos)
        (fun _ => ∏ j ∈ Finset.Ico 1 M, (X - C (ChebyshevVacuum.eigenvalue (A ^ 2) j))) =
      c • SkeinModule.mk orientation K A (FramedLink.emptyLink _ _) := by
  obtain ⟨b, hb0, hb⟩ := ChebyshevVacuum.exists_prod_eq_sum hq hM
  set P := ∏ j ∈ Finset.Ico 1 M, (X - C (ChebyshevVacuum.eigenvalue (A ^ 2) j)) with hP
  have hroot : ∀ n, 1 ≤ n → n < M → P.eval (meridianValue A n) = 0 := fun n h1 h2 => by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨h1, h2⟩)
      (by simp [eigenvalue_sq_eq_meridianValue])
  refine ⟨b 0 * P.eval (meridianValue A 0), mul_ne_zero hb0 ?_, ?_⟩
  · rw [← eigenvalue_sq_eq_meridianValue]
    exact ChebyshevVacuum.eval_prod_ne_zero hq
  · rw [← threadEach_coreMeridian_eq_smul one_pos b hM hroot]
    refine congrArg (SkeinModule.threadEach orientation A (coreMeridian 1 one_pos))
      (funext fun i : Fin 2 => ?_)
    fin_cases i
    exacts [hb, rfl]

end Canon.SolidTorus
