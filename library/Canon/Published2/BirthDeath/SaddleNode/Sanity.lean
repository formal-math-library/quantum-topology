import Canon.Published2.BirthDeath.SaddleNode
import Canon.Published2.BirthDeath.Unfolding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests of the standard unfolding of a saddle-node

* The field has no zero on one side of `μ = 0`, one zero for `μ = 0` and two zeros on the other
  side; for `a = 1 / 2` and `μ = -1 / 2` they are at `x₀ = 1` and `x₀ = -1`.
* The linear part of the field; for `μ = 0` it has a kernel at the origin, the line of `x₀`, and at
  the two zeros that are born from there it has none.
* The gradient of the standard family of functions through a birth–death singularity is such a
  field.
-/

namespace Published2.BirthDeath.SaddleNodeTest

open scoped RealInnerProductSpace

variable {n : ℕ} {a μ : ℝ} {s : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}

/-- The component along the line of `x₀`. -/
theorem saddleNodeField_zero : saddleNodeField a μ s x 0 = a * x 0 ^ 2 + μ := rfl

/-- The components across the line of `x₀`. -/
theorem saddleNodeField_succ (i : Fin n) : saddleNodeField a μ s x i.succ = s i * x i.succ := rfl

/-- In the plane. -/
theorem saddleNodeField_plane (x y : ℝ) :
    saddleNodeField a μ (fun _ : Fin 1 => -1) !₂[x, y] = !₂[a * x ^ 2 + μ, -y] := by
  ext i
  fin_cases i
  · rfl
  · change -1 * y = -y
    ring

/-- The zeros of the field lie on the line of `x₀`, where `a x₀² = -μ`. -/
theorem saddleNodeField_eq_zero_iff (hs : ∀ i, s i ≠ 0) :
    saddleNodeField a μ s x = 0 ↔ a * x 0 ^ 2 = -μ ∧ ∀ i : Fin n, x i.succ = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have h0 : a * x 0 ^ 2 + μ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
      linarith
    · have hi : s i * x i.succ = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i.succ) h
      exact (mul_eq_zero.1 hi).resolve_left (hs i)
  · rintro ⟨h0, hi⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change a * x 0 ^ 2 + μ = 0
      linarith
    · change s i * x i.succ = 0
      rw [hi, mul_zero]

/-- When `μ` has the sign of `a` there is no zero. -/
theorem saddleNodeField_ne_zero (ha : 0 < a * μ) (hs : ∀ i, s i ≠ 0) :
    saddleNodeField a μ s x ≠ 0 := by
  rw [ne_eq, saddleNodeField_eq_zero_iff hs]
  rintro ⟨h, -⟩
  have h1 : a * μ = -(a * x 0) ^ 2 := by linear_combination a * h
  nlinarith [sq_nonneg (a * x 0)]

/-- For `a = 1 / 2` and `μ = -1 / 2` the two zeros have `x₀ = 1` and `x₀ = -1`. -/
theorem saddleNodeField_half_eq_zero_iff (hs : ∀ i, s i ≠ 0) :
    saddleNodeField (1 / 2) (-1 / 2) s x = 0 ↔
      (x 0 = 1 ∨ x 0 = -1) ∧ ∀ i : Fin n, x i.succ = 0 := by
  rw [saddleNodeField_eq_zero_iff hs]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (x 0 - 1) * (x 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases h with h | h <;> rw [h] <;> norm_num

/-- The derivative of the field. -/
theorem fderiv_saddleNodeField_apply (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (saddleNodeField a μ s) x v =
      WithLp.toLp 2 (Fin.cons (2 * a * x 0 * v 0) fun i => s i * v i.succ) := by
  have hp (i : Fin (n + 1)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : DifferentiableAt ℝ (saddleNodeField a μ s) x := by
    refine differentiableAt_euclidean.2 fun i => Fin.cases ?_ (fun i => ?_) i
    · exact ((((hp 0).pow 2).const_mul a).add_const μ).differentiableAt
    · exact ((hp i.succ).const_mul (s i)).differentiableAt
  ext i
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 := DFunLike.congr_fun h1 v
  refine h2.symm.trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · have h3 := DFunLike.congr_fun ((((hp 0).pow 2).const_mul a).add_const μ).fderiv v
    refine h3.trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hp i.succ).const_mul (s i)).fderiv v).trans ?_
    simp

/-- For `μ = 0` the origin is a zero whose linear part has the line of `x₀` as its kernel. -/
theorem fderiv_saddleNodeField_eq_zero_iff (hs : ∀ i, s i ≠ 0)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (saddleNodeField a 0 s) 0 v = 0 ↔ ∀ i : Fin n, v i.succ = 0 := by
  rw [fderiv_saddleNodeField_apply]
  constructor
  · intro h i
    have hi : s i * v i.succ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i.succ) h
    exact (mul_eq_zero.1 hi).resolve_left (hs i)
  · intro h
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [h]

/-- A zero with `x₀ ≠ 0` is hyperbolic in the direction of `x₀`: the linear part there is
injective. -/
theorem fderiv_saddleNodeField_injective (ha : a ≠ 0) (hx : x 0 ≠ 0) (hs : ∀ i, s i ≠ 0) :
    Function.Injective (fderiv ℝ (saddleNodeField a μ s) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  rw [fderiv_saddleNodeField_apply] at h
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h0 : 2 * a * x 0 * v 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
    exact (mul_eq_zero.1 h0).resolve_left (by positivity)
  · have hi : s i * v i.succ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i.succ) h
    exact (mul_eq_zero.1 hi).resolve_left (hs i)

/-- The gradient of the standard family of functions through a birth–death singularity is the
standard unfolding of a saddle-node. -/
theorem fderiv_unfolding_apply (k : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (unfolding n k μ) x v =
      ⟪saddleNodeField 3 μ (fun i : Fin n => if (i : ℕ) < k then -2 else 2) x, v⟫ := by
  have hp (i : Fin (n + 1)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h := (((hp 0).pow 3).add ((hp 0).const_mul μ)).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
      ((hp i.succ).pow 2).const_mul (if (i : ℕ) < k then (-1 : ℝ) else 1))
  have e : unfolding n k μ = fun y => y 0 ^ 3 + μ * y 0 +
      ∑ i : Fin n, (if (i : ℕ) < k then (-1 : ℝ) else 1) * y i.succ ^ 2 := by
    funext y
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    split <;> ring
  rw [e]
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [add_apply, sum_apply, smul_apply,
    saddleNodeField_zero, saddleNodeField_succ, smul_eq_mul, nsmul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp
    ring
  · simp
    split <;> ring

end Published2.BirthDeath.SaddleNodeTest
