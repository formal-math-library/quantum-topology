/-
Tests for the Bargmann invariant.
-/
import Canon.Published3.Quantum.BargmannInvariant
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The Bargmann invariant, tested

* For a unit vector `n` the matrix `P(n)` is the orthogonal projector onto the line on which `n · σ`
  is the identity.
* The invariant of unit spinors is the cyclic product of their inner products. It does not change
  under cyclic permutations, and the reversed sequence has the conjugate value.
* Values: `1` for one direction, `(1 + a · b) / 2` for two, `0` for opposite ones, and
  `(1 + a · b + b · c + c · a + i a · (b × c)) / 4` for three. On the octant it is `(1 + i) / 4`, of
  argument `π / 4`, half of the area of the octant.
-/

noncomputable section

namespace Published3.BargmannInvariantSanity

open Matrix Complex

/-- The entries of the projector onto the spinors of direction `n`. -/
theorem spinProjector_eq (n : EuclideanSpace ℝ (Fin 3)) :
    spinProjector n = !![(1 + (n 2 : ℂ)) / 2, ((n 0 : ℂ) - (n 1 : ℂ) * I) / 2;
      ((n 0 : ℂ) + (n 1 : ℂ) * I) / 2, (1 - (n 2 : ℂ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinProjector, SU2Rep.pauliMatrix, Fin.sum_univ_three, div_eq_inv_mul] <;> ring

/-- The squared length of a vector of space, in complex coordinates. -/
theorem sum_sq_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq n
  rw [hn, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  exact_mod_cast h.symm

/-- The matrix `P(n)` is Hermitian. -/
theorem isHermitian_spinProjector (n : EuclideanSpace ℝ (Fin 3)) :
    (spinProjector n).IsHermitian := by
  rw [spinProjector_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, sub_eq_add_neg]

/-- For a unit vector `n` it is idempotent. -/
theorem spinProjector_mul_self {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    spinProjector n * spinProjector n = spinProjector n := by
  have h := sum_sq_of_norm_eq_one hn
  rw [spinProjector_eq, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (1 / 4 : ℂ) * h - (1 / 4 : ℂ) * (n 1 : ℂ) ^ 2 * I_sq
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * h - (1 / 4 : ℂ) * (n 1 : ℂ) ^ 2 * I_sq

/-- For a unit vector `n` the matrix `n · σ` is the identity on the image of `P(n)`. -/
theorem sum_pauliMatrix_mul_spinProjector {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    (∑ a, (n a : ℂ) • SU2Rep.pauliMatrix a) * spinProjector n = spinProjector n := by
  have h : ∑ a, (n a : ℂ) • SU2Rep.pauliMatrix a = (2 : ℂ) • spinProjector n - 1 := by
    rw [spinProjector, smul_smul]
    norm_num
  rw [h, sub_mul, smul_mul_assoc, spinProjector_mul_self hn, one_mul, two_smul,
    add_sub_cancel_right]

/-- The invariant of one direction is `1`. -/
theorem bargmannInvariant_singleton (a : EuclideanSpace ℝ (Fin 3)) : bargmannInvariant [a] = 1 := by
  simp only [bargmannInvariant, List.map_cons, List.map_nil, List.prod_singleton, spinProjector_eq,
    trace_fin_two_of]
  ring

/-- The invariant of two directions `a`, `b` is `(1 + a · b) / 2`. -/
theorem bargmannInvariant_pair (a b : EuclideanSpace ℝ (Fin 3)) :
    bargmannInvariant [a, b] = ((1 + inner ℝ a b) / 2 : ℝ) := by
  simp only [bargmannInvariant, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    spinProjector_eq, mul_fin_two, trace_fin_two_of, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  linear_combination (-1 / 2 : ℂ) * (a 1 : ℂ) * (b 1 : ℂ) * I_sq

/-- The invariant of three directions `a`, `b`, `c` is
`(1 + a · b + b · c + c · a + i a · (b × c)) / 4`. -/
theorem bargmannInvariant_triple (a b c : EuclideanSpace ℝ (Fin 3)) :
    bargmannInvariant [a, b, c] = ((1 + inner ℝ a b + inner ℝ b c + inner ℝ c a : ℝ) +
      ((a.ofLp ⬝ᵥ (crossProduct b.ofLp c.ofLp) : ℝ) : ℂ) * I) / 4 := by
  simp only [bargmannInvariant, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    spinProjector_eq, mul_fin_two, trace_fin_two_of, PiLp.inner_apply, Fin.sum_univ_three,
    cross_apply, vec3_dotProduct]
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- Opposite directions have the invariant `0`: their spinors are orthogonal. -/
theorem bargmannInvariant_neg {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) :
    bargmannInvariant [a, -a] = 0 := by
  rw [bargmannInvariant_pair, inner_neg_right, real_inner_self_eq_norm_sq, ha]
  norm_num

/-- The invariant of the three axes, the corners of the positive octant, is `(1 + i) / 4`. -/
theorem bargmannInvariant_axes :
    bargmannInvariant [EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = (1 + I) / 4 := by
  rw [bargmannInvariant_triple]
  simp [cross_apply, EuclideanSpace.inner_single_left]

/-- A cyclic permutation of the directions does not change the invariant. -/
theorem bargmannInvariant_append_comm (l l' : List (EuclideanSpace ℝ (Fin 3))) :
    bargmannInvariant (l ++ l') = bargmannInvariant (l' ++ l) := by
  simp only [bargmannInvariant, List.map_append, List.prod_append]
  exact trace_mul_comm _ _

/-- The reversed sequence has the conjugate invariant. -/
theorem bargmannInvariant_reverse (l : List (EuclideanSpace ℝ (Fin 3))) :
    bargmannInvariant l.reverse = star (bargmannInvariant l) := by
  have h : l.map (conjTranspose ∘ spinProjector) = l.map spinProjector :=
    List.map_congr_left fun n _ => isHermitian_spinProjector n
  rw [bargmannInvariant, bargmannInvariant, ← trace_conjTranspose, conjTranspose_list_prod,
    List.map_map, h, List.map_reverse]

/-- The product of the projectors onto a sequence of spinors. -/
theorem prod_ofFn_vecMulVec {m : ℕ} (ψ : Fin (m + 1) → Fin 2 → ℂ) :
    (List.ofFn fun k => vecMulVec (ψ k) (star (ψ k))).prod =
      (∏ k : Fin m, star (ψ k.castSucc) ⬝ᵥ ψ k.succ) •
        vecMulVec (ψ 0) (star (ψ (Fin.last m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun k => ψ k.succ, Fin.prod_univ_succ, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm]
    rfl

/-- **Bargmann's formula.** The invariant of the directions of a sequence of unit spinors is the
cyclic product of their inner products. -/
theorem bargmannInvariant_ofFn {m : ℕ} (n : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (ψ : Fin (m + 1) → Fin 2 → ℂ)
    (h : ∀ k, spinProjector (n k) = vecMulVec (ψ k) (star (ψ k))) :
    bargmannInvariant (List.ofFn n) = ∏ k, star (ψ k) ⬝ᵥ ψ (k + 1) := by
  have e : spinProjector ∘ n = fun k => vecMulVec (ψ k) (star (ψ k)) := funext h
  rw [bargmannInvariant, List.map_ofFn, e, prod_ofFn_vecMulVec, trace_smul, trace_vecMulVec,
    Fin.prod_univ_castSucc, Fin.last_add_one, dotProduct_comm, smul_eq_mul]
  simp only [Fin.coeSucc_eq_succ]

end Published3.BargmannInvariantSanity

end
