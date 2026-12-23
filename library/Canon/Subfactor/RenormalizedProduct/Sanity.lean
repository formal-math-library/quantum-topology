import Mathlib
import Canon.Subfactor.RenormalizedProduct
import Canon.Subfactor.RenormalizedProjection.Sanity
import Canon.Lemmas.Subfactor.TowerDescent

/-!
# Tests for the products `v_k` of the renormalised Jones projections

The element `v_k = renormalizedProduct h k` of a Jones tower is `E 1` for `k = 1` and `E 2 * E 1`
for `k = 2`, and in general it is `δ ^ k` times the descending word `e k * ⋯ * e 1` in the Jones
projections. It lies in the relative commutant of `T 0` in the level `T (k + 1)`, as Jones states
with its definition, and it satisfies the two identities that he notes there:
`v_k^* * v_k = δ • E 1` and `v_k * x * v_k^* = δ • (E_N x * E k)` for `x` in `M`. Its trace is
`δ ^ (-k)`.

The order of the factors matters, and so does the level: unless `N = M`, the element `v_2` is not
the ascending product `E 1 * E 2`, and the element `v_k`, `k ≥ 1`, does not lie in the level `T k`
below its own. In the tower of a factor in its `n × n` matrices, `v_k` is `n ^ k` times the
descending word in the Jones projections of the tower of matrix algebras.
-/

namespace Subfactor

namespace RenormalizedProductSanity

open VonNeumannAlgebra RenormalizedProjectionSanity

open scoped ENNReal

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Values -/

/-- **The first two values.** `v_1 = E 1` and `v_2 = E 2 * E 1`: the factor of highest index
stands on the left. -/
theorem renormalizedProduct_one_and_two (h : IsJonesTower N M T e tr) :
    (renormalizedProduct h 1 : B) = renormalizedProjection h 1 ∧
      (renormalizedProduct h 2 : B) = renormalizedProjection h 2 * renormalizedProjection h 1 := by
  have h1 : (renormalizedProduct h 1 : B) = renormalizedProjection h 1 * 1 := rfl
  have h2 : (renormalizedProduct h 2 : B) =
      renormalizedProjection h 2 * renormalizedProduct h 1 := rfl
  rw [h2, h1, mul_one]
  exact ⟨rfl, rfl⟩

/-- **`v_k` in the Jones projections.** `v_k = δ ^ k • (e k * ⋯ * e 1)`. -/
theorem renormalizedProduct_eq_smul_down (h : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProduct h k : B) = (jonesDelta N M : ℂ) ^ k • Tower.down e 1 k := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, Tower.down_zero]
    rfl
  | succ k ih =>
    rw [← Tower.smul_down_one_succ, ← ih]
    rfl

/-! ### The properties stated by the source -/

/-- **`v_k` lies in `N' ∩ M_k`.** The element `v_k` lies in the relative commutant of the level
`T 0` in the level `T (k + 1)`. -/
theorem renormalizedProduct_mem_relativeCommutant (h : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProduct h k : B) ∈ relativeCommutant (T 0) (T (k + 1)) := by
  rw [renormalizedProduct_eq_smul_down]
  exact (relativeCommutant (T 0) (T (k + 1))).smul_mem
    (Tower.down_mem_relativeCommutant h.isAlgebraic le_rfl k (by omega)) _

/-- **Jones's first note.** `v_k^* * v_k = δ • E 1` for `k ≥ 1`. -/
theorem star_renormalizedProduct_mul_self (h : IsJonesTower N M T e tr) (k : ℕ) :
    star (renormalizedProduct h (k + 1) : B) * renormalizedProduct h (k + 1) =
      (jonesDelta N M : ℂ) • (renormalizedProjection h 1 : B) := by
  rw [renormalizedProduct_eq_smul_down]
  exact Tower.star_smul_down_one_mul_self h.isAlgebraic (Complex.conj_ofReal _)
    (jonesDelta_pos_and_sq_mul_tr_e h).2 k

/-- **Jones's second note.** `v_k * x * v_k^* = δ • (E_N x * E k)` for `k ≥ 1` and `x` in `M`:
here `y` in `T 0` is the conditional expectation of `x`, the element with
`e 1 * x * e 1 = y * e 1`. -/
theorem renormalizedProduct_mul_mul_star (h : IsJonesTower N M T e tr) (k : ℕ) {x y : B}
    (hy : y ∈ T 0) (hxy : e 1 * x * e 1 = y * e 1) :
    (renormalizedProduct h (k + 1) : B) * x * star (renormalizedProduct h (k + 1) : B) =
      (jonesDelta N M : ℂ) • (y * (renormalizedProjection h (k + 1) : B)) := by
  rw [renormalizedProduct_eq_smul_down]
  exact Tower.smul_down_one_mul_mul_star h.isAlgebraic (Complex.conj_ofReal _)
    (jonesDelta_pos_and_sq_mul_tr_e h).2 k hy hxy

/-- **The trace of `v_k`.** `δ ^ k * tr v_k = 1`; in particular `v_k` is not zero. -/
theorem jonesDelta_pow_mul_tr_renormalizedProduct (h : IsJonesTower N M T e tr) (k : ℕ) :
    (jonesDelta N M : ℂ) ^ k * tr (renormalizedProduct h k : B) = 1 := by
  rw [renormalizedProduct_eq_smul_down]
  exact Tower.pow_mul_tr_smul_down_one h.isAlgebraic (jonesDelta_pos_and_sq_mul_tr_e h).2 k

/-! ### What `v_k` is not -/

/-- Unless `N = M`, the Markov constant is not `1`. -/
private theorem tau_ne_one (h : IsJonesTower N M T e tr) (hNM : N ≠ M) : tr (e 1) ≠ 1 := by
  intro hτ
  obtain ⟨hpos, h2⟩ := jonesDelta_pos_and_sq_mul_tr_e h
  rw [hτ, mul_one] at h2
  have h3 : jonesDelta N M ^ 2 = 1 := by exact_mod_cast h2
  have h4 : jonesDelta N M = 1 := by nlinarith
  exact hNM ((jonesDelta_eq_one_iff h).1 h4)

/-- `δ` is not zero. -/
private theorem jonesDelta_ne_zero (h : IsJonesTower N M T e tr) : (jonesDelta N M : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (jonesDelta_pos_and_sq_mul_tr_e h).1.ne'

/-- **`v_k` is not in the level below.** Unless `N = M`, the element `v_k`, `k ≥ 1`, of the level
`T (k + 1)` does not lie in the level `T k`. -/
theorem renormalizedProduct_notMem_level (h : IsJonesTower N M T e tr) (hNM : N ≠ M) (k : ℕ) :
    (renormalizedProduct h (k + 1) : B) ∉ T (k + 1) := by
  rw [renormalizedProduct_eq_smul_down]
  exact Tower.smul_down_one_notMem h.isAlgebraic (tau_ne_one h hNM)
    (pow_ne_zero _ (jonesDelta_ne_zero h)) k

/-- **The order of the factors matters.** Unless `N = M`, the element `v_2 = E 2 * E 1` is not the
ascending product `E 1 * E 2`. -/
theorem renormalizedProduct_two_ne (h : IsJonesTower N M T e tr) (hNM : N ≠ M) :
    (renormalizedProduct h 2 : B) ≠ renormalizedProjection h 1 * renormalizedProjection h 2 := by
  rw [(renormalizedProduct_one_and_two h).2]
  exact Tower.smul_e_two_mul_smul_e_one_ne h.isAlgebraic (tau_ne_one h hNM) (jonesDelta_ne_zero h)

/-! ### Instances -/

/-- **At index `4`.** There is a Jones tower of index `4` in which `v_2^* * v_2 = 4 • e 1` and
`tr v_2 = 1 / 4`. -/
theorem exists_renormalizedProduct_index_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      jonesIndex N M = 4 ∧
        star (renormalizedProduct h 2 : B) * renormalizedProduct h 2 = (4 : ℂ) • e 1 ∧
        tr (renormalizedProduct h 2 : B) = 1 / 4 := by
  obtain ⟨N, M, B, i1, i2, i3, i4, T, e, tr, h, hidx⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq 2 two_ne_zero
  have hd : jonesDelta N M = 2 := by
    rw [jonesDelta_of_jonesIndex_eq_sq hidx]; norm_num
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, i1, i2, i3, i4, T, e, tr, h,
    by rw [hidx]; norm_num, ?_, ?_⟩
  · rw [star_renormalizedProduct_mul_self h 1]
    change (jonesDelta N M : ℂ) • (jonesDelta N M : ℂ) • e 1 = _
    rw [hd, smul_smul]
    norm_num
  · have h1 := jonesDelta_pow_mul_tr_renormalizedProduct h 2
    rw [hd] at h1
    have h2 : ((2 : ℝ) : ℂ) ^ 2 = 4 := by norm_num
    rw [h2] at h1
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm]
    exact h1

open MatrixAmplification JonesAmplification in
open scoped TensorProduct in
/-- **`v_k` for a factor in its matrices.** For a factor `M₀` of type II₁ sitting diagonally in
the `n × n` matrices over it, in the tower of tensor powers of the matrix algebra, `v_k` is
`n ^ k` times the descending word in the Jones projections of that tower. -/
theorem renormalizedProduct_diagonalAlgebra (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor)
    {τ : (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) → ℂ}
    (hτ : (diagonalAlgebra (Fin n) M₀).IsTrace τ) (k : ℕ) :
    (renormalizedProduct (JonesTowerSanity.isJonesTower_diagonalAlgebra n hM₀ hτ).1 k :
        TensorTower n ⊗[ℂ] (diagonalAlgebra (Fin n) M₀).toStarSubalgebra) =
      (n : ℂ) ^ k • (Tower.down (TensorTower.jones n) 1 k ⊗ₜ[ℂ]
        (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra)) := by
  rw [renormalizedProduct_eq_smul_down,
    jonesDelta_of_jonesIndex_eq_sq (JonesTowerSanity.isJonesTower_diagonalAlgebra n hM₀ hτ).2.2,
    Complex.ofReal_natCast]
  congr 1
  have key : ∀ k i : ℕ,
      Tower.down (fun j => TensorTower.jones n j ⊗ₜ[ℂ]
        (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra)) i k =
      Tower.down (TensorTower.jones n) i k ⊗ₜ[ℂ]
        (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra) := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [Tower.down_succ, Tower.down_succ, ih (i + 1), Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
  exact key k 1

end RenormalizedProductSanity

end Subfactor
