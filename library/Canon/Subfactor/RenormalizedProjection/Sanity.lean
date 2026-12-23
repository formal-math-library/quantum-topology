import Mathlib
import Canon.Subfactor.RenormalizedProjection
import Canon.Subfactor.JonesTower.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Lemmas.Subfactor.MarkovConstant

/-!
# Tests for the renormalised Jones projections

The number `δ = jonesDelta N M` of an inclusion with a Jones tower is the positive number with
`δ² τ = 1` for the Markov constant `τ = tr (e 1)`, it is at least `1`, it is `1` for a factor in
itself and `n` for a factor in its `n × n` matrices, and it is `0` by default at infinite index.

The renormalised Jones projections `E i = δ • e i` satisfy the relations (4.1.8) of Jones:
`E i * E i = δ • E i`, `E i * E j = E j * E i` for `|i - j| ≥ 2`, `E i * E (i ± 1) * E i = E i`,
and `E 1 * x * E 1 = δ • (E_N x * E 1)` for `x` in `M`. They are self-adjoint, not zero, of trace
`δ⁻¹`, and a renormalised projection is a projection only at index `1`. The first one commutes
with the level `T 0` and, at index greater than `1`, not with the level `T 1`. In the tower of a
factor in its `n × n` matrices, `E i` is `n` times the Jones projection of the tower.
-/

namespace Subfactor

namespace RenormalizedProjectionSanity

open VonNeumannAlgebra

open scoped ENNReal

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The number `δ` -/

/-- **The defining property of `δ`.** In a Jones tower of `N ⊆ M` with Markov constant
`τ = tr (e 1)`, the number `δ` is positive and `δ² τ = 1`. -/
theorem jonesDelta_pos_and_sq_mul_tr_e (h : IsJonesTower N M T e tr) :
    0 < jonesDelta N M ∧ (jonesDelta N M : ℂ) ^ 2 * tr (e 1) = 1 := by
  have hpos := h.toReal_jonesIndex_pos
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  rw [← Complex.ofReal_pow, jonesDelta, Real.sq_sqrt hpos.le]
  exact h.toReal_jonesIndex_mul_tr_e

/-- **`δ` is the only positive number with `δ² τ = 1`.** -/
theorem eq_jonesDelta_of_sq_mul_tr_e (h : IsJonesTower N M T e tr) {d : ℝ} (hd : 0 < d)
    (h2 : (d : ℂ) ^ 2 * tr (e 1) = 1) : d = jonesDelta N M := by
  obtain ⟨h3, h4⟩ := jonesDelta_pos_and_sq_mul_tr_e h
  have h5 : (d : ℂ) ^ 2 = (jonesDelta N M : ℂ) ^ 2 :=
    mul_right_cancel₀ h.isAlgebraic.tau_ne_zero (h2.trans h4.symm)
  have h6 : d ^ 2 = jonesDelta N M ^ 2 := by exact_mod_cast h5
  exact (sq_eq_sq₀ hd.le h3.le).1 h6

/-- The square of `δ` is the index. -/
theorem jonesDelta_sq (h : IsJonesTower N M T e tr) :
    ENNReal.ofReal (jonesDelta N M ^ 2) = jonesIndex N M := by
  rw [jonesDelta, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.index_ne_top]

/-- `δ` is at least `1`. -/
theorem one_le_jonesDelta (h : IsJonesTower N M T e tr) : 1 ≤ jonesDelta N M := by
  have h1 := IndexSanity.one_le_jonesIndex h.isIIOneFactor_fst h.isIIOneFactor_snd h.le
  have h2 : (1 : ℝ) ≤ (jonesIndex N M).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono h.index_ne_top h1
  rw [jonesDelta, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt h2

/-- `δ = 1` exactly when the two factors coincide. -/
theorem jonesDelta_eq_one_iff (h : IsJonesTower N M T e tr) : jonesDelta N M = 1 ↔ N = M := by
  rw [← IndexSanity.jonesIndex_eq_one_iff h.isIIOneFactor_fst h.isIIOneFactor_snd h.le, jonesDelta,
    Real.sqrt_eq_one, ← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff' h.index_ne_top
      ENNReal.one_ne_top]

/-- For a factor of type II₁ in itself, `δ = 1`. -/
theorem jonesDelta_self (hM : M.IsIIOneFactor) : jonesDelta M M = 1 := by
  rw [jonesDelta, IndexSanity.jonesIndex_self hM.2.2, ENNReal.toReal_one, Real.sqrt_one]

/-- At infinite index, outside the domain of the source, `δ` is `0` by default. -/
theorem jonesDelta_of_jonesIndex_eq_top (h : jonesIndex N M = ⊤) : jonesDelta N M = 0 := by
  rw [jonesDelta, h, ENNReal.toReal_top, Real.sqrt_zero]

/-- When the index is `n²`, `δ = n`. -/
theorem jonesDelta_of_jonesIndex_eq_sq {n : ℕ} (h : jonesIndex N M = (n : ℝ≥0∞) ^ 2) :
    jonesDelta N M = n := by
  rw [jonesDelta, h, ENNReal.toReal_pow, ENNReal.toReal_natCast, Real.sqrt_sq (Nat.cast_nonneg n)]

/-- **The value of `δ` for a factor in its matrices.** For every `n ≥ 1` there are factors
`N ⊆ M` of type II₁ with a Jones tower and `δ = n`: a factor in the `n × n` matrices over it. -/
theorem exists_isJonesTower_jonesDelta_eq_natCast (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ jonesDelta N M = n := by
  obtain ⟨N, M, B, i1, i2, i3, i4, T, e, tr, h, hidx⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq n hn
  exact ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, i1, i2, i3, i4, T, e, tr, h,
    jonesDelta_of_jonesIndex_eq_sq hidx⟩

/-- **Every value of `δ` occurs.** For every real `r` that is a value of the index,
`r = 4 cos² (π / n)` with `n ≥ 3` or `r ≥ 4`, there is a Jones tower with `δ = √r`; for `n = 5`
the number `δ = 2 cos (π / 5)` is the golden ratio. -/
theorem exists_isJonesTower_jonesDelta_eq_sqrt (r : ℝ)
    (hr : (∃ n : ℕ, 3 ≤ n ∧ r = 4 * Real.cos (Real.pi / n) ^ 2) ∨ 4 ≤ r) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ jonesDelta N M = Real.sqrt r := by
  obtain ⟨H, j1, j2, j3, N, M, B, i1, i2, i3, i4, T, e, tr, h, hidx, -⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq.{0} r hr
  have hr0 : 0 ≤ r := by
    rcases hr with ⟨n, -, rfl⟩ | hr
    · positivity
    · linarith
  exact ⟨H, j1, j2, j3, N, M, B, i1, i2, i3, i4, T, e, tr, h, by
    rw [jonesDelta, hidx, ENNReal.toReal_ofReal hr0]⟩

/-! ### The renormalised projections -/

/-- At `i = 0`, where there is no Jones projection, the renormalised projection is `0`. -/
theorem renormalizedProjection_zero (h : IsJonesTower N M T e tr) :
    (renormalizedProjection h 0 : B) = 0 := by
  change (jonesDelta N M : ℂ) • e 0 = 0
  rw [h.isAlgebraic.e_zero, smul_zero]

/-- The renormalised projections of index `i ≥ 1` are not zero. -/
theorem renormalizedProjection_ne_zero (h : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProjection h (k + 1) : B) ≠ 0 := by
  have hd : (jonesDelta N M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jonesDelta_pos_and_sq_mul_tr_e h).1.ne'
  exact smul_ne_zero hd (h.isAlgebraic.e_ne_zero k)

/-- The renormalised projections are self-adjoint. -/
theorem star_renormalizedProjection (h : IsJonesTower N M T e tr) (k : ℕ) :
    star (renormalizedProjection h (k + 1) : B) = renormalizedProjection h (k + 1) := by
  change star ((jonesDelta N M : ℂ) • e (k + 1)) = (jonesDelta N M : ℂ) • e (k + 1)
  rw [star_smul, h.isAlgebraic.star_e k, Complex.star_def, Complex.conj_ofReal]

/-- **Jones (4.1.8), first relation**: `E i * E i = δ • E i`. -/
theorem renormalizedProjection_mul_self (h : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProjection h (k + 1) : B) * renormalizedProjection h (k + 1) =
      (jonesDelta N M : ℂ) • (renormalizedProjection h (k + 1) : B) :=
  (JonesTowerSanity.smul_e_mul_smul_e_of_isJonesTower h
    (Real.sq_sqrt ENNReal.toReal_nonneg) k).1

/-- **Jones (4.1.8), second relation**: `E i * E j = E j * E i` when `|i - j| ≥ 2`. -/
theorem renormalizedProjection_mul_comm (h : IsJonesTower N M T e tr) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i + 2 ≤ j) :
    (renormalizedProjection h i : B) * renormalizedProjection h j =
      renormalizedProjection h j * renormalizedProjection h i := by
  change (jonesDelta N M : ℂ) • e i * (jonesDelta N M : ℂ) • e j =
    (jonesDelta N M : ℂ) • e j * (jonesDelta N M : ℂ) • e i
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h.isAlgebraic.e_mul_comm hi hij]

/-- **Jones (4.1.8), third relation**: `E i * E (i + 1) * E i = E i` and
`E (i + 1) * E i * E (i + 1) = E (i + 1)` for `i ≥ 1`. -/
theorem renormalizedProjection_mul_mul (h : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProjection h (k + 1) : B) * renormalizedProjection h (k + 2) *
        renormalizedProjection h (k + 1) = renormalizedProjection h (k + 1) ∧
      (renormalizedProjection h (k + 2) : B) * renormalizedProjection h (k + 1) *
        renormalizedProjection h (k + 2) = renormalizedProjection h (k + 2) :=
  (JonesTowerSanity.smul_e_mul_smul_e_of_isJonesTower h
    (Real.sq_sqrt ENNReal.toReal_nonneg) k).2

/-- **Jones (4.1.8), the expectation**: `E 1 * x * E 1 = δ • (E_N x * E 1)` for `x` in the
level `T 1`, the copy of `M`, where `y = E_N x` is the element of the level `T 0`, the copy of
`N`, with the same traces against `T 0` as `x`. -/
theorem renormalizedProjection_one_mul_mul (h : IsJonesTower N M T e tr) {x y : B}
    (hx : x ∈ T 1) (hy : y ∈ T 0) (hyz : ∀ z ∈ T 0, tr (y * z) = tr (x * z)) :
    (renormalizedProjection h 1 : B) * x * renormalizedProjection h 1 =
      (jonesDelta N M : ℂ) • (y * renormalizedProjection h 1) := by
  have h1 := JonesTowerSanity.e_mul_mul_e_eq_of_isJonesTower h 0 hx hy hyz
  change (jonesDelta N M : ℂ) • e 1 * x * (jonesDelta N M : ℂ) • e 1 =
    (jonesDelta N M : ℂ) • (y * (jonesDelta N M : ℂ) • e 1)
  rw [smul_mul_assoc, smul_mul_smul_comm, h1, mul_smul_comm, smul_smul]

/-- The renormalised projections have trace `δ⁻¹`. -/
theorem tr_renormalizedProjection (h : IsJonesTower N M T e tr) (k : ℕ) :
    tr (renormalizedProjection h (k + 1) : B) = ((jonesDelta N M)⁻¹ : ℝ) := by
  obtain ⟨hd, h2⟩ := jonesDelta_pos_and_sq_mul_tr_e h
  have hd' : (jonesDelta N M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  change tr ((jonesDelta N M : ℂ) • e (k + 1)) = _
  rw [map_smul, h.isAlgebraic.tr_e k, smul_eq_mul, Complex.ofReal_inv]
  refine eq_inv_of_mul_eq_one_left ?_
  linear_combination h2

/-- The Jones projection is recovered from the renormalised one: `e i = δ⁻¹ • E i`. -/
theorem inv_jonesDelta_smul_renormalizedProjection (h : IsJonesTower N M T e tr) (i : ℕ) :
    ((jonesDelta N M : ℂ))⁻¹ • (renormalizedProjection h i : B) = e i := by
  have hd : (jonesDelta N M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jonesDelta_pos_and_sq_mul_tr_e h).1.ne'
  change ((jonesDelta N M : ℂ))⁻¹ • (jonesDelta N M : ℂ) • e i = e i
  rw [smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- **A renormalised projection is a projection only at index `1`**: `E i` is idempotent
exactly when `N = M`. -/
theorem renormalizedProjection_isIdempotentElem_iff (h : IsJonesTower N M T e tr) (k : ℕ) :
    IsIdempotentElem (renormalizedProjection h (k + 1) : B) ↔ N = M := by
  rw [← jonesDelta_eq_one_iff h, IsIdempotentElem, renormalizedProjection_mul_self h k]
  constructor
  · intro h1
    have h2 : ((jonesDelta N M : ℂ) - 1) • (renormalizedProjection h (k + 1) : B) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact_mod_cast sub_eq_zero.1 h3
    · exact absurd h3 (renormalizedProjection_ne_zero h k)
  · intro h1
    rw [h1, Complex.ofReal_one, one_smul]

/-- The first renormalised projection commutes with the level `T 0`, the copy of `N`. -/
theorem renormalizedProjection_one_mul_comm (h : IsJonesTower N M T e tr) {x : B}
    (hx : x ∈ T 0) :
    (renormalizedProjection h 1 : B) * x = x * renormalizedProjection h 1 := by
  change (jonesDelta N M : ℂ) • e 1 * x = x * (jonesDelta N M : ℂ) • e 1
  rw [smul_mul_assoc, mul_smul_comm, h.isAlgebraic.e_commute 0 hx]

/-- **The index of the first renormalised projection.** An element `x` of the level `T 1`, the
copy of `M`, commutes with `E 1` exactly when it lies in the level `T 0`, the copy of `N`. -/
theorem renormalizedProjection_one_mul_comm_iff (h : IsJonesTower N M T e tr) {x : B}
    (hx : x ∈ T 1) :
    (renormalizedProjection h 1 : B) * x = x * renormalizedProjection h 1 ↔ x ∈ T 0 := by
  have hd : (jonesDelta N M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jonesDelta_pos_and_sq_mul_tr_e h).1.ne'
  rw [h.isAlgebraic.mem_iff_commute_e 0 hx]
  change (jonesDelta N M : ℂ) • e 1 * x = x * (jonesDelta N M : ℂ) • e 1 ↔ _
  rw [smul_mul_assoc, mul_smul_comm]
  exact ⟨fun h1 => smul_right_injective B hd h1, fun h1 => by rw [h1]⟩

/-! ### Instances -/

open MatrixAmplification JonesAmplification in
open scoped TensorProduct in
/-- **The renormalised projections of a factor in its matrices.** For a factor `M₀` of type II₁
sitting diagonally in the `n × n` matrices over it, in the tower of tensor powers of the matrix
algebra, the renormalised projection `E i` is `n` times the Jones projection of the tower. -/
theorem renormalizedProjection_diagonalAlgebra (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor)
    {τ : (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) → ℂ}
    (hτ : (diagonalAlgebra (Fin n) M₀).IsTrace τ) (i : ℕ) :
    (renormalizedProjection (JonesTowerSanity.isJonesTower_diagonalAlgebra n hM₀ hτ).1 i :
        TensorTower n ⊗[ℂ] (diagonalAlgebra (Fin n) M₀).toStarSubalgebra) =
      (n : ℂ) • (TensorTower.jones n i ⊗ₜ[ℂ]
        (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra)) := by
  change (jonesDelta (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) : ℂ) • _ = _
  rw [jonesDelta_of_jonesIndex_eq_sq (JonesTowerSanity.isJonesTower_diagonalAlgebra n hM₀ hτ).2.2,
    Complex.ofReal_natCast]

/-- **The relations at index `4`.** There is a Jones tower of index `4` in which
`E 1 * E 1 = 2 • E 1`. -/
theorem exists_renormalizedProjection_mul_self :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      jonesIndex N M = 4 ∧
        (renormalizedProjection h 1 : B) * renormalizedProjection h 1 =
          (2 : ℂ) • (renormalizedProjection h 1 : B) := by
  obtain ⟨N, M, B, i1, i2, i3, i4, T, e, tr, h, hidx⟩ :=
    JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq 2 two_ne_zero
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, i1, i2, i3, i4, T, e, tr, h,
    by rw [hidx]; norm_num, ?_⟩
  rw [renormalizedProjection_mul_self h 0, jonesDelta_of_jonesIndex_eq_sq hidx]
  norm_num

/-- **The first renormalised projection does not commute with `M`.** There is a Jones tower with
an element of the level `T 1` that does not commute with `E 1`. -/
theorem exists_renormalizedProjection_not_commute :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      ∃ x ∈ T 1, (renormalizedProjection h 1 : B) * x ≠ x * renormalizedProjection h 1 := by
  obtain ⟨H, j1, j2, j3, N, M, B, i1, i2, i3, i4, T, e, tr, h, -, h01, -⟩ :=
    JonesTowerSanity.exists_isJonesTower_ne
  have h2 : ¬ T 1 ≤ T 0 := fun hle => h01 (le_antisymm (h.level_le_succ 0) hle)
  obtain ⟨x, hx1, hx0⟩ := SetLike.not_le_iff_exists.1 h2
  exact ⟨H, j1, j2, j3, N, M, B, i1, i2, i3, i4, T, e, tr, h, x, hx1, fun hc =>
    hx0 ((renormalizedProjection_one_mul_comm_iff h hx1).1 hc)⟩

end RenormalizedProjectionSanity

end Subfactor
