import Canon.Topology.Knot.KhovanovRozansky.ArcFactorization
import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.KhovanovRozansky.Resolution
import Mathlib.Tactic

/-!
# Tests for the factorization of an arc

The quotient `π_ij` is computed for `n = 1` and `n = 2`, it is the only polynomial whose product
with `xᵢ - xⱼ` is `xᵢⁿ⁺¹ - xⱼⁿ⁺¹`, and on the diagonal `xᵢ = xⱼ` it is the derivative
`(n + 1) xⁿ`. Reversing the arc keeps the first map and changes the sign of the second. The
factorization is not contractible for `n ≥ 1`, and it is for `n = 0`. An arc whose two ends carry
one mark has the cohomology `ℚ[x]/(xⁿ)` of a circle, in odd parity. The factorization agrees with
the arc factorization at two elements of an arbitrary ring, with the rank-one free factorization
and with the graded factorization of an arc.
-/

namespace KhovanovRozansky

universe u

open MvPolynomial CategoryTheory

variable {E : Type u}

/-- The value of the first map of `L_ij` at `1`, written out. -/
theorem arcDuplex_d₀_one (n : ℕ) (i j : E) :
    (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ)
      = ∑ k ∈ Finset.range (n + 1), X i ^ k * X j ^ (n - k) :=
  mul_one _

/-- Property. The first map of `L_ij` is a multiplication: by its value at `1`. -/
theorem arcDuplex_d₀_apply (n : ℕ) (i j : E) (r : MvPolynomial E ℚ) :
    (arcDuplex E n i j).d₀ r = (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) * r := by
  rw [arcDuplex_d₀_one]
  rfl

/-- Value. The second map of `L_ij` is the multiplication by `xᵢ - xⱼ`, the variable at the head
of the arc minus the variable at its tail. -/
theorem arcDuplex_d₁_apply (n : ℕ) (i j : E) (r : MvPolynomial E ℚ) :
    (arcDuplex E n i j).d₁ r = (X i - X j) * r :=
  rfl

/-- Value. For `n = 1` the first map of `L_ij` is the multiplication by `xᵢ + xⱼ`. -/
theorem arcDuplex_one_d₀_one (i j : E) :
    (arcDuplex E 1 i j).d₀ (1 : MvPolynomial E ℚ) = X i + X j := by
  rw [arcDuplex_d₀_one, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Value. For `n = 2` the first map of `L_ij` is the multiplication by
`xᵢ² + xᵢ xⱼ + xⱼ²`. -/
theorem arcDuplex_two_d₀_one (i j : E) :
    (arcDuplex E 2 i j).d₀ (1 : MvPolynomial E ℚ) = X i ^ 2 + X i * X j + X j ^ 2 := by
  rw [arcDuplex_d₀_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Property. The first map is the multiplication by a quotient of `xᵢⁿ⁺¹ - xⱼⁿ⁺¹` by
`xᵢ - xⱼ`. -/
theorem arcDuplex_d₀_one_mul_sub (n : ℕ) (i j : E) :
    (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) * (X i - X j)
      = X i ^ (n + 1) - X j ^ (n + 1) := by
  have h := LinearMap.congr_fun (arcDuplex E n i j).d₁_comp_d₀ (1 : MvPolynomial E ℚ)
  rw [LinearMap.comp_apply, arcDuplex_d₁_apply] at h
  rw [mul_comm, h]
  simp

/-- Property. For two different marks the quotient is unique: a polynomial whose product with
`xᵢ - xⱼ` is `xᵢⁿ⁺¹ - xⱼⁿ⁺¹` is the one by which the first map multiplies. -/
theorem eq_arcDuplex_d₀_one (n : ℕ) {i j : E} (hij : i ≠ j) (q : MvPolynomial E ℚ)
    (hq : q * (X i - X j) = X i ^ (n + 1) - X j ^ (n + 1)) :
    q = (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) := by
  have hne : (X i - X j : MvPolynomial E ℚ) ≠ 0 := fun h =>
    hij (X_injective (sub_eq_zero.1 h))
  exact mul_right_cancel₀ hne (hq.trans (arcDuplex_d₀_one_mul_sub n i j).symm)

/-- Value. On the diagonal, where all variables are set equal to one variable `x`, the quotient
`π_ij` becomes the derivative `(n + 1) xⁿ` of `xⁿ⁺¹`. -/
theorem rename_arcDuplex_d₀_one (n : ℕ) (i j : E) :
    rename (fun _ : E => ()) ((arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ))
      = ((n : MvPolynomial Unit ℚ) + 1) * X () ^ n := by
  rw [arcDuplex_d₀_one, map_sum]
  have h : ∀ k ∈ Finset.range (n + 1),
      rename (fun _ : E => ()) (X i ^ k * X j ^ (n - k) : MvPolynomial E ℚ)
        = (X () ^ n : MvPolynomial Unit ℚ) := by
    intro k hk
    have hk' : k + (n - k) = n := by
      have := Finset.mem_range.1 hk
      omega
    rw [map_mul, map_pow, map_pow, rename_X, rename_X, ← pow_add, hk']
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Property. Reversing the arc keeps the first map: `π_ji = π_ij`. -/
theorem arcDuplex_d₀_one_swap (n : ℕ) (i j : E) :
    (arcDuplex E n j i).d₀ (1 : MvPolynomial E ℚ)
      = (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) := by
  rw [arcDuplex_d₀_one, arcDuplex_d₀_one, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n - k) = k := by omega
  rw [e1, e2, mul_comm]

/-- Property. Reversing the arc changes the sign of the second map, as it changes the sign of
the potential. -/
theorem arcDuplex_d₁_swap (n : ℕ) (i j : E) (r : MvPolynomial E ℚ) :
    (arcDuplex E n j i).d₁ r = -((arcDuplex E n i j).d₁ r : MvPolynomial E ℚ) := by
  rw [arcDuplex_d₁_apply, arcDuplex_d₁_apply]
  ring

/-- Value. For `n ≥ 1` the quotient `π_ij` vanishes at the origin. -/
theorem constantCoeff_arcDuplex_d₀_one (n : ℕ) (hn : 1 ≤ n) (i j : E) :
    constantCoeff ((arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) : MvPolynomial E ℚ) = 0 := by
  rw [arcDuplex_d₀_one, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [map_mul, map_pow, map_pow, constantCoeff_X, constantCoeff_X]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have : n - k ≠ 0 := by omega
    rw [zero_pow this, mul_zero]
  · rw [zero_pow (by omega), zero_mul]

/-- Non-example. For `n ≥ 1` the factorization `L_ij` is not contractible: its identity is not
homotopic to zero, since both `π_ij` and `xᵢ - xⱼ` vanish at the origin. -/
theorem not_homotopic_id_arcDuplex (n : ℕ) (hn : 1 ≤ n) (i j : E) :
    ¬ Nonempty (Duplex.Homotopy (𝟙 (arcDuplex E n i j)) 0) := by
  rintro ⟨h⟩
  have e := LinearMap.congr_fun h.eq₀ (1 : MvPolynomial E ℚ)
  have e1 : h.h₁ ((arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ))
      = (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ)
        * (h.h₁ (1 : MvPolynomial E ℚ) : MvPolynomial E ℚ) := by
    have := h.h₁.map_smul ((arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ) : MvPolynomial E ℚ)
      (1 : MvPolynomial E ℚ)
    rw [smul_eq_mul, mul_one] at this
    exact this
  have e3 : (1 : MvPolynomial E ℚ)
      = (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ)
          * (h.h₁ (1 : MvPolynomial E ℚ) : MvPolynomial E ℚ)
        + (X i - X j) * (h.h₀ (1 : MvPolynomial E ℚ) : MvPolynomial E ℚ) := by
    rw [← e1]
    simpa using e
  have e5 := congrArg constantCoeff e3
  rw [map_one, map_add, map_mul, map_mul, constantCoeff_arcDuplex_d₀_one n hn, map_sub,
    constantCoeff_X, constantCoeff_X] at e5
  norm_num at e5

/-- Example. For `n = 0` the quotient is `1` and the factorization `R --1--> R --(xᵢ - xⱼ)--> R`
is contractible. -/
theorem homotopic_id_arcDuplex_zero (i j : E) :
    Nonempty (Duplex.Homotopy (𝟙 (arcDuplex E 0 i j)) 0) := by
  refine ⟨⟨0, LinearMap.id, LinearMap.ext fun r => ?_, LinearMap.ext fun r => ?_⟩⟩
  · show r - 0 = (∑ k ∈ Finset.range 1, X i ^ k * X j ^ (0 - k)) * r + (X i - X j) * 0
    rw [Finset.sum_range_one]
    ring
  · show r - 0 = 0 + (∑ k ∈ Finset.range 1, X i ^ k * X j ^ (0 - k)) * r
    rw [Finset.sum_range_one]
    ring

/-- Value. The quotient of an arc whose two ends carry one mark `i` is `(n + 1) xᵢⁿ`. -/
theorem arcDuplex_self_d₀_one (n : ℕ) (i : E) :
    (arcDuplex E n i i).d₀ (1 : MvPolynomial E ℚ) = C ((n : ℚ) + 1) * X i ^ n := by
  rw [arcDuplex_d₀_one]
  have h : ∀ k ∈ Finset.range (n + 1),
      (X i ^ k * X i ^ (n - k) : MvPolynomial E ℚ) = X i ^ n := by
    intro k hk
    have hk' : k + (n - k) = n := by
      have := Finset.mem_range.1 hk
      omega
    rw [← pow_add, hk']
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  simp only [map_add, map_natCast, map_one]

/-- Example. An arc whose two ends carry one mark `i`, that is, a circle with one mark: the
second map vanishes and the first one is injective with image the ideal generated by `xᵢⁿ`, so
the cohomology is `ℚ[x]/(xⁿ)` in odd parity and zero in even parity. -/
theorem arcDuplex_self (n : ℕ) (i : E) :
    (arcDuplex E n i i).d₁ = 0 ∧ LinearMap.ker (arcDuplex E n i i).d₀ = ⊥
      ∧ ∀ r : MvPolynomial E ℚ, r ∈ LinearMap.range (arcDuplex E n i i).d₀
        ↔ (X i ^ n : MvPolynomial E ℚ) ∣ r := by
  have hc : (C ((n : ℚ) + 1) : MvPolynomial E ℚ) * C (((n : ℚ) + 1)⁻¹) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (by positivity), C_1]
  refine ⟨LinearMap.ext fun r => ?_, ?_, fun r => ?_⟩
  · show (X i - X i) * (r : MvPolynomial E ℚ) = 0
    simp
  · refine (LinearMap.ker_eq_bot').2 fun r hr => ?_
    rw [arcDuplex_d₀_apply, arcDuplex_self_d₀_one] at hr
    have h1 : (C ((n : ℚ) + 1) : MvPolynomial E ℚ) * X i ^ n ≠ 0 :=
      mul_ne_zero (fun h0 => by simp [h0] at hc) (pow_ne_zero n (X_ne_zero i))
    exact (mul_eq_zero.1 hr).resolve_left h1
  · rw [LinearMap.mem_range]
    constructor
    · rintro ⟨s, rfl⟩
      rw [arcDuplex_d₀_apply, arcDuplex_self_d₀_one]
      exact ⟨C ((n : ℚ) + 1) * s, by ring⟩
    · rintro ⟨s, rfl⟩
      refine ⟨C (((n : ℚ) + 1)⁻¹) * s, ?_⟩
      rw [arcDuplex_d₀_apply, arcDuplex_self_d₀_one]
      calc C ((n : ℚ) + 1) * X i ^ n * (C (((n : ℚ) + 1)⁻¹) * s)
          = C ((n : ℚ) + 1) * C (((n : ℚ) + 1)⁻¹) * (X i ^ n * s) := by ring
        _ = X i ^ n * s := by rw [hc, one_mul]

/-- The sum that defines `π` is the divided difference computed by recursion. -/
theorem sum_pow_mul_pow_eq_divDiffPow (x y : MvPolynomial E ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) = divDiffPow x y m := by
  induction m with
  | zero => simp [divDiffPow]
  | succ m ih =>
    rw [divDiffPow, ← ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : m + 1 - (k + 1) = m - k := by omega
    rw [e]
    ring

/-- Property. The rank-one free factorization with the entries `divDiffPow xᵢ xⱼ n` and
`xᵢ - xⱼ`, which the factorization of a resolved crossing tensors for its two arcs, has the
matrix with the entries `π_ij` and `xᵢ - xⱼ` of `L_ij`. -/
theorem rankOne_divDiffPow_d (n : ℕ) (i j : E) :
    (FreeFactorization.rankOne (divDiffPow (X i : MvPolynomial E ℚ) (X j) n) (X i - X j)
        (1 - n)).d
      = !![0, (arcDuplex E n i j).d₁ (1 : MvPolynomial E ℚ);
          (arcDuplex E n i j).d₀ (1 : MvPolynomial E ℚ), 0] := by
  rw [arcDuplex_d₀_one, sum_pow_mul_pow_eq_divDiffPow, arcDuplex_d₁_apply, mul_one]
  rfl

/-- Property. The graded factorization `L^i_j` of an arc has the same two maps as `L_ij`: its
differential sends the basis element of the even part to `π_ij` times that of the odd part, and
the latter to `xᵢ - xⱼ` times the former. -/
theorem arcFactorizationB_d {ι : Type} (n : ℕ) (i j : ι) :
    (arcFactorizationB n i j).d
      = Matrix.toLin' !![0, (arcDuplex ι n i j).d₁ (1 : MvPolynomial ι ℚ);
          (arcDuplex ι n i j).d₀ (1 : MvPolynomial ι ℚ), 0] := by
  rw [arcDuplex_d₀_one, arcDuplex_d₁_apply, mul_one]
  rfl

end KhovanovRozansky
