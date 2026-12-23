import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenusOneSpace
import Mathlib.LinearAlgebra.Trace

/-!
# A trace on the state space of the torus at even level

At a primitive `4 r`-th root of unity the colours `0, …, r - 2` of the longitude span the state
space of the torus. A polynomial in the meridian that picks out the colour `k` times the colour
`2 k` of the longitude has trace one, for `2 k ≤ r - 2`.

## Main results

* `Canon.GenusOneSpace.span_colour_eq_top_of_four_mul`
* `Canon.GenusOneSpace.trace_longitude_mul_meridian`
-/

noncomputable section

open Polynomial Canon.Skein.Torus Canon.Skein.Torus.Vacuum

namespace Canon.GenusOneSpace

variable {K : Type*} [Field K] {A : Kˣ}

/-- The colour `m` of the longitude moves the colour `j` to `j - m`, `j - m + 2`, …, `j + m`. -/
lemma aeval_chebyshevS_colour (m : ℕ) (j : ℤ) :
    torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K (m : ℤ))) (colour A j) =
      ∑ i ∈ Finset.range (m + 1), colour A (j - m + 2 * i) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [longitude_colour, Finset.sum_range_succ]
    ring_nf
    rw [add_comm]
  | more m ih ih' =>
    have e := Chebyshev.S_add_two K (m : ℤ)
    rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl, e,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, map_sub, map_sub, map_mul, map_mul,
      aeval_X, LinearMap.sub_apply, Module.End.mul_apply, ih', ih, map_sum]
    let g : ℕ → bhmvStateSpace K A [1] := fun i => colour A (j - ((m : ℤ) + 2) + 2 * (i : ℤ))
    have h₁ : ∀ i : ℕ, torusOperator A (threaded A 1 0)
        (colour A (j - ((m + 1 : ℕ) : ℤ) + 2 * (i : ℤ))) = g (i + 1) + g i := fun i => by
      rw [longitude_colour]
      simp only [g]
      push_cast
      congr 2 <;> ring
    have h₂ : ∀ i : ℕ, colour A (j - (m : ℤ) + 2 * (i : ℤ)) = g (i + 1) := fun i => by
      simp only [g]
      push_cast
      congr 1
      ring
    simp only [h₁, h₂, Finset.sum_add_distrib]
    show _ = ∑ i ∈ Finset.range (m + 1 + 1 + 1), g i
    rw [Finset.sum_range_succ (fun i => g (i + 1)) (m + 1), Finset.sum_range_succ g (m + 1 + 1)]
    abel

variable {r : ℕ} (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : K) (4 * r))
include hr hA

lemma sub_ne_zero_of_four_mul :
    ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0 := fun h => by
  have h4 : A ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 - -2 by norm_num, zpow_sub, ← Units.ext (sub_eq_zero.1 h), mul_inv_cancel]
  have := Int.le_of_dvd four_pos
    (((IsPrimitiveRoot.coe_units_iff.1 hA).zpow_eq_one_iff_dvd _).1 h4)
  omega

omit hr in
/-- Exponents matter modulo `4 r`. -/
lemma zpow_eq_of_dvd {m n : ℤ} (h : ((4 * r : ℕ) : ℤ) ∣ m - n) : A ^ m = A ^ n := by
  rw [← div_eq_one, div_eq_mul_inv, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  exact ((IsPrimitiveRoot.coe_units_iff.1 hA).zpow_eq_one_iff_dvd _).2 h

/-- The colour `r - 1` is zero. -/
theorem colour_sub_one_of_four_mul : colour A ((r : ℤ) - 1) = 0 := by
  have hq := sub_ne_zero_of_four_mul hr hA
  refine apply_eq_zero (funext fun n => ?_)
  rw [sequence_chebyshevS hq, sub_add_cancel, Pi.zero_apply]
  refine mul_eq_zero_of_right _ ((mul_eq_zero.1 ?_).resolve_left hq)
  rw [sub_mul_qInt_sq, zpow_eq_of_dvd hA (m := 2 * (n * (r : ℤ))) (n := -(2 * (n * (r : ℤ))))
    ⟨n, by push_cast; ring⟩, sub_self]

/-- The colours `0, …, r - 2` span the state space of the torus. -/
theorem span_colour_eq_top_of_four_mul :
    Submodule.span K (Set.range fun i : Fin (r - 1) => colour A i) = ⊤ := by
  have hq := sub_ne_zero_of_four_mul hr hA
  have hcol : ∀ j : ℤ, -1 ≤ j → j ≤ (r : ℤ) - 1 →
      colour A j ∈ Submodule.span K (Set.range fun i : Fin (r - 1) => colour A i) := by
    intro j h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · simp [colour]
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [colour_sub_one_of_four_mul hr hA]
      exact zero_mem _
    · lift j to ℕ using (by omega)
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  refine eq_top_of_invariant hq (by simpa [colour] using hcol 0 (by omega) (by omega))
    (fun w hw => ?_) fun w hw => ?_
  · refine (Submodule.span_le (p := Submodule.comap (torusOperator A (threaded A 1 0))
      (Submodule.span K (Set.range fun i : Fin (r - 1) => colour A i)))).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [longitude_colour]
    exact add_mem (hcol ((i : ℕ) + 1) (by omega) (by omega))
      (hcol ((i : ℕ) - 1) (by omega) (by omega))
  · refine (Submodule.span_le (p := Submodule.comap (torusOperator A (threaded A 0 1))
      (Submodule.span K (Set.range fun i : Fin (r - 1) => colour A i)))).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [meridian_colour hq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The state space of the torus is finite dimensional. -/
theorem finite_of_four_mul : Module.Finite K (bhmvStateSpace K A [1]) :=
  ⟨span_colour_eq_top_of_four_mul hr hA ▸
    Submodule.fg_span (Set.finite_range fun i : Fin (r - 1) => colour A i)⟩

/-- A colour up to `r - 2` is not zero. -/
theorem colour_ne_zero {j : ℕ} (hj : j + 2 ≤ r) : colour A (j : ℤ) ≠ 0 := fun h => by
  have hq := sub_ne_zero_of_four_mul hr hA
  have e := congrArg (pairing A) h
  rw [pairing_colour hq, map_zero] at e
  have h0 := (mul_eq_zero.1 e).resolve_left (Units.ne_zero _)
  rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl] at h0
  refine qInt_ne_zero (A ^ 2) (fun h2 => ?_) h0
  rw [Units.val_pow_eq_pow_val, ← pow_mul] at h2
  have := Nat.le_of_dvd (by omega) (hA.dvd_of_pow_eq_one _ h2)
  omega

/-- The state space of the torus is not zero. -/
theorem finrank_ne_zero : Module.finrank K (bhmvStateSpace K A [1]) ≠ 0 := fun h => by
  have := finite_of_four_mul hr hA
  exact colour_ne_zero hr hA (j := 0) hr (finrank_zero_iff_forall_zero.1 h _)

/-- For `2 k ≤ r - 2` a polynomial in the meridian that picks out the colour `k`, below the
colour `2 k` of the longitude, has trace one. -/
theorem trace_longitude_mul_meridian {k : ℕ} (hk : 2 * k + 2 ≤ r) (q : K[X])
    (h : ∀ i : ℕ, i + 2 ≤ r → q.eval (meridianEigenvalue A i) = if i = k then 1 else 0) :
    LinearMap.trace K (bhmvStateSpace K A [1])
      (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K ((2 * k : ℕ) : ℤ)) *
        aeval (threaded A 0 1) q)) = 1 := by
  have hq := sub_ne_zero_of_four_mul hr hA
  have := finite_of_four_mul hr hA
  set Q := torusOperator A (aeval (threaded A 0 1) q) with hQdef
  set L := torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K ((2 * k : ℕ) : ℤ))) with hLdef
  set e := colour A (k : ℤ) with he
  have hone : Q (L e) = e := by
    rw [hLdef, he, aeval_chebyshevS_colour, map_sum, Finset.sum_eq_single_of_mem k
        (Finset.mem_range.2 (by omega))]
    · rw [hQdef, show (k : ℤ) - ((2 * k : ℕ) : ℤ) + 2 * (k : ℤ) = k by push_cast; ring,
        aeval_meridian_colour hq, h k (by omega), if_pos rfl, one_smul]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [hQdef, aeval_meridian_colour hq]
      set l : ℤ := (k : ℤ) - ((2 * k : ℕ) : ℤ) + 2 * (i : ℤ) with hl
      have hsmall : ∀ (u : ℕ), u + 2 ≤ r → u ≠ k →
          meridianEigenvalue A l = meridianEigenvalue A (u : ℤ) →
          q.eval (meridianEigenvalue A l) • colour A l = 0 := fun u hu huk e => by
        rw [e, h u hu, if_neg huk, zero_smul]
      rcases lt_trichotomy l (-1) with hl1 | hl1 | hl1
      · refine hsmall (-2 - l).toNat (by omega) (by omega) ?_
        rw [Int.toNat_of_nonneg (by omega)]
        simp only [meridianEigenvalue]
        ring_nf
      · rw [hl1]; simp [colour]
      · rcases lt_trichotomy l ((r : ℤ) - 1) with hl2 | hl2 | hl2
        · exact hsmall l.toNat (by omega) (by omega) (by rw [Int.toNat_of_nonneg (by omega)])
        · rw [hl2, colour_sub_one_of_four_mul hr hA, smul_zero]
        · refine hsmall (2 * (r : ℤ) - 2 - l).toNat (by omega) (by omega) ?_
          rw [Int.toNat_of_nonneg (by omega)]
          simp only [meridianEigenvalue]
          rw [zpow_eq_of_dvd hA (m := 2 * (2 * (r : ℤ) - 2 - l) + 2) (n := -(2 * l + 2))
              ⟨1, by push_cast; ring⟩,
            zpow_eq_of_dvd hA (m := -(2 * (2 * (r : ℤ) - 2 - l) + 2)) (n := 2 * l + 2)
              ⟨-1, by push_cast; ring⟩]
          ring
  have hrange : ∀ w, Q w ∈ Submodule.span K {e} := fun w => by
    have hw : w ∈ Submodule.span K (Set.range fun i : Fin (r - 1) => colour A i) := by
      rw [span_colour_eq_top_of_four_mul hr hA]; exact Submodule.mem_top
    refine (Submodule.span_le (p := Submodule.comap Q (Submodule.span K {e}))).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [hQdef, aeval_meridian_colour hq, h i (by omega)]
    split_ifs with hik
    · rw [one_smul, he, ← hik]; exact Submodule.mem_span_singleton_self _
    · rw [zero_smul]; exact zero_mem _
  have hne : e ≠ 0 := colour_ne_zero hr hA (by omega)
  let φ : bhmvStateSpace K A [1] →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K _ e hne).symm.toLinearMap ∘ₗ Q.codRestrict _ hrange
  have hφ : ∀ w, φ w • e = Q w := fun w => congrArg Subtype.val
    ((LinearEquiv.toSpanNonzeroSingleton K _ e hne).apply_symm_apply (Q.codRestrict _ hrange w))
  have hprod : torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K ((2 * k : ℕ) : ℤ)) *
      aeval (threaded A 0 1) q) = φ.smulRight (L e) := by
    refine LinearMap.ext fun w => ?_
    rw [map_mul, Module.End.mul_apply, LinearMap.smulRight_apply, ← map_smul, hφ]
  rw [hprod, LinearMap.trace_smulRight]
  refine smul_left_injective K hne ?_
  show φ (L e) • e = (1 : K) • e
  rw [hφ, hone, one_smul]

end Canon.GenusOneSpace

end
