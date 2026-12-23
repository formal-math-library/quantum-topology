import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.Degree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.TaylorOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The order at `ω - 1` of a sum over residues of a family of bounded degree

Let `r` be prime and `ω` a primitive `r`-th root of unity. Let `G` assign an integral Laurent
polynomial to every tuple of natural numbers, so that at `exp h` it agrees with a family of excess
`D`. Then its sum at `ω` over the tuples below `r` is, among algebraic integers, a multiple of
`(ω - 1) ^ k` for `2 k ≤ m (r - 1) + D + 1`, with `m` the length of the tuples.

In one variable the sum is `∑ s, r.choose (s + 1) • Δ^s G 0`. The binomial is a multiple of `r`,
so of `(ω - 1) ^ (r - 1)`, except for `s = r - 1`, and `Δ^s G` has excess `D + s`.

## Main results

* `Canon.Perturbative.exists_units_natCast_eq_sub_one_pow`
* `Canon.Perturbative.exists_sum_bracketEval_eq_sub_one_pow_mul`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon.Perturbative

variable {r : ℕ} {ω : ℂˣ}

theorem isIntegral_bracketEval (hr : r ≠ 0) (hω : IsPrimitiveRoot (ω : ℂ) r) (f : ℤ[T;T⁻¹]) :
    IsIntegral ℤ (bracketEval ω f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | C_mul_T n a =>
    rw [map_mul, bracketEval_T, show bracketEval ω (C a) = (a : ℂ) by simp [bracketEval]]
    refine (isIntegral_algebraMap (x := a)).mul ?_
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]
      exact (hω.isIntegral (Nat.pos_of_ne_zero hr)).pow n
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact (hω.inv.isIntegral (Nat.pos_of_ne_zero hr)).pow n

/-- A prime `r` is `(ω - 1) ^ (r - 1)` times a unit among algebraic integers. -/
theorem exists_units_natCast_eq_sub_one_pow (hr : r.Prime) (hω : IsPrimitiveRoot (ω : ℂ) r) :
    ∃ u : (integralClosure ℤ ℂ)ˣ, (r : ℂ) = ((ω : ℂ) - 1) ^ (r - 1) *
        (u : integralClosure ℤ ℂ) := by
  set ζ : integralClosure ℤ ℂ := ⟨ω, hω.isIntegral hr.pos⟩ with hζdef
  have hζ : IsPrimitiveRoot ζ r :=
    IsPrimitiveRoot.of_map_of_injective (f := (integralClosure ℤ ℂ).val) hω Subtype.val_injective
  have hζ' : IsPrimitiveRoot ζ (r - 1 + 1) := by rwa [Nat.sub_add_cancel hr.one_le]
  have h : Associated ((ζ - 1) ^ (r - 1)) ((r : integralClosure ℤ ℂ)) := by
    rw [show (r : integralClosure ℤ ℂ) = ((r - 1 : ℕ) : integralClosure ℤ ℂ) + 1 by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hr.one_le],
      ← hζ'.prod_one_sub_pow_eq_order]
    conv_lhs => arg 2; rw [← card_range (r - 1)]
    rw [← prod_const]
    refine Associated.prod _ _ _ fun k hk => ?_
    have hk' : (k + 1).Coprime r := ((Nat.Prime.coprime_iff_not_dvd hr).2 fun h => by
      have := Nat.le_of_dvd k.succ_pos h
      have := mem_range.1 hk
      omega).symm
    exact (hζ.associated_sub_one_pow_sub_one_of_coprime hk').trans
      ⟨-1, by simp⟩
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by simpa [hζdef] using congrArg Subtype.val hu.symm⟩

/-- The binomial coefficients of one column below `n`. -/
theorem sum_range_choose_eq_choose_succ (n s : ℕ) :
    ∑ j ∈ range n, j.choose s = n.choose (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

/-- Newton's formula summed over the naturals below `n`. -/
theorem sum_range_eq_sum_choose_nsmul_fwdDiff {A : Type*} [AddCommGroup A] (g : ℕ → A) (n : ℕ) :
    ∑ j ∈ range n, g j = ∑ s ∈ range n, n.choose (s + 1) • (fwdDiff 1)^[s] g 0 := by
  simp only [← sum_range_choose_eq_choose_succ, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h := shift_eq_sum_fwdDiff_iter 1 g j 0
  rw [zero_add, smul_eq_mul, mul_one] at h
  rw [h]
  exact sum_subset (range_mono (Nat.succ_le_of_lt (mem_range.1 hj))) fun s _ hs => by
    rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hs), zero_smul]

/-- An iterated difference in the first variable adds its order to the excess. -/
theorem exists_hasExcess_fwdDiff_cons {m : ℕ} : ∀ (s : ℕ) {D : ℤ}
    {F : (Fin (m + 1) → ℤ) → PowerSeries ℚ} {G : (Fin (m + 1) → ℕ) → ℤ[T;T⁻¹]},
    HasExcess D F → (∀ n, F (fun i => (n i : ℤ)) = expSubst 1 (G n)) →
    ∃ F' : (Fin m → ℤ) → PowerSeries ℚ, HasExcess (D + s) F' ∧
      ∀ n, F' (fun i => (n i : ℤ)) =
        expSubst 1 ((fwdDiff 1)^[s] (fun j => G (Fin.cons j n)) 0)
  | 0, D, F, G, hF, hG => by
    refine ⟨fun n => F (Fin.cons 0 n), ?_, fun n => ?_⟩
    · simpa [Function.comp_def] using hF.comp (φ := fun n : Fin m → ℤ =>
          (Fin.cons 0 n : Fin (m + 1) → ℤ))
        (L := fun n : Fin m → ℤ => (Fin.cons 0 n : Fin (m + 1) → ℤ)) fun w s => by
          funext i; induction i using Fin.cases <;> simp
    · rw [Function.iterate_zero, id_eq, ← hG]
      refine congrArg F (funext fun i => ?_)
      induction i using Fin.cases <;> simp
  | s + 1, D, F, G, hF, hG => by
    obtain ⟨F', hF', hn⟩ := exists_hasExcess_fwdDiff_cons s
      (hF.sub_translate (Fin.cons 1 0))
      (G := fun n => G (n + Fin.cons 1 0) - G n) fun n => by
        rw [Pi.sub_apply, map_sub, ← hG, ← hG]
        congr 2
        funext i
        induction i using Fin.cases <;> simp
    refine ⟨F', by simpa [add_assoc, add_comm (1 : ℤ)] using hF', fun n => ?_⟩
    rw [hn, Function.iterate_succ_apply]
    refine congrArg (fun f => expSubst 1 ((fwdDiff 1)^[s] f 0)) (funext fun j => ?_)
    simp only [fwdDiff]
    congr 2
    funext i
    induction i using Fin.cases <;> simp

/-- The sum at `ω` over the tuples below `r` of Laurent polynomials that at `exp h` have excess
`D` is a multiple of `(ω - 1) ^ k` among algebraic integers, for `2 k ≤ m (r - 1) + D + 1`. -/
theorem exists_sum_bracketEval_eq_sub_one_pow_mul (hr : r.Prime)
    (hω : IsPrimitiveRoot (ω : ℂ) r) : ∀ {m : ℕ} {D : ℤ} {k : ℕ}
      {F : (Fin m → ℤ) → PowerSeries ℚ} {G : (Fin m → ℕ) → ℤ[T;T⁻¹]},
      HasExcess D F → (∀ n, F (fun i => (n i : ℤ)) = expSubst 1 (G n)) →
      2 * (k : ℤ) ≤ (m : ℤ) * ((r : ℤ) - 1) + D + 1 →
      ∃ w : ℂ, IsIntegral ℤ w ∧
        ∑ t ∈ Fintype.piFinset (fun _ : Fin m => range r), bracketEval ω (G t) =
          ((ω : ℂ) - 1) ^ k * w := by
  intro m
  induction m with
  | zero =>
    intro D k F G hF hG hk
    obtain ⟨v, hv⟩ := X_sub_one_pow_dvd_of_X_pow_dvd_expSubst one_ne_zero (k := k)
      (y := G 0) <| PowerSeries.X_pow_dvd_iff.2 fun j hj => by
        have h := hF j
        rw [Int.toNat_of_nonpos (by push_cast at hk; omega)] at h
        rw [← hG]
        simp only [DegreeLT] at h
        exact congrFun h _
    refine ⟨bracketEval ω v, isIntegral_bracketEval hr.ne_zero hω v, ?_⟩
    rw [Fintype.piFinset_of_isEmpty, Fintype.sum_unique,
      show ∀ t, G t = G 0 from fun t => congrArg G (Subsingleton.elim _ _), hv, map_mul, map_pow,
          map_sub, bracketEval_T, map_one, zpow_one]
  | succ m ih =>
    intro D k F G hF hG hk
    -- one variable after the other
    have hsplit : ∑ t ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range r), bracketEval ω (G t) =
        ∑ s ∈ range r, (r.choose (s + 1) : ℂ) *
          ∑ t ∈ Fintype.piFinset (fun _ : Fin m => range r),
            bracketEval ω ((fwdDiff 1)^[s] (fun j => G (Fin.cons j t)) 0) := by
      simp only [mul_sum, ← nsmul_eq_mul, ← map_nsmul]
      rw [sum_comm, ← map_sum (bracketEval ω)]
      simp only [← map_sum]
      refine congrArg _ ?_
      simp only [← sum_range_eq_sum_choose_nsmul_fwdDiff]
      rw [← sum_product' (f := fun t j => G (Fin.cons j t))]
      refine sum_bij' (fun t _ => (Fin.tail t, t 0)) (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Fintype.mem_piFinset, mem_range] at ht
        simp [ht, Fin.tail]
      · intro p hp
        simp only [mem_product, Fintype.mem_piFinset, mem_range] at hp
        simpa [Fintype.mem_piFinset, Fin.forall_fin_succ] using ⟨hp.2, hp.1⟩
      · intro t _
        simp
      · intro p _
        simp
      · intro t _
        simp
    suffices ∀ s ∈ range r, ∃ w : ℂ, IsIntegral ℤ w ∧ (r.choose (s + 1) : ℂ) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin m => range r),
          bracketEval ω ((fwdDiff 1)^[s] (fun j => G (Fin.cons j t)) 0) =
        ((ω : ℂ) - 1) ^ k * w by
      choose! w hw hsum using this
      refine ⟨∑ s ∈ range r, w s, IsIntegral.sum _ hw, ?_⟩
      rw [hsplit, mul_sum]
      exact sum_congr rfl hsum
    intro s hs
    obtain ⟨F', hF', hn⟩ := exists_hasExcess_fwdDiff_cons s hF hG
    push_cast at hk
    rcases eq_or_lt_of_le (show s + 1 ≤ r from mem_range.1 hs) with h | h
    · obtain ⟨w, hw, e⟩ := ih (k := k) hF' hn (by
        rw [show (s : ℤ) = (r : ℤ) - 1 by omega]; linarith)
      exact ⟨w, hw, by rw [h, Nat.choose_self, Nat.cast_one, one_mul, e]⟩
    obtain ⟨c, hc⟩ := hr.dvd_choose_self (Nat.succ_ne_zero s) h
    obtain ⟨u, hu⟩ := exists_units_natCast_eq_sub_one_pow hr hω
    rw [hc, Nat.cast_mul, hu]
    have hcu : IsIntegral ℤ (((u : integralClosure ℤ ℂ) : ℂ) * c) :=
      ((u : integralClosure ℤ ℂ).2).mul (isIntegral_algebraMap (x := (c : ℤ)))
    by_cases hkr : k ≤ r - 1
    · refine ⟨((ω : ℂ) - 1) ^ (r - 1 - k) * (((u : integralClosure ℤ ℂ) : ℂ) * c) * _,
        ((((hω.isIntegral hr.pos).sub isIntegral_one).pow _).mul hcu).mul
          (IsIntegral.sum (s := Fintype.piFinset fun _ : Fin m => range r) _ fun t _ =>
            isIntegral_bracketEval hr.ne_zero hω
              ((fwdDiff 1)^[s] (fun j => G (Fin.cons j t)) 0)), ?_⟩
      rw [← pow_mul_pow_sub _ hkr]
      ring
    obtain ⟨w, hw, e⟩ := ih (k := k - (r - 1)) hF' hn (by
      push_cast [le_of_not_ge hkr, hr.one_le]
      have : (0 : ℤ) ≤ (s : ℤ) := s.cast_nonneg
      have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr.one_le
      nlinarith)
    refine ⟨((u : integralClosure ℤ ℂ) : ℂ) * c * w, hcu.mul hw, ?_⟩
    rw [e, ← pow_mul_pow_sub _ (le_of_not_ge hkr)]
    ring

end Canon.Perturbative

end
