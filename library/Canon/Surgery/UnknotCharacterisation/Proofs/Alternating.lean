/-
The Walker number of a Laurent polynomial with alternating coefficients.
-/
import Canon.Casson.Walker
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Laurent polynomials of alternating signs

A symmetric Laurent polynomial with value one at `1`, whose coefficients are `0` or `±1`,
alternate in sign and begin with `+1`, has positive second moment unless it is constant.  So the
Walker number `Γ` of the Alexander polynomial separates the unknot's polynomial from those of
the other knots with an L-space surgery.

## Main results

* `LaurentPolynomial.eq_one_of_alternating_of_gamma_eq_zero`
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {c : ℤ → ℤ}

/-- Partial second moments of an alternating sequence of signs: either all terms so far vanish,
or the moment has the sign of the last non-zero term `c a` and absolute value at most `a ^ 2`. -/
theorem exists_last_of_alternating (hc : ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → c a ≠ 0 → c b ≠ 0 →
      (∀ x : ℤ, a < x → x < b → c x = 0) → c a * c b < 0) (n : ℕ) :
    (∀ x : ℤ, 0 < x → x ≤ n → c x = 0) ∧ ∑ k ∈ Finset.range n, c (k + 1) * ((k : ℤ) + 1) ^ 2 = 0 ∨
      ∃ a : ℤ, 0 < a ∧ a ≤ n ∧ c a ≠ 0 ∧ (∀ x : ℤ, a < x → x ≤ n → c x = 0) ∧
        0 < c a * ∑ k ∈ Finset.range n, c (k + 1) * ((k : ℤ) + 1) ^ 2 ∧
        c a * ∑ k ∈ Finset.range n, c (k + 1) * ((k : ℤ) + 1) ^ 2 ≤ a ^ 2 := by
  induction n with
  | zero => exact Or.inl ⟨fun x h0 h1 => by simp at h1; omega, by simp⟩
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ k ∈ Finset.range n, c (k + 1) * ((k : ℤ) + 1) ^ 2
    set b : ℤ := (n : ℤ) + 1 with hb
    have hn : ((n + 1 : ℕ) : ℤ) = b := by simp [hb]
    simp only [hn]
    have hb0 : 0 < b := by omega
    by_cases hcb : c b = 0
    · rw [hcb, zero_mul, add_zero]
      rcases ih with ⟨hz, hS⟩ | ⟨a, ha, han, hca, hz, hpos, hle⟩
      · refine Or.inl ⟨fun x h0 h1 => ?_, hS⟩
        rcases h1.lt_or_eq with h1 | rfl
        exacts [hz x h0 (by omega), hcb]
      · refine Or.inr ⟨a, ha, by omega, hca, fun x h0 h1 => ?_, hpos, hle⟩
        rcases h1.lt_or_eq with h1 | rfl
        exacts [hz x h0 (by omega), hcb]
    · have hsq : c b * c b = 1 := by
        rcases hc b with h | h | h <;> simp_all
      refine Or.inr ⟨b, hb0, le_rfl, hcb, fun x h0 h1 => absurd h1 h0.not_ge, ?_⟩
      rw [mul_add, ← mul_assoc, hsq, one_mul]
      rcases ih with ⟨-, hS⟩ | ⟨a, ha, han, hca, hz, hpos, hle⟩
      · rw [hS, mul_zero, zero_add]
        exact ⟨by positivity, le_rfl⟩
      · have hneg : c b = -c a := by
          have h := halt a b (by omega) hca hcb fun x h0 h1 => hz x h0 (by omega)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
          rcases hc a with h1 | h1 | h1 <;> rcases hc b with h2 | h2 | h2 <;>
            first | omega | (rw [h1, h2] at h; norm_num at h)
        have hlt : a ^ 2 < b ^ 2 := by nlinarith
        rw [hneg, neg_mul]
        constructor <;> linarith

/-- The second moment over the interval from `-n` to `n` of a symmetric sequence is twice its
moment over the positive integers up to `n`. -/
theorem sum_Icc_neg_self (hc : ∀ i, c (-i) = c i) (n : ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) n, c x * x ^ 2 =
      2 * ∑ k ∈ Finset.range n, c (k + 1) * ((k : ℤ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp [Finset.mem_Icc]), ih, Finset.sum_range_succ, hc]
    ring

open Casson.IsWalkerInvariant in
/-- A symmetric Laurent polynomial with value one at `1`, coefficients `0` or `±1` of alternating
sign and top coefficient `1` is `1` when its Walker number `Γ` vanishes. -/
theorem eq_one_of_alternating_of_gamma_eq_zero {Δ : ℤ[T;T⁻¹]} (hsymm : invert Δ = Δ)
    (hone : eval₂ (RingHom.id ℤ) 1 Δ = 1) (hmem : ∀ i, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
      (∀ x : ℤ, a < x → x < b → Δ.coeff x = 0) → Δ.coeff a * Δ.coeff b < 0)
    (htop : ∃ d : ℤ, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} d ∧ Δ.coeff d = 1)
    (hgamma : gamma Δ = 0) : Δ = 1 := by
  have hc : ∀ i, Δ.coeff (-i) = Δ.coeff i := fun i => by
    rw [← invert_apply Δ i, hsymm]
  obtain ⟨d, ⟨hd, hmax⟩, hd1⟩ := htop
  have hd0 : 0 ≤ d := by
    have h := hmax (show -d ∈ {i : ℤ | Δ.coeff i ≠ 0} by simpa [hc] using hd)
    omega
  lift d to ℕ using hd0
  have hsupp : Δ.coeff.support ⊆ Finset.Icc (-(d : ℤ)) d := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx
    have h1 := hmax hx
    have h2 := hmax (show -x ∈ {i : ℤ | Δ.coeff i ≠ 0} by simpa [hc] using hx)
    simp only [Finset.mem_Icc]
    omega
  have hsum : ∀ g : ℤ → ℚ, (Δ.coeff.sum fun a v => (v : ℚ) * g a) =
      ∑ x ∈ Finset.Icc (-(d : ℤ)) d, (Δ.coeff x : ℚ) * g x := fun g =>
    Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => by simp)
  have h0 : ∑ x ∈ Finset.Icc (-(d : ℤ)) d, Δ.coeff x = 1 := by
    rw [← hone, ← Finsupp.sum_of_support_subset _ hsupp (fun _ v => v) (fun _ _ => rfl)]
    exact (eval₂_one_eq_sum Δ).symm
  have h1 : ∑ x ∈ Finset.Icc (-(d : ℤ)) d, Δ.coeff x * x = 0 := by
    have h : ∑ x ∈ Finset.Icc (-(d : ℤ)) d, Δ.coeff x * x =
        -∑ x ∈ Finset.Icc (-(d : ℤ)) d, Δ.coeff x * x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_ <;>
        intro x hx <;> simp_all [Finset.mem_Icc] <;> omega
    omega
  have h2 : ∑ x ∈ Finset.Icc (-(d : ℤ)) d, Δ.coeff x * x ^ 2 = 0 := by
    have e0 : (Δ.coeff.sum fun _ v => (v : ℚ)) = 1 := by
      have h := hsum fun _ => 1
      simp only [mul_one] at h
      rw [h]
      exact_mod_cast h0
    have e1 : (Δ.coeff.sum fun a v => (v : ℚ) * (a : ℚ)) = 0 := by
      rw [hsum fun a => (a : ℚ)]
      exact_mod_cast h1
    rw [gamma, e0, e1, hsum fun a => (a : ℚ) ^ 2] at hgamma
    simp only [div_one] at hgamma
    norm_num at hgamma
    exact_mod_cast hgamma
  rw [sum_Icc_neg_self hc] at h2
  rcases exists_last_of_alternating (c := fun i => Δ.coeff i) hmem halt d with
    ⟨hz, -⟩ | ⟨a, ha, han, hca, -, hpos, -⟩
  · obtain rfl : d = 0 := by
      by_contra hne
      exact hd (hz d (by omega) le_rfl)
    ext x
    by_cases hx : x = 0
    · subst hx
      simpa using hd1
    · have : Δ.coeff x = 0 := by
        by_contra h
        have := hsupp (Finsupp.mem_support_iff.2 h)
        simp at this
        omega
      rw [this, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hx]
  · have : ∑ k ∈ Finset.range d, Δ.coeff (k + 1) * ((k : ℤ) + 1) ^ 2 = 0 := by omega
    simp [this] at hpos

end LaurentPolynomial
