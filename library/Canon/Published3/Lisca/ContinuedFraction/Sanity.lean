/-
Tests for continued fractions with minus signs.
-/
import Canon.Lemmas.Greene.ContinuedFraction
import Canon.Published3.Lisca.ContinuedFraction

/-!
# Tests for continued fractions with minus signs

The entries are integers that are at least two.  Every rational number above one is the continued
fraction of exactly one list of such entries.  Read backwards the list gives the same numerator and
the inverse of the denominator.
-/

namespace Published3

namespace Lisca

namespace ContinuedFractionSanity

/-- Value. `[5, 2]⁻ = 5 - 1/2 = 9/2`, while `[2, 5]⁻ = 2 - 1/5 = 9/5`. -/
theorem negContFrac_five_two : negContFrac [5, 2] = 9 / 2 ∧ negContFrac [2, 5] = 9 / 5 := by
  norm_num [negContFrac, Plumbing.chainFraction, Plumbing.chainPair]

/-- Value. A list with one entry `a` gives `a`. -/
theorem negContFrac_singleton (a : ℤ) : negContFrac [a] = a := by
  simp [negContFrac, Plumbing.chainFraction, Plumbing.chainPair]

/-- The fraction, by the product of the matrices with the rows `(aᵢ, -1)` and `(1, 0)`. -/
theorem negContFrac_eq (l : List ℤ) : negContFrac l = Greene.num l / Greene.den l := by
  suffices h : Plumbing.chainPair l = (Greene.num l, Greene.den l) by
    rw [negContFrac, Plumbing.chainFraction, h]
  induction l with
  | nil => simp [Plumbing.chainPair]
  | cons a l ih => rw [Greene.num_cons, Greene.den_cons, Plumbing.chainPair, ih]

/-- Value. `n` entries `2` give `(n + 1) / n`. -/
theorem negContFrac_replicate (n : ℕ) : negContFrac (List.replicate n 2) = (n + 1) / n := by
  rw [negContFrac_eq, Greene.num_replicate_two, Greene.den_replicate_two]
  push_cast
  rfl

/-- Property. For entries that are at least `2` the value is the nested fraction:
`[a₁, …, aₙ]⁻ = a₁ - 1/[a₂, …, aₙ]⁻`. -/
theorem negContFrac_cons {a b : ℤ} {l : List ℤ} (h : ∀ x ∈ b :: l, 2 ≤ x) :
    negContFrac (a :: b :: l) = a - 1 / negContFrac (b :: l) := by
  have h3 : (Greene.num (b :: l) : ℚ) ≠ 0 := by exact_mod_cast (Greene.num_pos _ h).ne'
  simp only [negContFrac_eq, Greene.num_cons a, Greene.den_cons a]
  push_cast
  field_simp

/-- For entries that are at least `2` the products of matrices give the value in lowest terms. -/
theorem num_den_negContFrac {l : List ℤ} (hl : l ≠ []) (h : ∀ a ∈ l, 2 ≤ a) :
    (negContFrac l).num = Greene.num l ∧ ((negContFrac l).den : ℤ) = Greene.den l := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have h0 : 0 < Greene.den (a :: l) := by
    rw [Greene.den_cons]
    exact Greene.num_pos l fun x hx => h x (List.mem_cons_of_mem a hx)
  have hc := Int.isCoprime_iff_gcd_eq_one.1 (Greene.isCoprime_num_den (a :: l))
  rw [negContFrac_eq]
  exact ⟨Rat.num_div_eq_of_coprime h0 hc, Rat.den_div_eq_of_coprime h0 hc⟩

/-- Property. Every rational number above `1` is the continued fraction of exactly one list of
entries that are at least `2`. -/
theorem existsUnique_negContFrac {r : ℚ} (hr : 1 < r) :
    ∃! l : List ℤ, l ≠ [] ∧ (∀ a ∈ l, 2 ≤ a) ∧ negContFrac l = r := by
  have h1 : (r.den : ℤ) < r.num := by
    rw [← Rat.num_div_den r, one_lt_div (by exact_mod_cast r.den_pos)] at hr
    exact_mod_cast hr
  have h0 : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨l, hl, hn, hd⟩ := Greene.exists_string r.num r.den h0.le h1
    (Int.isCoprime_iff_gcd_eq_one.2 r.reduced)
  have hne : l ≠ [] := by
    rintro rfl
    rw [Greene.den_nil] at hd
    omega
  refine ⟨l, ⟨hne, hl, by rw [negContFrac_eq, hn, hd]; exact Rat.num_div_den r⟩, ?_⟩
  rintro m ⟨hm0, hm, rfl⟩
  obtain ⟨e1, e2⟩ := num_den_negContFrac hm0 hm
  exact Greene.eq_of_num_eq_of_den_eq m l hm hl (e1.symm.trans hn.symm) (e2.symm.trans hd.symm)

/-- Property. For entries that are at least `2` the list read backwards gives a fraction with the
same numerator `p`, and the product of the two denominators is `1` modulo `p`. -/
theorem negContFrac_reverse {l : List ℤ} (hl : l ≠ []) (h : ∀ a ∈ l, 2 ≤ a) :
    (negContFrac l.reverse).num = (negContFrac l).num ∧
      (negContFrac l).num ∣ (negContFrac l).den * (negContFrac l.reverse).den - 1 := by
  obtain ⟨e1, e2⟩ := num_den_negContFrac hl h
  obtain ⟨e3, e4⟩ := num_den_negContFrac (l := l.reverse) (by simpa using hl) (by simpa using h)
  rw [e1, e2, e3, e4]
  exact ⟨Greene.num_reverse l, Greene.num_dvd_den_mul_den_reverse l⟩

end ContinuedFractionSanity

end Lisca

end Published3
