/-
Rational arithmetic behind the certificate of a core estimate.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.GaussianMoments
import Mathlib.Analysis.Complex.Norm

/-!
# Rational enclosures for the core of an effective saddle estimate

Complex numbers near pairs of rational numbers, the second moment of two symmetric cubic forms
in closed form, and a quadratic form bounded by its entries.
These are the operations by which a certificate of a core estimate is decided.

## Main definitions

* `VolumeConjecture.ModularityAux.RatPair.Near`: a complex number near a pair of rationals.

## Main results

* `VolumeConjecture.ModularityAux.sum_gaussianWeight_six`: the moment of two cubic forms.
* `VolumeConjecture.ModularityAux.abs_quadForm_le`: a quadratic form by its rows and columns.
-/

noncomputable section

open Finset
open scoped Real

namespace VolumeConjecture.ModularityAux

namespace RatPair

/-- The complex number of a pair. -/
def value (x : ℚ × ℚ) : ℂ := ⟨x.1, x.2⟩

/-- The product of two pairs as complex numbers. -/
def mul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- A bound of the modulus of a pair. -/
def absBound (x : ℚ × ℚ) : ℚ := |x.1| + |x.2|

/-- The number `z` is within `r` of the pair `c`. -/
def Near (z : ℂ) (c : ℚ × ℚ) (r : ℚ) : Prop := ‖z - value c‖ ≤ (r : ℝ)

theorem value_eq (x : ℚ × ℚ) : value x = (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [value]

@[simp]
theorem value_mul (x y : ℚ × ℚ) : value (mul x y) = value x * value y := by
  apply Complex.ext <;> simp [value, mul]

@[simp]
theorem value_add (x y : ℚ × ℚ) : value (x + y) = value x + value y := by
  apply Complex.ext <;> simp [value]

@[simp]
theorem value_ofRat (q : ℚ) : value (q, 0) = (q : ℂ) := by
  apply Complex.ext <;> simp [value]

theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [value_eq]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, value_add, ih]

theorem norm_value_le (x : ℚ × ℚ) : ‖value x‖ ≤ (absBound x : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [value, absBound]

variable {z : ℂ} {c : ℚ × ℚ} {r : ℚ}

theorem Near.mul_left (h : Near z c r) (q : ℚ × ℚ) :
    Near (value q * z) (mul q c) (absBound q * r) := by
  rw [Near, value_mul, ← mul_sub, norm_mul]
  push_cast
  exact mul_le_mul (norm_value_le q) h (norm_nonneg _) (le_trans (norm_nonneg _) (norm_value_le q))

theorem Near.add_left (h : Near z c r) (q : ℚ × ℚ) : Near (value q + z) (q + c) r := by
  rw [Near, value_add, add_sub_add_left_eq_sub]
  exact h

theorem near_sum {ι : Type*} (s : Finset ι) {z : ι → ℂ} {c : ι → ℚ × ℚ} {r : ι → ℚ}
    (h : ∀ i ∈ s, Near (z i) (c i) (r i)) :
    Near (∑ i ∈ s, z i) (∑ i ∈ s, c i) (∑ i ∈ s, r i) := by
  rw [Near, value_sum, ← sum_sub_distrib]
  push_cast
  exact norm_sum_le_of_le s h

theorem Near.abs_re_sub_le (h : Near z c r) : |z.re - c.1| ≤ r :=
  le_trans (le_of_eq_of_le (by simp [value]) (Complex.abs_re_le_norm (z - value c))) h

theorem Near.abs_im_sub_le (h : Near z c r) : |z.im - c.2| ≤ r :=
  le_trans (le_of_eq_of_le (by simp [value]) (Complex.abs_im_le_norm (z - value c))) h

/-- The product of a number with its successor. -/
theorem Near.mul_one_add (h : Near z c r) :
    Near (z * (1 + z)) (mul c (c + (1, 0))) (r * (1 + 2 * absBound c + r)) := by
  have e : z * (1 + z) - value (mul c (c + (1, 0))) =
      (z - value c) * (1 + 2 * value c + (z - value c)) := by
    simp
    ring
  rw [Near, e, norm_mul]
  push_cast
  refine mul_le_mul h ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h))
    (norm_nonneg _) (le_trans (norm_nonneg _) h)
  rw [norm_one, norm_mul, Complex.norm_two]
  linarith [norm_value_le c]

/-- The product of two numbers near pairs. -/
theorem Near.mul {z' : ℂ} {c' : ℚ × ℚ} {r' : ℚ} (h : Near z c r) (h' : Near z' c' r') :
    Near (z * z') (RatPair.mul c c') (r * (absBound c' + r') + absBound c * r') := by
  have e : z * z' - value (RatPair.mul c c') =
      (z - value c) * (value c' + (z' - value c')) + value c * (z' - value c') := by
    simp
    ring
  rw [Near, e]
  push_cast
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul h ((norm_add_le _ _).trans (add_le_add (norm_value_le c') h')) (norm_nonneg _)
      (le_trans (norm_nonneg _) h)
  · exact mul_le_mul (norm_value_le c) h' (norm_nonneg _)
      (le_trans (norm_nonneg _) (norm_value_le c))

end RatPair

variable {n : ℕ}

theorem sum_ite_getElem_eq_count (a : Fin n) :
    ∀ l : List (Fin n), ∑ i : Fin l.length, (if a = l[(i : ℕ)] then 1 else 0) = l.count a
  | [] => by simp
  | b :: l => by
    have ih := sum_ite_getElem_eq_count a l
    simp only [List.length_cons, Fin.sum_univ_succ, List.count_cons]
    rcases eq_or_ne a b with h | h
    · subst h; simp at ih ⊢; omega
    · simp [h, Ne.symm h] at ih ⊢; omega

theorem gaussianWeight_cons (a : Fin n) (l : List (Fin n)) :
    gaussianWeight (a :: l) =
      ∑ i : Fin l.length, if a = l[(i : ℕ)] then gaussianWeight (l.eraseIdx i) else 0 := by
  have h : ∀ i : Fin l.length, (if a = l[(i : ℕ)] then gaussianWeight (l.eraseIdx i) else 0) =
      (if a = l[(i : ℕ)] then 1 else 0) * gaussianWeight (l.erase a) := fun i => by
    split_ifs with hi
    · rw [one_mul]
      refine prod_congr rfl fun x _ => congrArg gaussianMoment ?_
      refine List.Perm.count_eq ?_ x
      have h1 := List.getElem_cons_eraseIdx_perm i.2
      rw [← hi] at h1
      exact (h1.trans (List.perm_cons_erase (hi ▸ List.getElem_mem i.2))).cons_inv
    · simp
  rw [sum_congr rfl fun i _ => h i, ← sum_mul, sum_ite_getElem_eq_count]
  rcases Nat.eq_zero_or_pos (l.count a) with hc | hc
  · rw [hc, zero_mul, gaussianWeight]
    refine prod_eq_zero (mem_univ a) ?_
    simp [hc, gaussianMoment]
  · obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le hc
    simp only [gaussianWeight]
    rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ (mem_univ a), ← mul_assoc]
    congr 1
    · simp [List.count_cons_self, List.count_erase_self, hc']
      rw [show 1 + c + 1 = c + 2 by ring, gaussianMoment]
      ring
    · refine prod_congr rfl fun x hx => ?_
      simp [List.count_erase_of_ne (ne_of_mem_erase hx), Ne.symm (ne_of_mem_erase hx)]

theorem gaussianWeight_six (x y z a b c : Fin n) :
    gaussianWeight [x, y, z, a, b, c] =
      (if x = y then 1 else 0) * (((if z = a then 1 else 0) * if b = c then 1 else 0) +
          ((if z = b then 1 else 0) * if a = c then 1 else 0) +
          ((if z = c then 1 else 0) * if a = b then 1 else 0)) +
      (if x = z then 1 else 0) * (((if y = a then 1 else 0) * if b = c then 1 else 0) +
          ((if y = b then 1 else 0) * if a = c then 1 else 0) +
          ((if y = c then 1 else 0) * if a = b then 1 else 0)) +
      (if x = a then 1 else 0) * (((if y = z then 1 else 0) * if b = c then 1 else 0) +
          ((if y = b then 1 else 0) * if z = c then 1 else 0) +
          ((if y = c then 1 else 0) * if z = b then 1 else 0)) +
      (if x = b then 1 else 0) * (((if y = z then 1 else 0) * if a = c then 1 else 0) +
          ((if y = a then 1 else 0) * if z = c then 1 else 0) +
          ((if y = c then 1 else 0) * if z = a then 1 else 0)) +
      (if x = c then 1 else 0) * (((if y = z then 1 else 0) * if a = b then 1 else 0) +
          ((if y = a then 1 else 0) * if z = b then 1 else 0) +
          ((if y = b then 1 else 0) * if z = a then 1 else 0)) := by
  have h0 : gaussianWeight ([] : List (Fin n)) = 1 := by simp [gaussianWeight, gaussianMoment]
  have h2 : ∀ p q : Fin n, gaussianWeight [p, q] = if p = q then 1 else 0 := fun p q => by
    simp [gaussianWeight_cons, h0]
  have h4 : ∀ p q r s : Fin n, gaussianWeight [p, q, r, s] =
      (if p = q then 1 else 0) * (if r = s then 1 else 0) +
      ((if p = r then 1 else 0) * (if q = s then 1 else 0) +
      (if p = s then 1 else 0) * (if q = r then 1 else 0)) := fun p q r s => by
    rw [gaussianWeight_cons]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.length_cons, List.length_nil]
    simp [h2]
    split_ifs <;> rfl
  rw [gaussianWeight_cons]
  simp [Fin.sum_univ_succ, h4, ite_mul, add_assoc]

/-- The second moment of the forms of two symmetric tensors. -/
theorem sum_gaussianWeight_six {R : Type*} [CommRing R] (f g : Fin n → Fin n → Fin n → R)
    (hf : ∀ a b c, f a b c = f b a c ∧ f a b c = f a c b)
    (hg : ∀ a b c, g a b c = g b a c ∧ g a b c = g a c b) :
    ∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c, f x y z * g a b c * (gaussianWeight [x, y, z, a, b, c] : R) =
      6 * (∑ x, ∑ y, ∑ z, f x y z * g x y z) +
        9 * ∑ a, (∑ b, f a b b) * ∑ b, g a b b := by
  simp only [gaussianWeight_six, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    sum_ite_irrel, sum_const_zero, mem_univ, if_true]
  have f1 : ∀ a b, f a a b = f b a a := fun a b => by rw [(hf a a b).2, (hf a b a).1]
  have f2 : ∀ a b, f a b a = f b a a := fun a b => (hf a b a).1
  have g1 : ∀ a b, g a a b = g b a a := fun a b => by rw [(hg a a b).2, (hg a b a).1]
  have g2 : ∀ a b, g a b a = g b a a := fun a b => (hg a b a).1
  have p1 : ∀ a b c, g b a c = g a b c := fun a b c => (hg a b c).1.symm
  have p2 : ∀ a b c, g a c b = g a b c := fun a b c => (hg a b c).2.symm
  have p3 : ∀ a b c, g c b a = g a b c := fun a b c => by rw [p1 b c a, p2 b a c, p1 a b c]
  have p4 : ∀ a b c, g b c a = g a b c := fun a b c => by rw [p2 b a c, p1 a b c]
  have p5 : ∀ a b c, g c a b = g a b c := fun a b c => by rw [p1 a c b, p2 a b c]
  have t' : ∑ x, ∑ y, ∑ z, f x y y * g x z z = ∑ a, (∑ b, f a b b) * ∑ b, g a b b :=
    sum_congr rfl fun a _ => (sum_mul_sum _ _ _ _).symm
  have t1 : ∑ x, ∑ y, ∑ z, f x x y * g y z z = ∑ a, (∑ b, f a b b) * ∑ b, g a b b := by
    rw [← t', sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      rw [f1 y x]
  have t2 : ∑ x, ∑ y, ∑ z, f x y x * g y z z = ∑ a, (∑ b, f a b b) * ∑ b, g a b b := by
    rw [← t', sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      rw [f2 y x]
  have q : ∀ F : Fin n → Fin n → Fin n → R, (∀ a b c, F a b c = g a b c) →
      ∑ x, ∑ y, ∑ z, f x y z * F x y z = ∑ x, ∑ y, ∑ z, f x y z * g x y z := fun F hF => by
    simp only [hF]
  simp only [g1, g2, t', t1, t2]
  rw [q (fun a b c => g a c b) fun a b c => p2 a b c,
    q (fun a b c => g b a c) fun a b c => p1 a b c,
    q (fun a b c => g c a b) fun a b c => p5 a b c,
    q (fun a b c => g b c a) fun a b c => p4 a b c,
    q (fun a b c => g c b a) fun a b c => p3 a b c]
  ring

/-- A property invariant under the two transpositions that holds for sorted triples holds for
all. -/
theorem forall_of_sorted {P : Fin n → Fin n → Fin n → Prop}
    (h₁ : ∀ a b c, P a b c → P b a c) (h₂ : ∀ a b c, P a b c → P a c b)
    (h : ∀ a b c, a ≤ b → b ≤ c → P a b c) (a b c : Fin n) : P a b c := by
  rcases le_total a b with ab | ab <;> rcases le_total b c with bc | bc <;>
    rcases le_total a c with ac | ac
  all_goals first
    | exact h _ _ _ ab bc
    | exact h₂ _ _ _ (h _ _ _ ac bc)
    | exact h₁ _ _ _ (h _ _ _ ab ac)
    | exact h₁ _ _ _ (h₂ _ _ _ (h _ _ _ bc ac))
    | exact h₂ _ _ _ (h₁ _ _ _ (h _ _ _ ac ab))
    | exact h₁ _ _ _ (h₂ _ _ _ (h₁ _ _ _ (h _ _ _ bc ab)))


/-- A quadratic form is bounded by the sums over its rows and columns. -/
theorem abs_quadForm_le {n : ℕ} (G : Fin n → Fin n → ℝ) {h : ℝ}
    (hG : ∀ a, ∑ b, (|G a b| + |G b a|) ≤ 2 * h) (w : Fin n → ℝ) :
    |∑ a, ∑ b, G a b * (w a * w b)| ≤ h * sqSum w := by
  have key : ∑ a, ∑ b, |G a b| * (w a ^ 2 + w b ^ 2) ≤ 2 * h * sqSum w := by
    have e : ∑ a, ∑ b, |G a b| * (w a ^ 2 + w b ^ 2) =
        ∑ a, (∑ b, (|G a b| + |G b a|)) * w a ^ 2 := by
      simp only [mul_add, add_mul, sum_mul, sum_add_distrib]
      rw [sum_comm (f := fun a b => |G a b| * w b ^ 2)]
    rw [e, sqSum, mul_sum]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hG a) (sq_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (b := |w a * w b|)
      (c := (w a ^ 2 + w b ^ 2) / 2) ?_ (abs_nonneg _)))).trans ?_
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg (w a + w b)], by nlinarith [sq_nonneg (w a - w b)]⟩
  · simp only [← mul_div_assoc, ← sum_div]
    linarith

end VolumeConjecture.ModularityAux

end
