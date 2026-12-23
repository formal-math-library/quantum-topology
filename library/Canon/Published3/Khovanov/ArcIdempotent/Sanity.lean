/-
Tests for the idempotents of Khovanov's arc algebra.
-/
import Canon.Khovanov.ArcAlgebra.Algebra.Sanity
import Canon.Published3.Khovanov.ArcIdempotent

/-!
# Tests for the idempotents of the arc algebra

The elements `1_a` are orthogonal idempotents of degree zero with sum one.  Multiplication by `1_a`
from the left or from the right is the projection to the summands with `a` on that side.  The
idempotent `1_a` is not a sum of two others.
-/

namespace Published3

namespace ArcIdempotentSanity

open KhovanovArc
open ArcAlgebra.Sanity (coordinate)

variable {n : ℕ}

/-- A coordinate of a product with the basis vector `1_a` on the left. -/
theorem coordinate_idempotent_mul (a : Matching n) (x : ArcAlgebra n)
    (v : Generator (vertical n) (verticalState n)) :
    coordinate (arcIdempotent a * x) v = ∑ q, coordinate x q *
      leftCoeff (vertical n) (verticalState n) ⟨(a, a), fun _ => false⟩ q v := by
  refine (Fintype.sum_eq_single (⟨(a, a), fun _ => false⟩ : Generator _ _) fun p hp =>
    Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (mul_eq_zero_of_left
      (Pi.single_eq_of_ne hp _) _) _).trans (Finset.sum_congr rfl fun q _ => ?_)
  exact congrArg (· * _) ((congrArg (· * _) (Pi.single_eq_same _ _)).trans (one_mul _))

/-- A coordinate of a product with the basis vector `1_a` on the right. -/
theorem coordinate_mul_idempotent (a : Matching n) (x : ArcAlgebra n)
    (v : Generator (vertical n) (verticalState n)) :
    coordinate (x * arcIdempotent a) v = ∑ q, coordinate x q *
      leftCoeff (vertical n) (verticalState n) q ⟨(a, a), fun _ => false⟩ v := by
  refine Finset.sum_congr rfl fun q _ => (Fintype.sum_eq_single
    (⟨(a, a), fun _ => false⟩ : Generator _ _) fun p hp =>
      mul_eq_zero_of_left (mul_eq_zero_of_right _ (Pi.single_eq_of_ne hp _)) _).trans ?_
  exact congrArg (· * _) ((congrArg (_ * ·) (Pi.single_eq_same _ _)).trans (mul_one _))

/-- Property. The product `1_a x` is the part of `x` in the summands `F(W(a) b)`: it is `x` for `x`
in one of these summands and zero for `x` in a summand `F(W(c) b)` with `c ≠ a`. -/
theorem idempotent_mul (a : Matching n) (x : ArcAlgebra n)
    (v : Generator (vertical n) (verticalState n)) :
    coordinate (arcIdempotent a * x) v = if v.1.2 = a then coordinate x v else 0 := by
  refine (coordinate_idempotent_mul a x v).trans ((Fintype.sum_eq_single v fun q hq => ?_).trans ?_)
  · refine mul_eq_zero_of_right _ ?_
    by_cases h : q.1.2 = a
    · subst h
      exact (leftCoeff_unit _ _ q v).trans (if_neg hq)
    · exact leftCoeff_of_ne _ _ _ q v h
  · split_ifs with h
    · subst h
      exact (congrArg (_ * ·) ((leftCoeff_unit _ _ v v).trans (if_pos rfl))).trans (mul_one _)
    · exact mul_eq_zero_of_right _ (leftCoeff_of_ne _ _ _ v v h)

/-- Property. The product `x 1_a` is the part of `x` in the summands `F(W(b) a)`: it is `x` for `x`
in one of these summands and zero for `x` in a summand `F(W(b) c)` with `c ≠ a`. -/
theorem mul_idempotent (a : Matching n) (x : ArcAlgebra n)
    (v : Generator (vertical n) (verticalState n)) :
    coordinate (x * arcIdempotent a) v = if v.1.1 = a then coordinate x v else 0 := by
  refine (coordinate_mul_idempotent a x v).trans ((Fintype.sum_eq_single v fun q hq => ?_).trans ?_)
  · refine mul_eq_zero_of_right _ ?_
    by_cases h : q.1.1 = a
    · subst h
      exact (leftCoeff_vertical_unit q v).trans (if_neg hq)
    · exact leftCoeff_of_ne _ _ q _ v (Ne.symm h)
  · split_ifs with h
    · subst h
      exact (congrArg (_ * ·) ((leftCoeff_vertical_unit v v).trans (if_pos rfl))).trans (mul_one _)
    · exact mul_eq_zero_of_right _ (leftCoeff_of_ne _ _ v _ v (Ne.symm h))

/-- Property. The elements `1_a` are orthogonal idempotents. -/
theorem idempotent_mul_idempotent (a b : Matching n) :
    arcIdempotent a * arcIdempotent b = if a = b then arcIdempotent a else 0 := by
  refine funext fun v => (idempotent_mul a _ v).trans ?_
  by_cases hv : v = ⟨(b, b), fun _ => false⟩
  · subst hv
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_pos rfl]
      rfl
    · rw [if_neg h, if_neg fun e => h e.symm]
      rfl
  · have h0 : coordinate (arcIdempotent b) v = 0 := Pi.single_eq_of_ne hv _
    rw [h0, ite_self]
    split_ifs with h
    · subst h
      exact h0.symm
    · rfl

/-- The coordinates are additive. -/
def coordinateHom (v : Generator (vertical n) (verticalState n)) : ArcAlgebra n →+ ℤ where
  toFun x := coordinate x v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Property. The sum of the idempotents `1_a` is the unit. -/
theorem sum_idempotent (n : ℕ) : ∑ a : Matching n, arcIdempotent a = 1 := by
  rw [← mul_one (∑ a : Matching n, arcIdempotent a), Finset.sum_mul]
  refine funext fun v => (map_sum (coordinateHom v) _ _).trans ?_
  exact (Finset.sum_congr rfl fun a _ => idempotent_mul a 1 v).trans
    ((Finset.sum_ite_eq _ _ _).trans (if_pos (Finset.mem_univ _)))

/-- Property. The idempotent `1_a` has degree zero. -/
theorem idempotent_mem_grading (a : Matching n) : arcIdempotent a ∈ ArcAlgebra.grading n 0 := by
  intro v hv
  obtain rfl : v = ⟨(a, a), fun _ => false⟩ := by_contra fun h => hv (Pi.single_eq_of_ne h _)
  exact degree_eq_zero_of_unitVector_ne_zero
    ((if_pos ⟨rfl, fun _ => rfl⟩ : unitVector n _ = 1).trans_ne one_ne_zero)

/-- In the summand of a matching with itself the degree is twice the number of labels `X`. -/
theorem degree_corner (a : Matching n) (ℓ : Circle (vertical n) (verticalState n) a a → Bool) :
    Generator.degree (⟨(a, a), ℓ⟩ : Generator (vertical n) (verticalState n)) =
      ((2 * (Finset.univ.filter fun C => ℓ C = true).card : ℕ) : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun C => ℓ C = true
  have hc := card_circle_vertical_self a
  simp only [Generator.degree, Bool.not_eq_true, Finset.card_univ, hc] at h ⊢
  omega

/-- In the summand of a matching with itself only `1 ⊗ ⋯ ⊗ 1` has degree zero. -/
theorem eq_of_degree_eq_zero {a : Matching n} {v : Generator (vertical n) (verticalState n)}
    (hv : v.1 = (a, a)) (h : v.degree = 0) : v = ⟨(a, a), fun _ => false⟩ := by
  obtain ⟨p, ℓ⟩ := v
  obtain rfl : p = (a, a) := hv
  rw [degree_corner, Nat.cast_eq_zero, mul_eq_zero, or_iff_right two_ne_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h
  exact congrArg _ (funext fun C => by simpa using h (Finset.mem_univ C))

/-- If a coordinate of a product is not zero, two basis vectors of the factors have its degree as
the sum of their degrees. -/
theorem exists_of_coordinate_mul_ne_zero {x y : ArcAlgebra n}
    {v : Generator (vertical n) (verticalState n)} (h : coordinate (x * y) v ≠ 0) :
    ∃ p q, coordinate x p ≠ 0 ∧ coordinate y q ≠ 0 ∧ v.degree = p.degree + q.degree := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact ⟨p, q, left_ne_zero_of_mul (left_ne_zero_of_mul hq),
    right_ne_zero_of_mul (left_ne_zero_of_mul hq),
    degree_of_leftCoeff_ne_zero _ _ (right_ne_zero_of_mul hq)⟩

/-- An idempotent whose basis vectors all have positive degree is zero. -/
theorem eq_zero_of_degree_pos {e : ArcAlgebra n} (he : e * e = e)
    (h : ∀ v, coordinate e v ≠ 0 → 0 < v.degree) : e = 0 := by
  have key : ∀ k : ℕ, ∀ v, coordinate e v ≠ 0 → (k : ℤ) ≤ v.degree := fun k => by
    induction k with
    | zero => exact fun v hv => (h v hv).le
    | succ k ih =>
      intro v hv
      rw [← he] at hv
      obtain ⟨p, q, hp, hq, hd⟩ := exists_of_coordinate_mul_ne_zero hv
      have := ih p hp
      have := h q hq
      push_cast
      omega
  refine funext fun v => by_contra fun hv => ?_
  have h1 := key (2 * n + 1) v hv
  have h2 := (ArcAlgebra.Sanity.degree_range v).2
  push_cast at h1
  omega

/-- Property. The idempotent `1_a` is primitive: the ring `F(W(a) a){n}` has no idempotents but zero
and `1_a`. -/
theorem idempotent_primitive (a : Matching n) {e : ArcAlgebra n} (he : e * e = e)
    (hl : arcIdempotent a * e = e) (hr : e * arcIdempotent a = e) :
    e = 0 ∨ e = arcIdempotent a := by
  have hs : ∀ {x : ArcAlgebra n}, arcIdempotent a * x = x → x * arcIdempotent a = x →
      ∀ v, coordinate x v ≠ 0 → v.1 = (a, a) := fun {x} h h' v hv => by
    refine Prod.ext (by_contra fun e => hv ?_) (by_contra fun e => hv ?_)
    · rw [← h', mul_idempotent, if_neg e]
    · rw [← h, idempotent_mul, if_neg e]
  have h0 : ∀ {x : ArcAlgebra n}, x * x = x → arcIdempotent a * x = x → x * arcIdempotent a = x →
      coordinate x ⟨(a, a), fun _ => false⟩ = 0 → x = 0 := fun {x} hx h h' hz =>
    eq_zero_of_degree_pos hx fun v hv => lt_of_le_of_ne (ArcAlgebra.Sanity.degree_range v).1
      fun hd => hv (eq_of_degree_eq_zero (hs h h' v hv) hd.symm ▸ hz)
  let z : Generator (vertical n) (verticalState n) := ⟨(a, a), fun _ => false⟩
  have hz : coordinate (arcIdempotent a) z = 1 := Pi.single_eq_same _ _
  have hc : coordinate e z * coordinate e z = coordinate e z := by
    have h1 : coordinate (arcIdempotent a) z * coordinate e z = coordinate e z := by
      rw [hz, one_mul]
    have key : ∀ p q, p ≠ z ∨ q ≠ z → coordinate e p * coordinate e q *
        leftCoeff (vertical n) (verticalState n) p q z = 0 := fun p q hpq => by
      by_contra h
      have hp := left_ne_zero_of_mul (left_ne_zero_of_mul h)
      have hq := right_ne_zero_of_mul (left_ne_zero_of_mul h)
      have hd := degree_of_leftCoeff_ne_zero _ _ (right_ne_zero_of_mul h)
      have hd' : z.degree = 0 := (degree_corner a _).trans (by simp)
      have hp' := (ArcAlgebra.Sanity.degree_range p).1
      have hq' := (ArcAlgebra.Sanity.degree_range q).1
      rcases hpq with hpq | hpq
      · exact hpq (eq_of_degree_eq_zero (hs hl hr p hp) (by omega))
      · exact hpq (eq_of_degree_eq_zero (hs hl hr q hq) (by omega))
    have hm : coordinate (e * e) z = coordinate e z * coordinate e z *
        leftCoeff (vertical n) (verticalState n) z z z :=
      (Fintype.sum_eq_single z fun p hp => Finset.sum_eq_zero fun q _ => key p q (Or.inl hp)).trans
        (Fintype.sum_eq_single z fun q hq => key z q (Or.inr hq))
    rw [he, leftCoeff_unit _ _ z z, if_pos rfl, mul_one] at hm
    exact hm.symm
  rcases (IsIdempotentElem.iff_eq_zero_or_one (p := coordinate e z)).1 hc with h | h
  · exact Or.inl (h0 he hl hr h)
  · have ha := (idempotent_mul_idempotent a a).trans (if_pos rfl)
    refine Or.inr (sub_eq_zero.1 (h0 (x := arcIdempotent a - e) ?_ ?_ ?_ ?_)).symm
    · rw [sub_mul, mul_sub, mul_sub, ha, hl, hr, he, sub_self, sub_zero]
    · rw [mul_sub, ha, hl]
    · rw [sub_mul, ha, hr]
    · exact (map_sub (coordinateHom z) _ _).trans (sub_eq_zero.2 (hz.trans h.symm))

/-- Value. In `H¹` there is one matching, and its idempotent is the unit. -/
theorem idempotent_eq_one (a : Matching 1) : arcIdempotent a = 1 := by
  have : Subsingleton (Matching 1) := ⟨by decide⟩
  rw [← sum_idempotent, Fintype.sum_subsingleton _ a]

/-- Value. In `H²` no idempotent `1_a` is the unit. -/
theorem idempotent_ne_one (a : Matching 2) : arcIdempotent a ≠ 1 := fun h => by
  obtain ⟨b, hb⟩ := (show ∀ a : Matching 2, ∃ b, a ≠ b by decide) a
  have h1 := idempotent_mul_idempotent a b
  rw [h, one_mul, if_neg hb] at h1
  exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans
    (congrArg (coordinate · ⟨(b, b), fun _ => false⟩) h1))

end ArcIdempotentSanity

end Published3
