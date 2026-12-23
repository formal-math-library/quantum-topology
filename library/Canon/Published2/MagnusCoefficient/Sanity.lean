import Canon.Published2.MagnusCoefficient
import Canon.Knot.MilnorMu
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Tests for the coefficients of the Magnus expansion

The coefficients of generators, of their inverses, of products and of a commutator are computed. For
a product of generators the coefficient of a monomial is the number of times that it occurs as a
subword, and for a reduced word the coefficient of the monomial of its letters is the product of the
exponents. Milnor's numbers are coefficients of the words of the longitudes.
-/

namespace Published2.MagnusCoefficientSanity

section

variable (R : Type*) [CommRing R] {X : Type*}

/-- The coefficients of a product: the monomial is cut in two in all possible ways. -/
theorem mul (w w' : FreeGroup X) (v : List X) :
    magnusCoefficient R (w * w') v = ∑ i ∈ Finset.range (v.length + 1),
      magnusCoefficient R w (v.take i) * magnusCoefficient R w' (v.drop i) := by
  have h := FreeAlgebra.wordCoeffL_mul (R := R) (FreeMonoid.ofList v)
    (FreeGroup.magnus R X w) (FreeGroup.magnus R X w')
  rw [← Units.val_mul, ← map_mul] at h
  exact h

/-- The Magnus expansion of the unit element is `1`. -/
theorem one [DecidableEq X] (v : List X) :
    magnusCoefficient R (1 : FreeGroup X) v = if v = [] then 1 else 0 := by
  let _ : Decidable (FreeMonoid.ofList v = 1) := inferInstanceAs (Decidable (v = []))
  have h := FreeAlgebra.wordCoeffL_one R (FreeMonoid.ofList v)
  rw [← Units.val_one, ← map_one (FreeGroup.magnus R X)] at h
  exact h

/-- Multiplying by a generator `x` adds the coefficient of `v` to that of `X_x v`. -/
theorem of_mul_cons (x : X) (w : FreeGroup X) (v : List X) :
    magnusCoefficient R (FreeGroup.of x * w) (x :: v) =
      magnusCoefficient R w (x :: v) + magnusCoefficient R w v := by
  have h := FreeGroup.wordCoeff_magnus_of_mul_cons (R := R) x v (FreeGroup.magnus R X w)
  rw [← Units.val_mul, ← map_mul] at h
  exact h

/-- Multiplying by a generator `x` changes only the coefficients of monomials that begin with
`X_x`. -/
theorem of_mul_of_ne (x : X) (w : FreeGroup X) (v : List X) (hv : ∀ u, v ≠ x :: u) :
    magnusCoefficient R (FreeGroup.of x * w) v = magnusCoefficient R w v := by
  have h := FreeGroup.wordCoeff_magnus_of_mul_of_ne (R := R) x v hv (FreeGroup.magnus R X w)
  rw [← Units.val_mul, ← map_mul] at h
  exact h

/-- The Magnus expansion of the generator `x` is `1 + X_x`. -/
theorem of [DecidableEq X] (x : X) (v : List X) :
    magnusCoefficient R (FreeGroup.of x) v = if v = [] ∨ v = [x] then 1 else 0 := by
  rw [← mul_one (FreeGroup.of x)]
  by_cases hv : ∃ u, v = x :: u
  · obtain ⟨u, rfl⟩ := hv
    rw [of_mul_cons, one, one]
    simp
  · push Not at hv
    rw [of_mul_of_ne R x _ v hv, one]
    simp [hv []]

/-- The Magnus expansion of the inverse of the generator `x` is `1 - X_x + X_x ^ 2 - ⋯`. -/
theorem inv [DecidableEq X] (x : X) (v : List X) :
    magnusCoefficient R (FreeGroup.of x)⁻¹ v =
      if v = List.replicate v.length x then (-1) ^ v.length else 0 := by
  induction v with
  | nil =>
    have h := mul R (FreeGroup.of x) (FreeGroup.of x)⁻¹ []
    simpa [one, of] using h.symm
  | cons y v ih =>
    by_cases hy : y = x
    · subst hy
      have h := of_mul_cons R y (FreeGroup.of y)⁻¹ v
      rw [mul_inv_cancel, one, if_neg (List.cons_ne_nil _ _), ih] at h
      rw [eq_neg_of_add_eq_zero_left h.symm]
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      split_ifs <;> simp [pow_succ]
    · have h := of_mul_of_ne R x (FreeGroup.of x)⁻¹ (y :: v) (by simp [hy])
      rw [mul_inv_cancel, one, if_neg (List.cons_ne_nil _ _)] at h
      rw [← h, if_neg (by simp [List.replicate_succ, hy])]

/-- For a product of generators, the coefficient of a monomial is the number of times that it
occurs as a subword. -/
theorem positive [DecidableEq X] (l v : List X) :
    magnusCoefficient R (l.map FreeGroup.of).prod v = l.sublists'.count v := by
  induction l generalizing v with
  | nil => cases v <;> simp [one]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.sublists'_cons, List.count_append]
    by_cases hv : ∃ u, v = x :: u
    · obtain ⟨u, rfl⟩ := hv
      rw [of_mul_cons, ih, ih, List.count_map_of_injective _ _ (List.cons_injective)]
      simp
    · push Not at hv
      rw [of_mul_of_ne R x _ v hv, ih, List.count_eq_zero_of_not_mem (l := l.sublists'.map _)]
      · simp
      · simpa using fun u _ => (hv u).symm

/-- Multiplying by a power of a generator `x` changes only the coefficients of monomials that begin
with `X_x`. -/
theorem zpow_mul_of_ne (x : X) (k : ℤ) (w : FreeGroup X) (v : List X) (hv : ∀ u, v ≠ x :: u) :
    magnusCoefficient R (FreeGroup.of x ^ k * w) v = magnusCoefficient R w v := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_one_add, mul_assoc, of_mul_of_ne R x _ v hv, ih]
  | pred k ih =>
    rw [← ih, ← of_mul_of_ne R x (FreeGroup.of x ^ (-(k : ℤ) - 1) * w) v hv, ← mul_assoc,
      ← zpow_one_add, add_sub_cancel]

/-- Multiplying by `x ^ k` adds `k` times the coefficient of `v` to that of `X_x v`, if `v` does not
begin with `X_x`. -/
theorem zpow_mul_cons (x : X) (k : ℤ) (w : FreeGroup X) (v : List X) (hv : ∀ u, v ≠ x :: u) :
    magnusCoefficient R (FreeGroup.of x ^ k * w) (x :: v) =
      magnusCoefficient R w (x :: v) + k * magnusCoefficient R w v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ), zpow_one_add, mul_assoc, of_mul_cons, ih, zpow_mul_of_ne R x _ w v hv]
    push_cast
    ring
  | pred k ih =>
    have h := of_mul_cons R x (FreeGroup.of x ^ (-(k : ℤ) - 1) * w) v
    rw [← mul_assoc, ← zpow_one_add, add_sub_cancel, ih, zpow_mul_of_ne R x _ w v hv] at h
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]
    push_cast
    ring

/-- A product of `n` powers of generators has no monomial with more than `n` letters of which
neighbours are different. -/
theorem reduced_of_lt (l : List (X × ℤ)) (v : List X) (hv : v.IsChain (· ≠ ·))
    (h : l.length < v.length) :
    magnusCoefficient R (l.map fun p => FreeGroup.of p.1 ^ p.2).prod v = 0 := by
  classical
  induction l generalizing v with
  | nil => simp [one, List.length_pos_iff.1 h]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hp : ∃ u, v = p.1 :: u
    · obtain ⟨u, rfl⟩ := hp
      have hu : ∀ t, u ≠ p.1 :: t := by
        rintro t rfl
        simp at hv
      rw [zpow_mul_cons R _ _ _ _ hu, ih _ hv (by simp at h ⊢; omega),
        ih u hv.tail (by simpa using h), mul_zero, add_zero]
    · push Not at hp
      rw [zpow_mul_of_ne R _ _ _ _ hp, ih v hv (by simp at h; omega)]

/-- In a reduced word `x₁ ^ k₁ ⋯ xₙ ^ kₙ`, whose neighbouring generators are different, the monomial
`X₁ ⋯ Xₙ` has the coefficient `k₁ ⋯ kₙ`. -/
theorem reduced (l : List (X × ℤ)) (hl : (l.map Prod.fst).IsChain (· ≠ ·)) :
    magnusCoefficient R (l.map fun p => FreeGroup.of p.1 ^ p.2).prod (l.map Prod.fst) =
      (l.map fun p => (p.2 : R)).prod := by
  classical
  induction l with
  | nil => simp [one]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons]
    have hu : ∀ t, l.map Prod.fst ≠ p.1 :: t := by
      intro t ht
      rw [List.map_cons, ht] at hl
      simp at hl
    rw [zpow_mul_cons R _ _ _ _ hu, reduced_of_lt R l (p.1 :: l.map Prod.fst) hl (by simp),
      ih hl.tail, zero_add]

end

/-- The Magnus expansion of `x y` contains the monomial `X Y` and not the monomial `Y X`. -/
theorem product :
    magnusCoefficient ℤ (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) [0, 1] = 1 ∧
    magnusCoefficient ℤ (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) [1, 0] = 0 := by
  simp [mul, of, Finset.sum_range_succ]

open scoped commutatorElement in
/-- The coefficients of a commutator distinguish the two orders of the generators. -/
theorem commutator :
    magnusCoefficient ℤ ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ [0, 1] = 1 ∧
    magnusCoefficient ℤ ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ [1, 0] = -1 ∧
    magnusCoefficient ℤ ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ [0] = 0 := by
  simp [commutatorElement_def, mul, of, inv, Finset.sum_range_succ]

/-- Milnor's number of a sequence of indices is a coefficient of the word of the longitude whose
index is the last one. -/
theorem milnorMu {X : Type*} (w : X → FreeGroup X) (v : List X) (hv : v ≠ []) (j : X) :
    Knot.milnorMu w (v ++ [j]) = magnusCoefficient ℤ (w j) v := by
  have : 1 ≤ v.length := List.length_pos_iff.2 hv
  simp [Knot.milnorMu, magnusCoefficient, this]

end Published2.MagnusCoefficientSanity
