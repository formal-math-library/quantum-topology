/-
Tests for sign assignments on the empty rectangles of a toroidal grid.
-/
import Canon.Topology.Knot.Grid.SignAssignment
import Canon.Lemmas.Grid.LegacyDecidable
import Canon.Lemmas.Grid.LegacySign
import Mathlib.Tactic

/-!
# Tests for sign assignments

The tests are in four groups: the two-chain of a composite of two empty rectangles and the
composites that are annuli; the grids of grid number at most `2`, where the sign assignments are
listed; the grid of grid number `3`, the first on which the rule (Sq) says something; and all
grids, with the existence of sign assignments, their uniqueness up to gauge and the agreement
with `Grid.SignAssignment`.
-/

namespace Grid

namespace IsSignAssignmentSanity

open Legacy

variable {n : ℕ}

/-- The empty rectangles from `x` to `y`, enumerated among the rectangles of the grid: the
instance used when a test is decided by enumeration. -/
local instance (priority := high) instFintypeEmptyRect (x y : Equiv.Perm (Fin n)) :
    Fintype (EmptyRect x y) :=
  Subtype.fintype _

/-! ### The two-chain of a composite -/

/-- A square has multiplicity `0` in a composite exactly when it lies in neither of the two
rectangles. -/
theorem compositeChain_eq_zero_iff {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y z) (q : Fin n × Fin n) :
    compositeChain r₁ r₂ q = 0 ↔ q ∉ r₁.1.squares ∧ q ∉ r₂.1.squares := by
  unfold compositeChain
  by_cases h₁ : q ∈ r₁.1.squares <;> by_cases h₂ : q ∈ r₂.1.squares <;> simp [h₁, h₂]

/-- A square has multiplicity `2` in a composite exactly when it lies in both rectangles:
multiplicities are added, not merged. -/
theorem compositeChain_eq_two_iff {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y z) (q : Fin n × Fin n) :
    compositeChain r₁ r₂ q = 2 ↔ q ∈ r₁.1.squares ∧ q ∈ r₂.1.squares := by
  unfold compositeChain
  by_cases h₁ : q ∈ r₁.1.squares <;> by_cases h₂ : q ∈ r₂.1.squares <;> simp [h₁, h₂]

/-- The number of squares of a composite, counted with multiplicity, is the sum of the numbers of
squares of its two rectangles. -/
theorem sum_compositeChain {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y z) :
    ∑ q : Fin n × Fin n, compositeChain r₁ r₂ q = r₁.1.squares.card + r₂.1.squares.card := by
  unfold compositeChain
  rw [Finset.sum_add_distrib]
  simp

/-- A composite in which a square has multiplicity `2`, on the grid of grid number `4`. From the
generator with points `(0, 1)`, `(1, 0)`, `(2, 3)`, `(3, 2)`, the rectangle with squares
`(0, 1)`, `(1, 1)`, `(2, 1)` is followed by the rectangle with squares `(1, 0)`, `(1, 1)`,
`(1, 2)`. The composite is a cross with `6` squares counted with multiplicity, and its middle
square `(1, 1)` has multiplicity `2`. -/
theorem compositeChain_cross
    (r₁ : EmptyRect (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3))
    (r₂ : EmptyRect (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3)
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3 * Equiv.swap 1 2))
    (h₁ : r₁.1.left = 0 ∧ r₁.1.right = 3) (h₂ : r₂.1.left = 1 ∧ r₂.1.right = 2) :
    compositeChain r₁ r₂ (1, 1) = 2 ∧ ∑ q : Fin 4 × Fin 4, compositeChain r₁ r₂ q = 6 := by
  revert r₁ r₂
  decide +kernel

/-- The two rectangles of `compositeChain_cross` exist. -/
theorem exists_cross :
    ∃ (r₁ : EmptyRect (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3))
      (r₂ : EmptyRect (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3)
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 0 3 * Equiv.swap 1 2)),
      (r₁.1.left = 0 ∧ r₁.1.right = 3) ∧ (r₂.1.left = 1 ∧ r₂.1.right = 2) := by
  decide +kernel

/-- The two-chain of a composite is the 2-chain `Grid.juxt` of the juxtaposition of the
corresponding empty rectangles of `Grid.EmptyRectB`. -/
theorem natCast_compositeChain {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y z) (q : Fin n × Fin n) :
    (compositeChain r₁ r₂ q : ℤ) = juxt (toEmptyRectB r₁) (toEmptyRectB r₂) q :=
  (juxt_toEmptyRectB r₁ r₂ q).symm

/-! ### Annuli -/

/-- Every composite that leads from a generator back to itself is a vertical annulus or a
horizontal annulus: its two-chain is one column or one row of the torus with multiplicity one.
So the rules (V) and (H) together govern all such composites. -/
theorem column_or_row_of_loop {x y : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y x) :
    (∃ c : Fin n, ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.1 = c then 1 else 0) ∨
      ∃ c : Fin n, ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.2 = c then 1 else 0 := by
  rcases compositeChain_of_loop r₁ r₂ with ⟨-, hc⟩ | ⟨-, hc⟩
  · exact Or.inl ⟨_, hc⟩
  · exact Or.inr ⟨_, hc⟩

/-- A composite is not a vertical and a horizontal annulus at the same time. -/
theorem not_column_and_row {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y z) (c d : Fin n)
    (hc : ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.1 = c then 1 else 0)
    (hd : ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.2 = d then 1 else 0) : False := by
  have hn := two_le_of_emptyRect r₁
  obtain ⟨e, he⟩ : ∃ e : Fin n, e ≠ d := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = d
    · exact ⟨⟨1, by omega⟩, fun h1 => by
        have := congrArg Fin.val (h1.trans h0.symm)
        simp at this⟩
    · exact ⟨_, h0⟩
  have h1 := hc (c, e)
  have h2 := hd (c, e)
  rw [if_pos rfl] at h1
  rw [if_neg he] at h2
  omega

/-- On a grid of grid number at least `2`, every column is a vertical annulus from every
generator. -/
theorem exists_vertical_annulus (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    ∃ (y : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x),
      ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.1 = c then 1 else 0 :=
  exists_compositeChain_eq_column hn x c

/-- On a grid of grid number at least `2`, every row is a horizontal annulus from every
generator. -/
theorem exists_horizontal_annulus (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    ∃ (y : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x),
      ∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.2 = c then 1 else 0 :=
  exists_compositeChain_eq_row hn x c

/-! ### Grid numbers `0` and `1` -/

/-- On a grid of grid number at most `1` there is no rectangle, and every function is a sign
assignment. -/
theorem isSignAssignment_of_le_one (hn : n ≤ 1)
    (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ) : IsSignAssignment S := by
  have hE : ∀ (x y : Equiv.Perm (Fin n)), EmptyRect x y → False := fun x y r => by
    have := two_le_of_emptyRect r
    omega
  exact ⟨fun x y y' z r₁ => (hE x y r₁).elim, fun x y r₁ => (hE x y r₁).elim,
    fun x y r₁ => (hE x y r₁).elim⟩

/-! ### Grid number `2` -/

set_option synthInstance.maxSize 4000 in
/-- A sign assignment on the grid of grid number `2`, whose four empty rectangles are its four
squares: the two squares of the lower row have sign `1`, the two squares of the upper row have
sign `-1`. -/
theorem isSignAssignment_two :
    IsSignAssignment (fun r : Σ x y : Equiv.Perm (Fin 2), EmptyRect x y =>
      if r.2.2.1.bottom = 0 then (1 : ℤˣ) else -1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- For every sign assignment on the grid of grid number `2`, two rectangles with the same left
side, the second leading back to the generator at which the first starts, have product of signs
`-1`: they fill a column. -/
theorem mul_eq_neg_one_of_left_eq_two (S : (Σ x y : Equiv.Perm (Fin 2), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (x y : Equiv.Perm (Fin 2)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x)
    (h : r₁.1.left = r₂.1.left) : S ⟨x, y, r₁⟩ * S ⟨y, x, r₂⟩ = -1 := by
  have key : ∀ (x y : Equiv.Perm (Fin 2)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x),
      r₁.1.left = r₂.1.left →
      ∀ q : Fin 2 × Fin 2, compositeChain r₁ r₂ q = if q.1 = r₁.1.left then 1 else 0 := by
    decide +kernel
  exact hS.vertical x y r₁ r₂ r₁.1.left (key x y r₁ r₂ h)

/-- For every sign assignment on the grid of grid number `2`, two rectangles with different left
sides, the second leading back to the generator at which the first starts, have product of signs
`1`: they fill a row. -/
theorem mul_eq_one_of_left_ne_two (S : (Σ x y : Equiv.Perm (Fin 2), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (x y : Equiv.Perm (Fin 2)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x)
    (h : r₁.1.left ≠ r₂.1.left) : S ⟨x, y, r₁⟩ * S ⟨y, x, r₂⟩ = 1 := by
  have key : ∀ (x y : Equiv.Perm (Fin 2)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x),
      r₁.1.left ≠ r₂.1.left →
      ∀ q : Fin 2 × Fin 2, compositeChain r₁ r₂ q = if q.2 = r₁.1.bottom then 1 else 0 := by
    decide +kernel
  exact hS.horizontal x y r₁ r₂ r₁.1.bottom (key x y r₁ r₂ h)

/-- The grid of grid number `2` has exactly two sign assignments: any two of them are equal or
opposite. -/
theorem eq_or_eq_neg_two (S S' : (Σ x y : Equiv.Perm (Fin 2), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (hS' : IsSignAssignment S') :
    (∀ r, S r = S' r) ∨ (∀ r, S r = -S' r) := by
  obtain ⟨f, hf⟩ := IsSignAssignment.exists_gauge hS hS'
  have key : ∀ x y : Equiv.Perm (Fin 2), EmptyRect x y →
      (x = 1 ∧ y = Equiv.swap 0 1) ∨ (x = Equiv.swap 0 1 ∧ y = 1) := by
    decide +kernel
  have hc : ∀ r : Σ x y : Equiv.Perm (Fin 2), EmptyRect x y,
      S r = f 1 * f (Equiv.swap 0 1) * S' r := by
    rintro ⟨x, y, r⟩
    rw [hf x y r]
    rcases key x y r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [mul_comm (f (Equiv.swap 0 1))]
  rcases Int.units_eq_one_or (f 1 * f (Equiv.swap 0 1)) with h | h
  · exact Or.inl fun r => by rw [hc r, h, one_mul]
  · exact Or.inr fun r => by rw [hc r, h, neg_one_mul]

set_option synthInstance.maxSize 4000 in
/-- The rules (Sq) and (V) do not imply the rule (H). On the grid of grid number `2`, the function
that is `1` on the rectangles starting at the identity and `-1` on the others obeys (Sq) and (V):
the two rectangles of an annulus start at different generators. It is not a sign assignment. -/
theorem not_isSignAssignment_of_horizontal_fails :
    ¬ IsSignAssignment (fun r : Σ x y : Equiv.Perm (Fin 2), EmptyRect x y =>
      if r.1 = 1 then (1 : ℤˣ) else -1) := by
  intro h
  have key : ∃ (x y : Equiv.Perm (Fin 2)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x),
      r₁.1.left ≠ r₂.1.left ∧
        (if x = 1 then (1 : ℤˣ) else -1) * (if y = 1 then (1 : ℤˣ) else -1) ≠ 1 := by
    decide +kernel
  obtain ⟨x, y, r₁, r₂, hne, hp⟩ := key
  exact hp (mul_eq_one_of_left_ne_two _ h x y r₁ r₂ hne)

/-! ### Grid number `3` -/

set_option synthInstance.maxSize 4000 in
/-- A sign assignment on the grid of grid number `3`: the sign of an empty rectangle is `-1` when
its width is `1` and its height is `2`, and `1` otherwise. -/
theorem isSignAssignment_three :
    IsSignAssignment (fun r : Σ x y : Equiv.Perm (Fin 3), EmptyRect x y =>
      if r.2.2.1.right = r.2.2.1.left + 1 ∧ r.2.2.1.top = r.2.2.1.bottom + 2
        then (-1 : ℤˣ) else 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option synthInstance.maxSize 4000 in
/-- The rule (Sq) on the grid of grid number `3`. The L-shaped domain from the identity made of
the squares `(0, 0)`, `(0, 1)` and `(1, 1)` is cut in two ways: into the square `(0, 0)` followed
by the two squares `(0, 1)`, `(1, 1)` of the row `1`, or into the square `(1, 1)` followed by the
two squares `(0, 0)`, `(0, 1)` of the column `0`. For every sign assignment the two products of
signs are opposite. -/
theorem mul_eq_neg_mul_of_L_shape (S : (Σ x y : Equiv.Perm (Fin 3), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (y y' z : Equiv.Perm (Fin 3)) (r₁ : EmptyRect 1 y)
    (r₂ : EmptyRect y z) (r₁' : EmptyRect 1 y') (r₂' : EmptyRect y' z)
    (h₁ : r₁.1.left = 0 ∧ r₁.1.right = 1) (h₂ : r₂.1.left = 0 ∧ r₂.1.right = 2)
    (h₁' : r₁'.1.left = 1 ∧ r₁'.1.right = 2) (h₂' : r₂'.1.left = 0 ∧ r₂'.1.right = 1) :
    S ⟨1, y, r₁⟩ * S ⟨y, z, r₂⟩ = -(S ⟨1, y', r₁'⟩ * S ⟨y', z, r₂'⟩) := by
  have key : ∀ (y y' z : Equiv.Perm (Fin 3)) (r₁ : EmptyRect 1 y) (r₂ : EmptyRect y z)
      (r₁' : EmptyRect 1 y') (r₂' : EmptyRect y' z),
      r₁.1.left = 0 ∧ r₁.1.right = 1 → r₂.1.left = 0 ∧ r₂.1.right = 2 →
      r₁'.1.left = 1 ∧ r₁'.1.right = 2 → r₂'.1.left = 0 ∧ r₂'.1.right = 1 →
      [(⟨1, y, r₁⟩ : Σ x y : Equiv.Perm (Fin 3), EmptyRect x y), ⟨y, z, r₂⟩, ⟨1, y', r₁'⟩,
        ⟨y', z, r₂'⟩].Nodup ∧
        ∀ q : Fin 3 × Fin 3, compositeChain r₁ r₂ q = compositeChain r₁' r₂' q := by
    decide +kernel
  obtain ⟨hd, hq⟩ := key y y' z r₁ r₂ r₁' r₂' h₁ h₂ h₁' h₂'
  exact hS.sq 1 y y' z r₁ r₂ r₁' r₂' hd hq

set_option synthInstance.maxSize 4000 in
/-- The four rectangles of `mul_eq_neg_mul_of_L_shape` exist. -/
theorem exists_L_shape :
    ∃ (y y' z : Equiv.Perm (Fin 3)) (r₁ : EmptyRect 1 y) (r₂ : EmptyRect y z)
      (r₁' : EmptyRect 1 y') (r₂' : EmptyRect y' z),
      (r₁.1.left = 0 ∧ r₁.1.right = 1) ∧ (r₂.1.left = 0 ∧ r₂.1.right = 2) ∧
        (r₁'.1.left = 1 ∧ r₁'.1.right = 2) ∧ (r₂'.1.left = 0 ∧ r₂'.1.right = 1) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The rules (V) and (H) do not imply the rule (Sq). On the grid of grid number `3`, change the
sign assignment of `isSignAssignment_three` on the rectangles that join the identity and the
transposition of `0` and `1`, in both directions. The two rectangles of an annulus join the same
two generators, so (V) and (H) still hold; but exactly one of the four rectangles cutting the
L-shaped domain of `mul_eq_neg_mul_of_L_shape` has changed sign, and the function is not a sign
assignment. -/
theorem not_isSignAssignment_of_sq_fails :
    ¬ IsSignAssignment (fun r : Σ x y : Equiv.Perm (Fin 3), EmptyRect x y =>
      (if r.2.2.1.right = r.2.2.1.left + 1 ∧ r.2.2.1.top = r.2.2.1.bottom + 2
        then (-1 : ℤˣ) else 1) *
      if (r.1 = 1 ∧ r.2.1 = Equiv.swap 0 1) ∨ (r.1 = Equiv.swap 0 1 ∧ r.2.1 = 1)
        then (-1 : ℤˣ) else 1) := by
  intro h
  have key : ∃ (y y' z : Equiv.Perm (Fin 3)) (r₁ : EmptyRect 1 y) (r₂ : EmptyRect y z)
      (r₁' : EmptyRect 1 y') (r₂' : EmptyRect y' z),
      (r₁.1.left = 0 ∧ r₁.1.right = 1) ∧ (r₂.1.left = 0 ∧ r₂.1.right = 2) ∧
        (r₁'.1.left = 1 ∧ r₁'.1.right = 2) ∧ (r₂'.1.left = 0 ∧ r₂'.1.right = 1) ∧
        ((if r₁.1.right = r₁.1.left + 1 ∧ r₁.1.top = r₁.1.bottom + 2 then (-1 : ℤˣ) else 1) *
            (if ((1 : Equiv.Perm (Fin 3)) = 1 ∧ y = Equiv.swap 0 1) ∨
              ((1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 ∧ y = 1) then (-1 : ℤˣ) else 1)) *
          ((if r₂.1.right = r₂.1.left + 1 ∧ r₂.1.top = r₂.1.bottom + 2 then (-1 : ℤˣ) else 1) *
            (if (y = 1 ∧ z = Equiv.swap 0 1) ∨ (y = Equiv.swap 0 1 ∧ z = 1)
              then (-1 : ℤˣ) else 1)) ≠
        -(((if r₁'.1.right = r₁'.1.left + 1 ∧ r₁'.1.top = r₁'.1.bottom + 2
              then (-1 : ℤˣ) else 1) *
            (if ((1 : Equiv.Perm (Fin 3)) = 1 ∧ y' = Equiv.swap 0 1) ∨
              ((1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 ∧ y' = 1) then (-1 : ℤˣ) else 1)) *
          ((if r₂'.1.right = r₂'.1.left + 1 ∧ r₂'.1.top = r₂'.1.bottom + 2
              then (-1 : ℤˣ) else 1) *
            (if (y' = 1 ∧ z = Equiv.swap 0 1) ∨ (y' = Equiv.swap 0 1 ∧ z = 1)
              then (-1 : ℤˣ) else 1))) := by
    decide +kernel
  obtain ⟨y, y', z, r₁, r₂, r₁', r₂', h₁, h₂, h₁', h₂', hne⟩ := key
  exact hne (mul_eq_neg_mul_of_L_shape _ h y y' z r₁ r₂ r₁' r₂' h₁ h₂ h₁' h₂')

/-! ### All grids -/

/-- Sign assignments exist on the grid of every grid number. -/
theorem exists_isSignAssignment (n : ℕ) :
    ∃ S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ, IsSignAssignment S :=
  Legacy.exists_isSignAssignment n

/-- On a grid of grid number at least `2`, a constant function is not a sign assignment: the
product of its values on the two rectangles of a vertical annulus is `1`. -/
theorem not_isSignAssignment_const (hn : 2 ≤ n) (ε : ℤˣ) :
    ¬ IsSignAssignment (fun _ : Σ x y : Equiv.Perm (Fin n), EmptyRect x y => ε) := by
  intro h
  obtain ⟨y, r₁, r₂, hq⟩ := exists_compositeChain_eq_column hn 1 ⟨0, by omega⟩
  have h1 := h.vertical 1 y r₁ r₂ ⟨0, by omega⟩ hq
  rw [Int.units_mul_self] at h1
  exact absurd h1 (by decide)

/-- The opposite of a sign assignment is a sign assignment. -/
theorem isSignAssignment_neg (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) : IsSignAssignment (fun r => -S r) := by
  refine ⟨fun x y y' z r₁ r₂ r₁' r₂' hd hq => ?_, fun x y r₁ r₂ c hq => ?_,
    fun x y r₁ r₂ c hq => ?_⟩
  · rw [neg_mul_neg, neg_mul_neg]
    exact hS.sq x y y' z r₁ r₂ r₁' r₂' hd hq
  · rw [neg_mul_neg]
    exact hS.vertical x y r₁ r₂ c hq
  · rw [neg_mul_neg]
    exact hS.horizontal x y r₁ r₂ c hq

/-- A gauge transformation of a sign assignment is a sign assignment: for every function `f`
from the generators to the signs, the function `r ↦ f x * f y * S r` on the empty rectangles
`r` from `x` to `y` is again a sign assignment. -/
theorem isSignAssignment_gauge (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (f : Equiv.Perm (Fin n) → ℤˣ) :
    IsSignAssignment (fun r => f r.1 * f r.2.1 * S r) := by
  have aux₁ : ∀ a b c d s t s' t' : ℤˣ, s * t = -(s' * t') →
      a * b * s * (b * c * t) = -(a * d * s' * (d * c * t')) := by decide
  have aux₂ : ∀ a b s t e : ℤˣ, s * t = e → a * b * s * (b * a * t) = e := by decide
  exact ⟨fun x y y' z r₁ r₂ r₁' r₂' hd hq => aux₁ _ _ _ _ _ _ _ _ (hS.sq x y y' z r₁ r₂ r₁' r₂' hd hq),
    fun x y r₁ r₂ c hq => aux₂ _ _ _ _ _ (hS.vertical x y r₁ r₂ c hq),
    fun x y r₁ r₂ c hq => aux₂ _ _ _ _ _ (hS.horizontal x y r₁ r₂ c hq)⟩

/-- Uniqueness up to gauge: two sign assignments `S₁`, `S₂` differ by a function `f` from the
generators to the signs, in the sense that `S₁ r = f x * f y * S₂ r` for every empty rectangle
`r` from `x` to `y`. -/
theorem exists_gauge (S₁ S₂ : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ)
    (h₁ : IsSignAssignment S₁) (h₂ : IsSignAssignment S₂) :
    ∃ f : Equiv.Perm (Fin n) → ℤˣ, ∀ (x y : Equiv.Perm (Fin n)) (r : EmptyRect x y),
      S₁ ⟨x, y, r⟩ = f x * f y * S₂ ⟨x, y, r⟩ :=
  IsSignAssignment.exists_gauge h₁ h₂

/-- The rules (V) and (H) without two-chains: for a sign assignment, if the empty rectangle `r₂`
leads back from the final generator of the empty rectangle `r₁` to its initial generator, the
product of the two signs is `-1` when the two rectangles have the same left side, and `1`
otherwise. -/
theorem mul_of_loop (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ)
    (hS : IsSignAssignment S) (x y : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y)
    (r₂ : EmptyRect y x) :
    S ⟨x, y, r₁⟩ * S ⟨y, x, r₂⟩ = if r₂.1.left = r₁.1.left then -1 else 1 :=
  Legacy.IsSignAssignment.mul_of_loop hS r₁ r₂

/-- A quantity that does not depend on the sign assignment: if two empty rectangles lead from
the generator `x` to the generator `y`, the product of their signs is the same for all sign
assignments. -/
theorem mul_eq_mul_of_same_generators (S₁ S₂ : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ)
    (h₁ : IsSignAssignment S₁) (h₂ : IsSignAssignment S₂) (x y : Equiv.Perm (Fin n))
    (r r' : EmptyRect x y) :
    S₁ ⟨x, y, r⟩ * S₁ ⟨x, y, r'⟩ = S₂ ⟨x, y, r⟩ * S₂ ⟨x, y, r'⟩ := by
  obtain ⟨f, hf⟩ := IsSignAssignment.exists_gauge h₁ h₂
  have aux : ∀ a b s t : ℤˣ, a * b * s * (a * b * t) = s * t := by decide
  rw [hf x y r, hf x y r', aux]

/-- The sign assignments are the sign functions of the structures `Grid.SignAssignment`, read
through the correspondence `Grid.Legacy.toEmptyRectB` between the empty rectangles from `x` to
`y` and the empty rectangles of `Grid.EmptyRectB` with source `x` and target `y`. In
`Grid.SignAssignment` the rules (V) and (H) are asked for the annuli between any two different
circles. -/
theorem isSignAssignment_iff_exists_signAssignment
    (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ) :
    IsSignAssignment S ↔ ∃ T : SignAssignment n,
      ∀ (x y : Equiv.Perm (Fin n)) (r : EmptyRect x y), S ⟨x, y, r⟩ = T.sign (toEmptyRectB r) :=
  isSignAssignment_iff S

end IsSignAssignmentSanity

end Grid
