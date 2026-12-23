/-
Tests for the points of a grid state and for the rectangles connecting two grid states.
-/
import Canon.Topology.Knot.Grid.Grading
import Canon.Grid.Grading
import Canon.Grid.State
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.LegacyRect
import Canon.Lemmas.Grid.LegacyGrading
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Support

namespace Grid

namespace GradingSanity

variable {n : ℕ}

/-! ### The points of a grid state -/

/-- The points of the grid state `x` are the lattice points `(i, x i)`, one for each vertical
circle `i`. -/
theorem mem_statePoints_iff (x : Equiv.Perm (Fin n)) (p : ℚ × ℚ) :
    p ∈ statePoints x ↔ ∃ i : Fin n, p = (((i : ℕ) : ℚ), ((x i : ℕ) : ℚ)) := by
  simp [statePoints, eq_comm]

/-- A grid state of grid number `n` has `n` points. -/
theorem card_statePoints (x : Equiv.Perm (Fin n)) : (statePoints x).card = n := by
  rw [statePoints, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  exact Fin.ext (by exact_mod_cast (Prod.mk.inj h).1)

/-- Each vertical circle carries exactly one point of a grid state. -/
theorem existsUnique_fst_eq (x : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃! p, p ∈ statePoints x ∧ p.1 = ((i : ℕ) : ℚ) := by
  refine ⟨(((i : ℕ) : ℚ), ((x i : ℕ) : ℚ)), ⟨(mem_statePoints_iff x _).2 ⟨i, rfl⟩, rfl⟩, ?_⟩
  rintro p ⟨hp, hpi⟩
  obtain ⟨j, rfl⟩ := (mem_statePoints_iff x p).1 hp
  have hpi' : ((j : ℕ) : ℚ) = ((i : ℕ) : ℚ) := hpi
  have hji : j = i := Fin.ext (by exact_mod_cast hpi')
  rw [hji]

/-- Each horizontal circle carries exactly one point of a grid state. -/
theorem existsUnique_snd_eq (x : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃! p, p ∈ statePoints x ∧ p.2 = ((j : ℕ) : ℚ) := by
  refine ⟨(((x.symm j : ℕ) : ℚ), ((j : ℕ) : ℚ)),
    ⟨(mem_statePoints_iff x _).2 ⟨x.symm j, by rw [Equiv.apply_symm_apply]⟩, rfl⟩, ?_⟩
  rintro p ⟨hp, hpj⟩
  obtain ⟨i, rfl⟩ := (mem_statePoints_iff x p).1 hp
  have hpj' : ((x i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := hpj
  have hij : x i = j := Fin.ext (by exact_mod_cast hpj')
  rw [← hij, Equiv.symm_apply_apply]

/-- A grid state is determined by its points. -/
theorem statePoints_injective :
    Function.Injective (statePoints : Equiv.Perm (Fin n) → Finset (ℚ × ℚ)) := by
  intro x y h
  refine Equiv.ext fun i => Fin.ext ?_
  have hi : (((i : ℕ) : ℚ), ((x i : ℕ) : ℚ)) ∈ statePoints y :=
    h ▸ (mem_statePoints_iff x _).2 ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := (mem_statePoints_iff y _).1 hi
  have hij : i = j := Fin.ext (by exact_mod_cast (Prod.mk.inj hj).1)
  subst hij
  exact_mod_cast (Prod.mk.inj hj).2

/-- The geometric description of a grid state: `n` intersection points of vertical and horizontal
circles, no two of them on one vertical circle and no two on one horizontal circle, are the
points of exactly one grid state. -/
theorem existsUnique_statePoints_eq (T : Finset (Fin n × Fin n)) (hT : T.card = n)
    (h1 : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)))
    (h2 : Set.InjOn Prod.snd (T : Set (Fin n × Fin n))) :
    ∃! x : Equiv.Perm (Fin n),
      statePoints x = T.image fun p => (((p.1 : ℕ) : ℚ), ((p.2 : ℕ) : ℚ)) := by
  classical
  have hsurj : ∀ i : Fin n, ∃ p ∈ T, p.1 = i := by
    have hc : (T.image Prod.fst).card = Fintype.card (Fin n) := by
      rw [Finset.card_image_of_injOn h1, hT, Fintype.card_fin]
    intro i
    have hi : i ∈ T.image Prod.fst := Finset.eq_univ_of_card _ hc ▸ Finset.mem_univ i
    obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi
    exact ⟨p, hp, hpi⟩
  choose f hfT hf using hsurj
  have hinj : Function.Injective fun i => (f i).2 := by
    intro i j hij
    have hfij : f i = f j := h2 (hfT i) (hfT j) hij
    rw [← hf i, ← hf j, hfij]
  have hx : statePoints (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)) =
      T.image fun p => (((p.1 : ℕ) : ℚ), ((p.2 : ℕ) : ℚ)) := by
    ext p
    rw [mem_statePoints_iff, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, hfT i, by rw [hf i]; rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : f q.1 = q := h1 (hfT q.1) hq (hf q.1)
      refine ⟨q.1, ?_⟩
      rw [Equiv.ofBijective_apply, hq']
  exact ⟨_, hx, fun y hy => statePoints_injective (hy.trans hx.symm)⟩

/-! ### Examples -/

/-- The identity of grid number `2`: the two points on the diagonal. -/
theorem statePoints_one_two : statePoints (1 : Equiv.Perm (Fin 2)) = {(0, 0), (1, 1)} := by
  decide +kernel

/-- The transposition of grid number `2`: the two points off the diagonal. -/
theorem statePoints_swap_two :
    statePoints (Equiv.swap (0 : Fin 2) 1) = {(0, 1), (1, 0)} := by
  decide +kernel

/-- The cyclic rotation `i ↦ i + 1` of grid number `3`: the point on the vertical circle `i` lies
on the horizontal circle `i + 1`. -/
theorem statePoints_finRotate_three :
    statePoints (finRotate 3) = {(0, 1), (1, 2), (2, 0)} := by
  decide +kernel

/-- The grid state given by the markings `O` of a grid diagram: its points are the lower left
corners of the marked cells, whose centres are the points `(i + 1/2, O i + 1/2)`. -/
theorem image_statePoints_O (G : GridDiagram n) :
    (statePoints G.O).image (fun p => (p.1 + 1 / 2, p.2 + 1 / 2)) = oPoints G := by
  rw [statePoints, oPoints, Finset.image_image]
  rfl

/-- Two points on one vertical circle are not the points of a grid state. -/
theorem statePoints_ne_of_same_vertical_circle (x : Equiv.Perm (Fin 2)) :
    statePoints x ≠ {(0, 0), (0, 1)} := by
  intro h
  obtain ⟨p, -, hp⟩ := existsUnique_fst_eq x 0
  have h0 := hp (0, 0) ⟨h ▸ by simp, by simp⟩
  have h1 := hp (0, 1) ⟨h ▸ by simp, by simp⟩
  have h01 : ((0 : ℚ), (0 : ℚ)) = (0, 1) := h0.trans h1.symm
  simp at h01

/-- A single point is not a grid state of grid number `2`. -/
theorem statePoints_ne_singleton (x : Equiv.Perm (Fin 2)) (p : ℚ × ℚ) : statePoints x ≠ {p} := by
  intro h
  have := card_statePoints x
  rw [h, Finset.card_singleton] at this
  omega

/-! ### The other description in the library -/

/-- The points of a grid state are those of `Grid.statePointsB`, which doubles the coordinates to
stay among the natural numbers, with the coordinates halved. -/
theorem statePoints_eq_image_statePointsB (x : Equiv.Perm (Fin n)) :
    statePoints x = (statePointsB x).image fun p => ((p.1 : ℚ) / 2, (p.2 : ℚ) / 2) := by
  rw [statePoints, statePointsB, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp

/-- For a grid state `x : Grid.State n`, the matching of the vertical circle `i` with the
horizontal circle `x i`, `statePoints x` is the set of its crossings `(i, x i)`, with rational
coordinates. -/
theorem statePoints_state (x : State n) :
    statePoints x = (Finset.univ.image fun i : Fin n => (i, x i)).image
      fun p : Fin n × Fin n => (((p.1 : ℕ) : ℚ), ((p.2 : ℕ) : ℚ)) := by
  rw [statePoints, Finset.image_image]
  rfl

/-- A grid state `x : Grid.State n` is determined by its set of points. -/
theorem statePoints_state_injective :
    Function.Injective (statePoints : State n → Finset (ℚ × ℚ)) :=
  statePoints_injective

/-! ### Rectangles and their cells -/

/-- The number of steps from `a` up to `i` on the circle with `n` points: it is `i - a` if `a`
is not above `i`, and `n + i - a` otherwise. -/
theorem sub_val_cases (a i : Fin n) :
    (a.val ≤ i.val ∧ (i - a).val = i.val - a.val) ∨
      (i.val < a.val ∧ (i - a).val = n + i.val - a.val) := by
  rcases le_or_gt a i with h | h
  · exact Or.inl ⟨h, Fin.coe_sub_iff_le.2 h⟩
  · exact Or.inr ⟨h, Fin.coe_sub_iff_lt.2 h⟩

/-- There is no rectangle on the grid of grid number `1`: its two vertical sides would lie on the
same circle. -/
theorem isEmpty_rectangle_one : IsEmpty (Rectangle 1) :=
  ⟨fun r => r.left_ne_right (Subsingleton.elim _ _)⟩

/-- Any two different vertical circles and any two different horizontal circles carry the sides
of a rectangle, whichever of the two vertical circles is to carry the left side and whichever of
the two horizontal circles the lower side. -/
theorem exists_rectangle (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ r : Rectangle n, r.left = a ∧ r.right = b ∧ r.bottom = c ∧ r.top = d :=
  ⟨⟨a, b, c, d, hab, hcd⟩, rfl, rfl, rfl, rfl⟩

/-- A rectangle is an ordered pair of different vertical circles together with an ordered pair of
different horizontal circles, so there are `(n (n - 1))²` rectangles on the grid of grid number
`n`. -/
theorem card_rectangle (n : ℕ) : Nat.card (Rectangle n) = (n * (n - 1)) ^ 2 := by
  have e : Rectangle n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} × {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun r =>
        (⟨(r.left, r.right), r.left_ne_right⟩, ⟨(r.bottom, r.top), r.bottom_ne_top⟩)
      invFun := fun p => ⟨p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2, p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have h₁ : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n)).offDiag := by
      ext p
      simp [Finset.mem_offDiag]
    rw [Fintype.card_subtype, h₁, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_one]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, h, sq]

/-- The cell at the lower left corner of a rectangle is one of its cells. -/
theorem lowerLeft_mem_squares (r : Rectangle n) : (r.left, r.bottom) ∈ r.squares := by
  have h₁ := Fin.val_ne_of_ne r.left_ne_right
  have h₂ := Fin.val_ne_of_ne r.bottom_ne_top
  have h₃ := sub_val_cases r.left r.left
  have h₄ := sub_val_cases r.left r.right
  have h₅ := sub_val_cases r.bottom r.bottom
  have h₆ := sub_val_cases r.bottom r.top
  have h₇ := r.left.isLt
  have h₈ := r.bottom.isLt
  simp only [Rectangle.squares, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- No cell in the column to the right of the right side, and no cell in the row above the upper
side, is a cell of the rectangle. -/
theorem not_mem_squares_of_right_or_top (r : Rectangle n) (p : Fin n × Fin n)
    (h : p.1 = r.right ∨ p.2 = r.top) : p ∉ r.squares := by
  simp only [Rectangle.squares, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h with h | h <;> rw [h] <;> omega

/-- A rectangle on the grid of grid number `5` that stays inside the fundamental square: two
columns wide, three rows high, with its six cells. -/
theorem squares_plain :
    (⟨1, 3, 0, 3, by decide, by decide⟩ : Rectangle 5).squares =
      {(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} := by
  decide

/-- A rectangle on the grid of grid number `5` that crosses both edges of the fundamental square:
its four cells lie in the columns `4`, `0` and the rows `3`, `4`. -/
theorem squares_wrap :
    (⟨4, 1, 3, 0, by decide, by decide⟩ : Rectangle 5).squares =
      {(0, 3), (0, 4), (4, 3), (4, 4)} := by
  decide

/-- Exactly `w` points of the circle with `n` points are fewer than `w` steps above `a`, for
`w ≤ n`. -/
theorem card_filter_sub_val_lt (a : Fin n) (w : ℕ) (hw : w ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i - a).val < w).card = w := by
  cases n with
  | zero => exact a.elim0
  | succ m =>
    have h : (Finset.univ.filter fun i : Fin (m + 1) => (i - a).val < w) =
        (Finset.univ.filter fun k : Fin (m + 1) => k.val < w).map
          (Equiv.addRight a).toEmbedding := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.coe_addRight]
      constructor
      · intro hi
        exact ⟨i - a, hi, sub_add_cancel i a⟩
      · rintro ⟨k, hk, rfl⟩
        rwa [add_sub_cancel_right]
    rw [h, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hw]

/-- The number of cells of a rectangle is its width times its height, both counted cyclically. -/
theorem card_squares (r : Rectangle n) :
    r.squares.card = (r.right - r.left).val * (r.top - r.bottom).val := by
  rw [Rectangle.squares, ← Finset.univ_product_univ,
    Finset.filter_product (fun i : Fin n => (i - r.left).val < (r.right - r.left).val)
      (fun j : Fin n => (j - r.bottom).val < (r.top - r.bottom).val),
    Finset.card_product, card_filter_sub_val_lt _ _ (r.right - r.left).isLt.le,
    card_filter_sub_val_lt _ _ (r.top - r.bottom).isLt.le]

/-- The rectangle on the other side of the two vertical sides of `r`, between the same two
horizontal circles. -/
def besideOf (r : Rectangle n) : Rectangle n :=
  ⟨r.right, r.left, r.bottom, r.top, r.left_ne_right.symm, r.bottom_ne_top⟩

/-- The rectangle on the other side of the two horizontal sides of `r`, between the same two
vertical circles. -/
def aboveOf (r : Rectangle n) : Rectangle n :=
  ⟨r.left, r.right, r.top, r.bottom, r.left_ne_right, r.bottom_ne_top.symm⟩

/-- The four rectangles with the same four corners tile the torus: every cell lies in exactly one
of `r`, the rectangle beside it, the rectangle above it and the rectangle diagonally opposite. -/
theorem existsUnique_mem_squares (r : Rectangle n) (p : Fin n × Fin n) :
    ∃! s, s ∈ [r, besideOf r, aboveOf r, besideOf (aboveOf r)] ∧ p ∈ s.squares := by
  have hA : (p.1 - r.right).val < (r.left - r.right).val ↔
      ¬ (p.1 - r.left).val < (r.right - r.left).val := by
    have h₁ := Fin.val_ne_of_ne r.left_ne_right
    have h₂ := sub_val_cases r.left p.1
    have h₃ := sub_val_cases r.left r.right
    have h₄ := sub_val_cases r.right p.1
    have h₅ := sub_val_cases r.right r.left
    have h₆ := r.left.isLt
    have h₇ := r.right.isLt
    have h₈ := p.1.isLt
    omega
  have hB : (p.2 - r.top).val < (r.bottom - r.top).val ↔
      ¬ (p.2 - r.bottom).val < (r.top - r.bottom).val := by
    have h₁ := Fin.val_ne_of_ne r.bottom_ne_top
    have h₂ := sub_val_cases r.bottom p.2
    have h₃ := sub_val_cases r.bottom r.top
    have h₄ := sub_val_cases r.top p.2
    have h₅ := sub_val_cases r.top r.bottom
    have h₆ := r.bottom.isLt
    have h₇ := r.top.isLt
    have h₈ := p.2.isLt
    omega
  have m₁ : p ∈ r.squares ↔ (p.1 - r.left).val < (r.right - r.left).val ∧
      (p.2 - r.bottom).val < (r.top - r.bottom).val := by
    simp [Rectangle.squares]
  have m₂ : p ∈ (besideOf r).squares ↔ ¬ (p.1 - r.left).val < (r.right - r.left).val ∧
      (p.2 - r.bottom).val < (r.top - r.bottom).val := by
    rw [← hA]; simp [Rectangle.squares, besideOf]
  have m₃ : p ∈ (aboveOf r).squares ↔ (p.1 - r.left).val < (r.right - r.left).val ∧
      ¬ (p.2 - r.bottom).val < (r.top - r.bottom).val := by
    rw [← hB]; simp [Rectangle.squares, aboveOf]
  have m₄ : p ∈ (besideOf (aboveOf r)).squares ↔
      ¬ (p.1 - r.left).val < (r.right - r.left).val ∧
        ¬ (p.2 - r.bottom).val < (r.top - r.bottom).val := by
    rw [← hA, ← hB]; simp [Rectangle.squares, besideOf, aboveOf]
  by_cases a : (p.1 - r.left).val < (r.right - r.left).val <;>
    by_cases b : (p.2 - r.bottom).val < (r.top - r.bottom).val
  · refine ⟨r, ⟨by simp, m₁.2 ⟨a, b⟩⟩, ?_⟩
    rintro s ⟨hs, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd a (m₂.1 hp).1
    · exact absurd b (m₃.1 hp).2
    · exact absurd a (m₄.1 hp).1
  · refine ⟨aboveOf r, ⟨by simp, m₃.2 ⟨a, b⟩⟩, ?_⟩
    rintro s ⟨hs, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd (m₁.1 hp).2 b
    · exact absurd a (m₂.1 hp).1
    · rfl
    · exact absurd a (m₄.1 hp).1
  · refine ⟨besideOf r, ⟨by simp, m₂.2 ⟨a, b⟩⟩, ?_⟩
    rintro s ⟨hs, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd (m₁.1 hp).1 a
    · rfl
    · exact absurd (m₃.1 hp).1 a
    · exact absurd b (m₄.1 hp).2
  · refine ⟨besideOf (aboveOf r), ⟨by simp, m₄.2 ⟨a, b⟩⟩, ?_⟩
    rintro s ⟨hs, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd (m₁.1 hp).1 a
    · exact absurd (m₂.1 hp).2 b
    · exact absurd (m₃.1 hp).1 a
    · rfl

/-! ### Crossings in the interior of a rectangle -/

/-- The circle after the circle `i`, going round the torus: it is the circle `i + 1`, and the
circle `0` after the last one. -/
theorem finRotate_val_cases (i : Fin n) :
    (i.val + 1 < n ∧ (finRotate n i).val = i.val + 1) ∨
      (i.val + 1 = n ∧ (finRotate n i).val = 0) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rcases eq_or_ne i (Fin.last m) with h | h
    · right
      rw [h, finRotate_last]
      simp
    · left
      have h₁ : i.val ≠ m := fun h' => h (Fin.ext h')
      have h₂ := i.isLt
      rw [coe_finRotate_of_ne_last h]
      omega

/-- On the grid of grid number `4`, the only crossing in the interior of the square of side `2`
with lower left corner `(0, 0)` is its centre `(1, 1)`. -/
theorem isInterior_square_four : ∀ i j : Fin 4,
    (⟨0, 2, 0, 2, by decide, by decide⟩ : Rectangle 4).IsInterior i j ↔ i = 1 ∧ j = 1 := by
  unfold Rectangle.IsInterior
  decide

/-- On the grid of grid number `5`, the rectangle with lower left corner `(3, 4)` and upper right
corner `(1, 2)` crosses both edges of the fundamental square. It is three cells wide and three
cells high, and the crossings in its interior are the four crossings of the vertical circles `4`,
`0` with the horizontal circles `0`, `1`. -/
theorem isInterior_wrap_five : ∀ i j : Fin 5,
    (⟨3, 1, 4, 2, by decide, by decide⟩ : Rectangle 5).IsInterior i j ↔
      (i = 4 ∨ i = 0) ∧ (j = 0 ∨ j = 1) := by
  unfold Rectangle.IsInterior
  decide

/-- The crossings on the four circles that carry the sides of a rectangle do not lie in its
interior. -/
theorem not_isInterior_of_mem_sides (r : Rectangle n) (i j : Fin n)
    (h : i = r.left ∨ i = r.right ∨ j = r.bottom ∨ j = r.top) : ¬ r.IsInterior i j := by
  have h₁ := sub_val_cases r.left r.left
  have h₂ := sub_val_cases r.bottom r.bottom
  unfold Rectangle.IsInterior
  rcases h with h | h | h | h <;> rw [h] <;> omega

/-- The crossing at the upper right vertex of the cell `(i, j)` lies in the interior of a
rectangle exactly when the four cells around it are cells of the rectangle. -/
theorem isInterior_iff_four_cells (r : Rectangle n) (i j : Fin n) :
    r.IsInterior (finRotate n i) (finRotate n j) ↔
      (i, j) ∈ r.squares ∧ (finRotate n i, j) ∈ r.squares ∧ (i, finRotate n j) ∈ r.squares ∧
        (finRotate n i, finRotate n j) ∈ r.squares := by
  have hx : 0 < (finRotate n i - r.left).val ∧
      (finRotate n i - r.left).val < (r.right - r.left).val ↔
        (i - r.left).val < (r.right - r.left).val ∧
          (finRotate n i - r.left).val < (r.right - r.left).val := by
    have h₁ := Fin.val_ne_of_ne r.left_ne_right
    have h₂ := sub_val_cases r.left i
    have h₃ := sub_val_cases r.left r.right
    have h₄ := sub_val_cases r.left (finRotate n i)
    have h₅ := finRotate_val_cases i
    have h₆ := r.left.isLt
    have h₇ := r.right.isLt
    omega
  have hy : 0 < (finRotate n j - r.bottom).val ∧
      (finRotate n j - r.bottom).val < (r.top - r.bottom).val ↔
        (j - r.bottom).val < (r.top - r.bottom).val ∧
          (finRotate n j - r.bottom).val < (r.top - r.bottom).val := by
    have h₁ := Fin.val_ne_of_ne r.bottom_ne_top
    have h₂ := sub_val_cases r.bottom j
    have h₃ := sub_val_cases r.bottom r.top
    have h₄ := sub_val_cases r.bottom (finRotate n j)
    have h₅ := finRotate_val_cases j
    have h₆ := r.bottom.isLt
    have h₇ := r.top.isLt
    omega
  simp only [Rectangle.IsInterior, Rectangle.squares, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨(hx.1 ⟨a, b⟩).1, (hy.1 ⟨c, d⟩).1⟩, ⟨b, (hy.1 ⟨c, d⟩).1⟩, ⟨(hx.1 ⟨a, b⟩).1, d⟩, b, d⟩
  · rintro ⟨⟨a, b⟩, -, -, c, d⟩
    exact ⟨(hx.2 ⟨a, c⟩).1, c, (hy.2 ⟨b, d⟩).1, d⟩

/-- A rectangle whose right side lies on the vertical circle next to the one of its left side
has no crossing in its interior. -/
theorem not_isInterior_of_width_one (r : Rectangle n) (h : r.right = finRotate n r.left)
    (i j : Fin n) : ¬ r.IsInterior i j := by
  have h₁ := Fin.val_ne_of_ne r.left_ne_right
  have h₂ := sub_val_cases r.left r.right
  have h₃ := finRotate_val_cases r.left
  have h₄ := r.left.isLt
  rw [h] at h₁ h₂
  unfold Rectangle.IsInterior
  rw [h]
  omega

/-! ### Rectangles connecting two states -/

/-- The rectangle with its left side on the vertical circle `a` and its right side on `b` whose
lower left and upper right corners are the points of the state `x` on these two circles. -/
def ofCols (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) : Rectangle n :=
  ⟨a, b, x a, x b, hab, fun h => hab (x.injective h)⟩

/-- A rectangle connects `x` to `y` exactly when its lower left and upper right corners are
points of `x` and `y` is `x` with the two points on the vertical sides of the rectangle
exchanged. -/
theorem connects_iff (r : Rectangle n) (x y : Equiv.Perm (Fin n)) :
    r.Connects x y ↔
      x r.left = r.bottom ∧ x r.right = r.top ∧ y = x * Equiv.swap r.left r.right := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, Equiv.ext fun c => ?_⟩
    rw [Equiv.Perm.mul_apply]
    by_cases hl : c = r.left
    · rw [hl, Equiv.swap_apply_left, h₃, h₂]
    by_cases hr : c = r.right
    · rw [hr, Equiv.swap_apply_right, h₄, h₁]
    · rw [Equiv.swap_apply_of_ne_of_ne hl hr, h₅ c hl hr]
  · rintro ⟨h₁, h₂, rfl⟩
    refine ⟨h₁, h₂, ?_, ?_, fun c hl hr => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h₂]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, h₁]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hl hr]

/-- Exchanging the points of a state `x` on two vertical circles `a` and `b` gives a state to
which `x` is connected by the rectangle with lower left corner `(a, x a)` and upper right corner
`(b, x b)`. -/
theorem connects_ofCols (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    (ofCols x a b hab).Connects x (x * Equiv.swap a b) :=
  (connects_iff _ x _).2 ⟨rfl, rfl, rfl⟩

/-- On the grid of grid number `2`, the cell with lower left vertex `(0, 0)` connects the state
with points `(0, 0)`, `(1, 1)` to the state with points `(0, 1)`, `(1, 0)`, and not the second to
the first: the direction matters. -/
theorem connects_cell_two :
    (⟨0, 1, 0, 1, by decide, by decide⟩ : Rectangle 2).Connects 1 (Equiv.swap 0 1) ∧
      ¬ (⟨0, 1, 0, 1, by decide, by decide⟩ : Rectangle 2).Connects (Equiv.swap 0 1) 1 := by
  unfold Rectangle.Connects
  decide

/-- A rectangle that connects `x` to `y` does not connect `y` to `x`. -/
theorem not_connects_symm (r : Rectangle n) (x y : Equiv.Perm (Fin n)) (h : r.Connects x y) :
    ¬ r.Connects y x :=
  fun h' => r.bottom_ne_top (h.1.symm.trans h'.2.2.1)

/-- If `r` connects `x` to `y`, then the two rectangles sharing a pair of opposite sides with `r`
connect `y` to `x`, and the rectangle diagonally opposite to `r` connects `x` to `y` as well. -/
theorem connects_complements (r : Rectangle n) (x y : Equiv.Perm (Fin n)) (h : r.Connects x y) :
    (besideOf r).Connects y x ∧ (aboveOf r).Connects y x ∧
      (besideOf (aboveOf r)).Connects x y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨⟨h₄, h₃, h₂, h₁, fun c hr hl => (h₅ c hl hr).symm⟩,
    ⟨h₃, h₄, h₁, h₂, fun c hl hr => (h₅ c hl hr).symm⟩,
    ⟨h₂, h₁, h₄, h₃, fun c hr hl => h₅ c hl hr⟩⟩

/-- The four corners of a rectangle connecting `x` to `y` are points of the two states: the lower
left and the upper right corner are points of `x`, the upper left and the lower right corner are
points of `y`. So the lower side, run from left to right, and the upper side, run from right to
left, both start at a point of `x` and end at a point of `y`. -/
theorem corners_mem_statePoints (r : Rectangle n) (x y : Equiv.Perm (Fin n))
    (h : r.Connects x y) :
    (((r.left : ℕ) : ℚ), ((r.bottom : ℕ) : ℚ)) ∈ statePoints x ∧
      (((r.right : ℕ) : ℚ), ((r.top : ℕ) : ℚ)) ∈ statePoints x ∧
      (((r.left : ℕ) : ℚ), ((r.top : ℕ) : ℚ)) ∈ statePoints y ∧
      (((r.right : ℕ) : ℚ), ((r.bottom : ℕ) : ℚ)) ∈ statePoints y := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
  simp only [statePoints, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨r.left, by rw [h₁]⟩, ⟨r.right, by rw [h₂]⟩, ⟨r.left, by rw [h₃]⟩, ⟨r.right, by rw [h₄]⟩⟩

/-- Two states connected by a rectangle differ exactly on the two vertical circles that carry its
vertical sides. -/
theorem filter_ne_eq_of_connects (r : Rectangle n) (x y : Equiv.Perm (Fin n))
    (h : r.Connects x y) : (Finset.univ.filter fun i => x i ≠ y i) = {r.left, r.right} := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hi
    by_contra hcon
    rw [not_or] at hcon
    exact hi (h₅ i hcon.1 hcon.2)
  · rintro (rfl | rfl)
    · rw [h₁, h₃]
      exact r.bottom_ne_top
    · rw [h₂, h₄]
      exact r.bottom_ne_top.symm

/-- Two states connected by a rectangle have different points exactly on the two horizontal
circles that carry its horizontal sides. -/
theorem filter_symm_ne_eq_of_connects (r : Rectangle n) (x y : Equiv.Perm (Fin n))
    (h : r.Connects x y) :
    (Finset.univ.filter fun j => x.symm j ≠ y.symm j) = {r.bottom, r.top} := by
  have hf := filter_ne_eq_of_connects r x y h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  ext j
  have hj : x.symm j ≠ y.symm j ↔ x.symm j ∈ Finset.univ.filter fun i => x i ≠ y i := by
    rw [Finset.mem_filter, Equiv.apply_symm_apply]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun hne e => hne (y.eq_symm_apply.2 e.symm), fun hne e => hne (y.eq_symm_apply.1 e).symm⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, hf, Finset.mem_insert,
    Finset.mem_singleton, Equiv.symm_apply_eq, h₁, h₂]

/-- A rectangle connecting `x` to the state obtained from `x` by exchanging its points on the
vertical circles `a` and `b` has its vertical sides on `a` and `b`: it is one of the two
rectangles with lower left corner `(a, x a)` and `(b, x b)`. -/
theorem rect_eq_ofCols (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (r : Rect x (x * Equiv.swap a b)) :
    r.1 = ofCols x a b hab ∨ r.1 = ofCols x b a hab.symm := by
  obtain ⟨⟨l, r', bt, tp, hne, hne'⟩, hr⟩ := r
  have h₁ := filter_ne_eq_of_connects _ x _ hr
  rw [filter_ne_eq_of_connects _ x _ (connects_ofCols x a b hab)] at h₁
  have hl : l = a ∨ l = b := by
    have : l ∈ ({a, b} : Finset (Fin n)) := by
      rw [show ({a, b} : Finset (Fin n)) = {l, r'} from h₁]; simp
    simpa using this
  have hr' : r' = a ∨ r' = b := by
    have : r' ∈ ({a, b} : Finset (Fin n)) := by
      rw [show ({a, b} : Finset (Fin n)) = {l, r'} from h₁]; simp
    simpa using this
  obtain ⟨h₂, h₃, -⟩ := hr
  simp only at h₂ h₃
  simp only [ofCols, Rectangle.mk.injEq]
  rcases hl with rfl | rfl <;> rcases hr' with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl, h₂.symm, h₃.symm⟩
  · exact Or.inr ⟨rfl, rfl, h₂.symm, h₃.symm⟩
  · exact absurd rfl hne

/-- The count of the rectangles connecting two states: there are exactly two if the points of
the two states differ on exactly two horizontal circles, and none otherwise. -/
theorem card_rect (x y : Equiv.Perm (Fin n)) :
    Nat.card (Rect x y) =
      if (Finset.univ.filter fun j => x.symm j ≠ y.symm j).card = 2 then 2 else 0 := by
  have key : (Finset.univ.filter fun j => x.symm j ≠ y.symm j) = (y * x⁻¹).support := by
    ext j
    rw [Finset.mem_filter, Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun hne e => hne (y.eq_symm_apply.2 e), fun hne e => hne (y.eq_symm_apply.1 e)⟩
  rw [key]
  split_ifs with h
  · obtain ⟨c, d, hcd, hσ⟩ := Equiv.Perm.card_support_eq_two.1 h
    have hy : y = x * Equiv.swap (x⁻¹ c) (x⁻¹ d) := by
      rw [← Equiv.swap_mul_eq_mul_swap, ← hσ, inv_mul_cancel_right]
    have hab : x⁻¹ c ≠ x⁻¹ d := fun e => hcd (x⁻¹.injective e)
    subst hy
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨ofCols x _ _ hab, connects_ofCols x _ _ hab⟩,
      ⟨ofCols x _ _ hab.symm, Equiv.swap_comm (x⁻¹ c) (x⁻¹ d) ▸ connects_ofCols x _ _ hab.symm⟩,
      fun e => hab (congrArg (fun r : Rect x _ => r.1.left) e), ?_⟩
    ext r
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases rect_eq_ofCols x _ _ hab r with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨r, hr⟩ => h (Equiv.Perm.card_support_eq_two.2 ⟨x r.left, x r.right,
      fun e => r.left_ne_right (x.injective e), ?_⟩)⟩
    rw [Equiv.swap_apply_apply, ← ((connects_iff r x y).1 hr).2.2]

/-- No rectangle connects a state to itself. -/
theorem isEmpty_rect_self (x : Equiv.Perm (Fin n)) : IsEmpty (Rect x x) :=
  ⟨fun r => not_connects_symm r.1 x x r.2 r.2⟩

/-- On the grid of grid number `2`, the rectangles connecting the state with points `(0, 0)`,
`(1, 1)` to the state with points `(0, 1)`, `(1, 0)` are the cell with lower left vertex `(0, 0)`
and the cell with lower left vertex `(1, 1)`; the other two cells connect the second state to the
first. -/
theorem rect_two (r : Rect (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1)) :
    r.1.squares = {(0, 0)} ∨ r.1.squares = {(1, 1)} := by
  rcases rect_eq_ofCols 1 0 1 (by decide) ⟨r.1, by simpa using r.2⟩ with e | e
  · left
    rw [show r.1 = ofCols 1 0 1 (by decide) from e]
    decide
  · right
    rw [show r.1 = ofCols 1 1 0 (by decide) from e]
    decide

/-- On the grid of grid number `4`, no rectangle connects the state with points `(0, 0)`,
`(1, 1)`, `(2, 2)`, `(3, 3)` to the state with points `(0, 1)`, `(1, 0)`, `(2, 3)`, `(3, 2)`:
the two states differ on four circles, although the cell with lower left vertex `(0, 0)` has two
opposite corners in each of them. -/
theorem isEmpty_rect_two_swaps :
    IsEmpty (Rect (1 : Equiv.Perm (Fin 4)) (Equiv.swap 0 1 * Equiv.swap 2 3)) := by
  refine ⟨fun r => ?_⟩
  have h := congrArg Finset.card (filter_ne_eq_of_connects r.1 _ _ r.2)
  rw [Finset.card_pair r.1.left_ne_right] at h
  revert h
  decide

/-! ### Empty rectangles -/

/-- A rectangle is empty for a state exactly when none of the crossings in its interior is a
point of the state. -/
theorem isEmptyFor_iff_statePoints (r : Rectangle n) (x : Equiv.Perm (Fin n)) :
    r.IsEmptyFor x ↔
      ∀ i j : Fin n, r.IsInterior i j → (((i : ℕ) : ℚ), ((j : ℕ) : ℚ)) ∉ statePoints x := by
  constructor
  · intro h i j hij hmem
    obtain ⟨c, hc⟩ := (mem_statePoints_iff x _).1 hmem
    have h₁ : i = c := Fin.ext (by exact_mod_cast (Prod.mk.inj hc).1)
    have h₂ : j = x c := Fin.ext (by exact_mod_cast (Prod.mk.inj hc).2)
    rw [h₁, h₂] at hij
    exact h c hij
  · intro h c hc
    exact h c (x c) hc ((mem_statePoints_iff x _).2 ⟨c, rfl⟩)

/-- For a rectangle connecting `x` to `y`, no point of `x` lies in its interior if and only if no
point of `y` does: the two states differ only at the corners. -/
theorem isEmptyFor_iff_of_connects (r : Rectangle n) (x y : Equiv.Perm (Fin n))
    (h : r.Connects x y) : r.IsEmptyFor x ↔ r.IsEmptyFor y := by
  have key : ∀ c, x c = y c ∨ ∀ j, ¬ r.IsInterior c j := by
    intro c
    by_cases hl : c = r.left
    · exact Or.inr fun j => not_isInterior_of_mem_sides r c j (Or.inl hl)
    by_cases hr : c = r.right
    · exact Or.inr fun j => not_isInterior_of_mem_sides r c j (Or.inr (Or.inl hr))
    · exact Or.inl (h.2.2.2.2 c hl hr)
  constructor
  · intro H c hc
    rcases key c with e | e
    · exact H c (e ▸ hc)
    · exact e _ hc
  · intro H c hc
    rcases key c with e | e
    · exact H c (e ▸ hc)
    · exact e _ hc

/-- A rectangle whose right side lies on the vertical circle next to the one of its left side is
empty for every state. -/
theorem isEmptyFor_of_width_one (r : Rectangle n) (h : r.right = finRotate n r.left)
    (x : Equiv.Perm (Fin n)) : r.IsEmptyFor x :=
  fun c => not_isInterior_of_width_one r h c (x c)

/-- On the grid of grid number `4`, the square of side `2` with lower left corner `(0, 0)` is
empty for the state with points `(0, 0)`, `(1, 3)`, `(2, 2)`, `(3, 1)`, which avoids its centre,
and it is not empty for the state with points `(0, 0)`, `(1, 1)`, `(2, 2)`, `(3, 3)`. It
connects each of the two states to another state. -/
theorem isEmptyFor_square_four :
    (⟨0, 2, 0, 2, by decide, by decide⟩ : Rectangle 4).IsEmptyFor (Equiv.swap 1 3) ∧
      ¬ (⟨0, 2, 0, 2, by decide, by decide⟩ : Rectangle 4).IsEmptyFor 1 := by
  unfold Rectangle.IsEmptyFor Rectangle.IsInterior
  decide

/-- On the grid of grid number `4`, the rectangle with lower left corner `(0, 0)` and upper right
corner `(3, 2)` connects the state `x` with points `(0, 0)`, `(1, 3)`, `(2, 1)`, `(3, 2)` to
another state, and it is not empty: the point `(2, 1)` of `x` lies in its interior. -/
theorem not_isEmptyFor_wide_four :
    (⟨0, 3, 0, 2, by decide, by decide⟩ : Rectangle 4).Connects
        (Equiv.swap 1 3 * Equiv.swap 2 3) (Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 0 3) ∧
      ¬ (⟨0, 3, 0, 2, by decide, by decide⟩ : Rectangle 4).IsEmptyFor
        (Equiv.swap 1 3 * Equiv.swap 2 3) := by
  unfold Rectangle.Connects Rectangle.IsEmptyFor Rectangle.IsInterior
  decide

/-- On the grid of grid number `3`, two rectangles connect the state with points `(0, 0)`,
`(1, 1)`, `(2, 2)` to the state with points `(0, 2)`, `(1, 1)`, `(2, 0)`: the square with lower
left corner `(0, 0)` and upper right corner `(2, 2)`, and the cell with lower left vertex
`(2, 2)`, which crosses both edges of the fundamental square. -/
theorem card_rect_three :
    Nat.card (Rect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2)) = 2 := by
  rw [card_rect]
  decide

/-- Of these two rectangles only the cell is empty, since the point `(1, 1)` lies in the interior
of the square: every empty rectangle between the two states has its lower left corner at
`(2, 2)` and its upper right corner at `(0, 0)`. -/
theorem emptyRect_three (r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2)) :
    r.1.left = 2 ∧ r.1.right = 0 ∧ r.1.bottom = 2 ∧ r.1.top = 0 := by
  obtain ⟨r, hr, he⟩ := r
  show r.left = 2 ∧ r.right = 0 ∧ r.bottom = 2 ∧ r.top = 0
  rcases rect_eq_ofCols 1 0 2 (by decide) ⟨r, by simpa using hr⟩ with e | e
  · exfalso
    rw [show r = ofCols 1 0 2 (by decide) from e] at he
    revert he
    unfold Rectangle.IsEmptyFor Rectangle.IsInterior
    decide
  · rw [show r = ofCols 1 2 0 (by decide) from e]
    decide

/-- The separating value: there are two rectangles but exactly one empty rectangle from the state
with points `(0, 0)`, `(1, 1)`, `(2, 2)` to the state with points `(0, 2)`, `(1, 1)`, `(2, 0)` on
the grid of grid number `3`. -/
theorem card_emptyRect_three :
    Nat.card (EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun r s => ?_⟩, ⟨⟨⟨2, 0, 2, 0, by decide, by decide⟩, ?_⟩⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := emptyRect_three r
    obtain ⟨h₅, h₆, h₇, h₈⟩ := emptyRect_three s
    obtain ⟨⟨l, r', b, t, _, _⟩, _⟩ := r
    obtain ⟨⟨l', r'', b', t', _, _⟩, _⟩ := s
    simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rfl
  · unfold Rectangle.Connects Rectangle.IsEmptyFor Rectangle.IsInterior
    decide

/-- An empty rectangle that starts at the state with points `(i, i)` is a cell of the diagonal,
on every grid: its right side lies on the vertical circle next to the one of its left side, and
its lower and upper sides lie on the horizontal circles with the same numbers. -/
theorem emptyRect_from_one (y : Equiv.Perm (Fin n)) (r : EmptyRect (1 : Equiv.Perm (Fin n)) y) :
    r.1.right = finRotate n r.1.left ∧ r.1.bottom = r.1.left ∧ r.1.top = r.1.right := by
  obtain ⟨r, hr, he⟩ := r
  show r.right = finRotate n r.left ∧ r.bottom = r.left ∧ r.top = r.right
  have hb : r.bottom = r.left := by rw [← hr.1, Equiv.Perm.one_apply]
  have ht : r.top = r.right := by rw [← hr.2.1, Equiv.Perm.one_apply]
  refine ⟨?_, hb, ht⟩
  by_contra hne
  have h₁ := he (finRotate n r.left)
  rw [Equiv.Perm.one_apply] at h₁
  apply h₁
  have h₂ := Fin.val_ne_of_ne r.left_ne_right
  have h₃ := Fin.val_ne_of_ne hne
  have h₄ := sub_val_cases r.left r.right
  have h₅ := sub_val_cases r.left (finRotate n r.left)
  have h₆ := finRotate_val_cases r.left
  have h₇ := r.left.isLt
  have h₈ := r.right.isLt
  unfold Rectangle.IsInterior
  rw [hb, ht]
  omega

/-- Conversely every cell of the diagonal is an empty rectangle starting at the state with points
`(i, i)`, on the grid of grid number `n ≥ 2`: it leads to the state in which the points on the
vertical circles through its left and right sides are exchanged. -/
theorem nonempty_emptyRect_from_one (hn : 2 ≤ n) (a : Fin n) :
    Nonempty (EmptyRect (1 : Equiv.Perm (Fin n)) (Equiv.swap a (finRotate n a))) := by
  have ha : a ≠ finRotate n a := by
    have h₁ := finRotate_val_cases a
    intro e
    have h₂ := congrArg Fin.val e
    omega
  refine ⟨⟨ofCols 1 a (finRotate n a) ha, ?_, isEmptyFor_of_width_one _ rfl _⟩⟩
  have h := connects_ofCols 1 a (finRotate n a) ha
  rwa [one_mul] at h

/-! ### The other description of rectangles in the library -/

/-- The rectangles of this file and the rectangles `Grid.RectB` are the same records of four
grid circles. -/
def rectangleEquivRectB : Rectangle n ≃ RectB n where
  toFun := Legacy.toRectB
  invFun := Legacy.ofRectB
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cells of a rectangle are the cells on which the 2-chain of the corresponding rectangle
`Grid.RectB` takes the value `1`. -/
theorem mem_squares_iff_chain (r : Rectangle n) (p : Fin n × Fin n) :
    p ∈ r.squares ↔ (rectangleEquivRectB r).chain p = 1 := by
  rw [show rectangleEquivRectB r = Legacy.toRectB r from rfl, Legacy.chain_toRectB]
  split_ifs with h <;> simp [h]

/-- A crossing lies in the interior of a rectangle exactly when its vertical circle lies
strictly between the left and the right side and its horizontal circle strictly between the lower
and the upper side, in the sense of the cyclic intervals `Grid.InOpenArc`. -/
theorem isInterior_iff_inOpenArc (r : Rectangle n) (i j : Fin n) :
    r.IsInterior i j ↔ InOpenArc r.left r.right i ∧ InOpenArc r.bottom r.top j :=
  Legacy.isInterior_iff r i j

/-- The rectangle that starts at the state `x` with its vertical sides on `a` and `b` is empty
for `x` exactly when the columns `a`, `b` satisfy `Grid.EmptyAt`. -/
theorem isEmptyFor_ofCols_iff_emptyAt (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    (ofCols x a b hab).IsEmptyFor x ↔ EmptyAt x a b := by
  unfold Rectangle.IsEmptyFor EmptyAt
  simp only [Legacy.isInterior_iff, ofCols, not_and]

/-- A rectangle is an empty rectangle from `x` to `y` exactly when it underlies an empty
rectangle `Grid.EmptyRectB` with initial state `x` and final state `y`. -/
theorem emptyRect_iff_emptyRectB (ρ : Rectangle n) (x y : Equiv.Perm (Fin n)) :
    ρ.Connects x y ∧ ρ.IsEmptyFor x ↔
      ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect = rectangleEquivRectB ρ := by
  constructor
  · intro h
    exact ⟨Legacy.toEmptyRectB ⟨ρ, h⟩, rfl, rfl, rfl⟩
  · rintro ⟨r, rfl, rfl, hr⟩
    have e : ρ = Legacy.ofRectB r.rect := by rw [hr]; rfl
    rw [e]
    exact (Legacy.ofEmptyRectB r).2

/-- The empty rectangles between all pairs of states correspond one to one to the empty
rectangles `Grid.EmptyRectB`, an empty rectangle from `x` to `y` going to the one with the same
four circles, initial state `x` and final state `y`. -/
def sigmaEmptyRectEquiv : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) ≃ EmptyRectB n where
  toFun r := Legacy.toEmptyRectB r.2.2
  invFun r := ⟨r.src, r.tgt, Legacy.ofEmptyRectB r⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The grid of grid number `2` has four empty rectangles in all, its four cells: each cell is an
empty rectangle between the two states, in one direction. -/
theorem card_sigma_emptyRect_two :
    Nat.card (Σ x y : Equiv.Perm (Fin 2), EmptyRect x y) = 4 := by
  rw [Nat.card_congr sigmaEmptyRectEquiv, Nat.card_eq_fintype_card]
  decide

/-! ### The Maslov grading across an empty rectangle -/

/-- Across an empty rectangle `r` from the state `x` to the state `y` the Maslov grading drops by
one and rises by two for every marking `O` in a cell of `r`:
`M(x) = M(y) + 1 - 2 #(r ∩ O)`. -/
theorem maslov_emptyRect (G : GridDiagram n) (x y : Equiv.Perm (Fin n)) (r : EmptyRect x y) :
    maslov G x = maslov G y + 1 -
      2 * ((Finset.univ.filter fun i => (i, G.O i) ∈ r.1.squares).card : ℤ) := by
  have h := (Legacy.toDiagram G).maslov_src (Legacy.toEmptyRectB r)
  simp only [Legacy.toEmptyRectB_src, Legacy.toEmptyRectB_tgt, Legacy.toEmptyRectB_rect,
    Legacy.chain_toRectB] at h
  rw [Legacy.maslov_eq, Legacy.maslov_eq, h, Finset.sum_boole]
  rfl

end GradingSanity

end Grid
