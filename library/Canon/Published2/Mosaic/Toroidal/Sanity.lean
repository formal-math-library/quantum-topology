/-
Tests for mosaic tiles, toroidal knot mosaics, their smoothings and their components.
-/
import Canon.Published2.Mosaic.Toroidal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for knot mosaics on the torus

The connection rules of the tiles, the smoothings of a crossing, and the number of components of
grids of crossings, of the trefoil and of a link with a smoothed crossing.
-/

namespace Published2.Mosaic.ToroidalSanity

open Toroidal

section Tiles

local instance fintypeTile : Fintype Tile :=
  ⟨{.blank, .leftBottom, .bottomRight, .rightTop, .topLeft, .horizontal, .vertical,
    .leftBottomRightTop, .topLeftBottomRight, .horizontalOver, .verticalOver},
    fun t => by cases t <;> decide⟩

/-- Value. There are eleven tiles. -/
theorem card_tile : Fintype.card Tile = 11 := rfl

/-- Property. Each arc of a tile can be followed in both directions. -/
theorem exit_eq_some_comm :
    ∀ (t : Tile) (s s' : Fin 4), t.exit s = some s' ↔ t.exit s' = some s := by
  decide

/-- Property. No arc of a tile returns to the side from which it comes. -/
theorem exit_ne_some_self : ∀ (t : Tile) (s : Fin 4), t.exit s ≠ some s := by
  decide

/-- Value. The tile with an arc around its upper left corner joins the top and the left side, and
has no connection point on the other two sides. -/
theorem exit_topLeft : Tile.topLeft.exit 1 = some 2 ∧ Tile.topLeft.exit 2 = some 1 ∧
    Tile.topLeft.exit 0 = none ∧ Tile.topLeft.exit 3 = none := by
  decide

/-- Value. The strands of a crossing run straight through it. -/
theorem exit_crossing :
    ∀ s, Tile.horizontalOver.exit s = some (s + 2) ∧ Tile.verticalOver.exit s = some (s + 2) := by
  decide

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
private theorem exists_exit_values : ∀ a b c d : Option (Fin 4),
    (a ≠ some 0 ∧ b ≠ some 1 ∧ c ≠ some 2 ∧ d ≠ some 3) →
    ((a = some 1 ↔ b = some 0) ∧ (a = some 2 ↔ c = some 0) ∧ (a = some 3 ↔ d = some 0) ∧
      (b = some 2 ↔ c = some 1) ∧ (b = some 3 ↔ d = some 1) ∧ (c = some 3 ↔ d = some 2)) →
    ∃ t : Tile, t.exit 0 = a ∧ t.exit 1 = b ∧ t.exit 2 = c ∧ t.exit 3 = d := by
  decide

/-- Property. Every way to join some of the sides in pairs is drawn by a tile. -/
theorem exists_exit_eq (f : Fin 4 → Option (Fin 4)) (h : ∀ s s', f s = some s' ↔ f s' = some s)
    (h' : ∀ s, f s ≠ some s) : ∃ t : Tile, t.exit = f := by
  obtain ⟨t, h0, h1, h2, h3⟩ := exists_exit_values (f 0) (f 1) (f 2) (f 3)
    ⟨h' _, h' _, h' _, h' _⟩ ⟨h _ _, h _ _, h _ _, h _ _, h _ _, h _ _⟩
  refine ⟨t, funext fun s => ?_⟩
  match s with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

/-- Property. Two different tiles join the same sides only if they are the two crossings. -/
theorem eq_crossings_of_exit_eq : ∀ t t' : Tile, t.exit = t'.exit → t ≠ t' →
    t = .horizontalOver ∧ t' = .verticalOver ∨ t = .verticalOver ∧ t' = .horizontalOver := by
  decide

/-- Value. With the horizontal strand above, the `A`-smoothing joins the left side to the top and
the right side to the bottom. -/
theorem smooth_horizontalOver_false : (Tile.horizontalOver.smooth false).exit 2 = some 1 ∧
    (Tile.horizontalOver.smooth false).exit 0 = some 3 := by
  decide

/-- Property. Switching a crossing exchanges its two smoothings. -/
theorem smooth_verticalOver :
    ∀ b, Tile.verticalOver.smooth b = Tile.horizontalOver.smooth (!b) := by
  decide

/-- Property. Smoothing keeps the connection points of a tile. -/
theorem exit_smooth_eq_none_iff :
    ∀ (t : Tile) (b : Bool) (s : Fin 4), (t.smooth b).exit s = none ↔ t.exit s = none := by
  decide

/-- Degenerate case. Smoothing changes exactly the two tiles with a crossing. -/
theorem smooth_ne_self_iff :
    ∀ (t : Tile) (b : Bool), t.smooth b ≠ t ↔ t = .horizontalOver ∨ t = .verticalOver := by
  decide

end Tiles

section Components

variable {m n : ℕ} [NeZero m] [NeZero n] {M : Toroidal m n}

/-- Non-example. In no mosaic does a strand end between a tile and the next one in its row. -/
theorem tile_right_ne_blank (M : Toroidal m n) (i : ZMod m) (j : ZMod n)
    (h : M.tile i j = .horizontal) : M.tile i (j + 1) ≠ .blank := fun h' => by
  have := M.connected_row i j
  rw [h, h'] at this
  exact absurd this (by decide)

/-- Non-example. In no mosaic does a strand end between a tile and the one below it. -/
theorem tile_below_ne_blank (M : Toroidal m n) (i : ZMod m) (j : ZMod n)
    (h : M.tile i j = .vertical) : M.tile (i + 1) j ≠ .blank := fun h' => by
  have := M.connected_column i j
  rw [h, h'] at this
  exact absurd this (by decide)

/-- Value. Smoothing a crossing changes its tile and no other. -/
theorem smooth_tile (M : Toroidal m n) (i i' : ZMod m) (j j' : ZMod n) (b : Bool) :
    (M.smooth i j b).tile i j = (M.tile i j).smooth b ∧
      (i' ≠ i ∨ j' ≠ j → (M.smooth i j b).tile i' j' = M.tile i' j') :=
  ⟨if_pos ⟨rfl, rfl⟩, fun h => if_neg fun h' => h.elim (· h'.1) (· h'.2)⟩

/-- Property. The two ends of an arc lie on the same component. -/
theorem componentSetoid_of_exit {i : ZMod m} {j : ZMod n} {s s' : Fin 4}
    (h : (M.tile i j).exit s ≠ none) (h' : (M.tile i j).exit s' ≠ none)
    (hs : (M.tile i j).exit s = some s') :
    M.componentSetoid ⟨(i, j, s), h⟩ ⟨(i, j, s'), h'⟩ :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl, hs⟩)

/-- Property. An arc that leaves a tile on the right continues in the next column. -/
theorem componentSetoid_right {i : ZMod m} {j : ZMod n} (h : (M.tile i j).exit 0 ≠ none)
    (h' : (M.tile i (j + 1)).exit 2 ≠ none) :
    M.componentSetoid ⟨(i, j, 0), h⟩ ⟨(i, j + 1, 2), h'⟩ :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

/-- Property. An arc that leaves a tile at the bottom continues in the next row. -/
theorem componentSetoid_bottom {i : ZMod m} {j : ZMod n} (h : (M.tile i j).exit 3 ≠ none)
    (h' : (M.tile (i + 1) j).exit 1 ≠ none) :
    M.componentSetoid ⟨(i, j, 3), h⟩ ⟨(i + 1, j, 1), h'⟩ :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Property. A colouring of the connection points that is constant along arcs and agrees on
shared points is constant on components. -/
theorem eq_of_componentSetoid {α : Type*} (f : ZMod m → ZMod n → Fin 4 → α)
    (arc : ∀ i j s s', (M.tile i j).exit s = some s' → f i j s = f i j s')
    (row : ∀ i j, (M.tile i j).exit 0 ≠ none → f i j 0 = f i (j + 1) 2)
    (column : ∀ i j, (M.tile i j).exit 3 ≠ none → f i j 3 = f (i + 1) j 1)
    {p q : M.ConnectionPoint} (h : M.componentSetoid p q) :
    f p.1.1 p.1.2.1 p.1.2.2 = f q.1.1 q.1.2.1 q.1.2.2 := by
  induction h with
  | rel p q h =>
    obtain ⟨⟨i, j, s⟩, hp⟩ := p
    obtain ⟨⟨i', j', s'⟩, hq⟩ := q
    obtain ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact arc _ _ _ _ h
    · exact row _ _ hp
    · exact column _ _ hp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Property. To count the components it suffices to colour the connection points, compatibly with
arcs and shared points, so that each colour has a point that lies on the same component as all
others of this colour. -/
theorem numComponents_eq_card {α : Type*} (f : ZMod m → ZMod n → Fin 4 → α)
    (arc : ∀ i j s s', (M.tile i j).exit s = some s' → f i j s = f i j s')
    (row : ∀ i j, (M.tile i j).exit 0 ≠ none → f i j 0 = f i (j + 1) 2)
    (column : ∀ i j, (M.tile i j).exit 3 ≠ none → f i j 3 = f (i + 1) j 1)
    (rep : α → M.ConnectionPoint) (f_rep : ∀ a, f (rep a).1.1 (rep a).1.2.1 (rep a).1.2.2 = a)
    (rep_f : ∀ p, M.componentSetoid (rep (f p.1.1 p.1.2.1 p.1.2.2)) p) :
    M.numComponents = Nat.card α :=
  Nat.card_congr (α := M.Component)
    { toFun := Quotient.lift (fun p : M.ConnectionPoint => f p.1.1 p.1.2.1 p.1.2.2)
        fun _ _ => eq_of_componentSetoid f arc row column
      invFun a := Quotient.mk M.componentSetoid (rep a)
      left_inv := by
        rintro ⟨p⟩
        exact Quotient.sound (s := M.componentSetoid) (rep_f p)
      right_inv := f_rep }

/-- Property. A mosaic has finitely many components. -/
theorem finite_component (M : Toroidal m n) : Finite M.Component :=
  have : Finite M.ConnectionPoint := Subtype.finite
  inferInstanceAs (Finite (Quotient M.componentSetoid))

/-- Degenerate case. A mosaic has no component exactly if all its tiles are blank. -/
theorem isEmpty_component_iff (M : Toroidal m n) :
    IsEmpty M.Component ↔ ∀ i j, M.tile i j = .blank := by
  refine ⟨fun h i j => ?_, fun h => ⟨?_⟩⟩
  · have none (s : Fin 4) : (M.tile i j).exit s = none := by
      by_contra hs
      exact h.false (Quotient.mk M.componentSetoid ⟨(i, j, s), hs⟩)
    revert none
    generalize M.tile i j = t
    cases t <;> decide
  · rintro ⟨⟨⟨i, j, s⟩, hs⟩⟩
    have blank : ∀ s, Tile.blank.exit s = none := by decide
    exact hs ((congrArg (fun t : Tile => t.exit s) (h i j)).trans (blank s))

end Components

section Grid

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Every tile is a crossing, where `up` tells whether the vertical strand is above. -/
def grid (up : ZMod m → ZMod n → Bool) : Toroidal m n where
  tile i j := if up i j then .verticalOver else .horizontalOver
  connected_row i j := by cases up i j <;> cases up i (j + 1) <;> decide
  connected_column i j := by cases up i j <;> cases up (i + 1) j <;> decide

theorem exit_grid (up : ZMod m → ZMod n → Bool) (i : ZMod m) (j : ZMod n) (s : Fin 4) :
    ((grid up).tile i j).exit s = some (s + 2) := by
  change (if up i j then Tile.verticalOver else Tile.horizontalOver).exit s = _
  split_ifs
  · exact (exit_crossing s).2
  · exact (exit_crossing s).1

/-- Value. If every tile is a crossing, then the link has a component for each row and one for each
column, whichever strand is above at each crossing. -/
theorem numComponents_grid (up : ZMod m → ZMod n → Bool) : (grid up).numComponents = m + n := by
  have port (i j s) : ((grid up).tile i j).exit s ≠ none := by
    rw [exit_grid]
    exact Option.some_ne_none _
  let c (i j s) : (grid up).Component := Quotient.mk _ ⟨(i, j, s), port i j s⟩
  have right (i j) : c i j 0 = c i j 2 :=
    Quotient.sound (s := componentSetoid _) (componentSetoid_of_exit _ _ (exit_grid ..))
  have left (i j) : c i (j + 1) 2 = c i j 2 :=
    (Quotient.sound (s := componentSetoid _) (componentSetoid_right _ _)).symm.trans (right i j)
  have bottom (i j) : c i j 3 = c i j 1 :=
    Quotient.sound (s := componentSetoid _) (componentSetoid_of_exit _ _ (exit_grid ..))
  have top (i j) : c (i + 1) j 1 = c i j 1 :=
    (Quotient.sound (s := componentSetoid _) (componentSetoid_bottom _ _)).symm.trans (bottom i j)
  have row (i j) : c i 0 2 = c i j 2 := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective j
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, left, ih]
  have column (i j) : c 0 j 1 = c i j 1 := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, top, ih]
  rw [numComponents_eq_card (α := ZMod m ⊕ ZMod n)
    (fun i j s => if s = 0 ∨ s = 2 then .inl i else .inr j)]
  · rw [Nat.card_sum, Nat.card_zmod, Nat.card_zmod]
  · intro i j s s' h
    rw [exit_grid, Option.some_inj] at h
    subst h
    have : (s + 2 = 0 ∨ s + 2 = 2) ↔ (s = 0 ∨ s = 2) := by
      revert s
      decide
    simp only [this]
  · simp
  · simp
  · exact Sum.elim (fun i => ⟨(i, 0, 2), port _ _ _⟩) fun j => ⟨(0, j, 1), port _ _ _⟩
  · rintro (i | j) <;> rfl
  · rintro ⟨⟨i, j, s⟩, h⟩
    apply Quotient.exact (s := componentSetoid _)
    match s with
    | 0 => exact (row i j).trans (right i j).symm
    | 1 => exact column i j
    | 2 => exact row i j
    | 3 => exact (column i j).trans (bottom i j).symm

/-- Value. A single crossing on the torus draws two curves, one from left to right and one from top
to bottom. -/
theorem numComponents_crossing (M : Toroidal 1 1) (h : M.tile 0 0 = .horizontalOver) :
    M.numComponents = 2 := by
  have : M = grid fun _ _ => false := by
    obtain ⟨t, _, _⟩ := M
    obtain rfl : t = fun _ _ => .horizontalOver :=
      funext fun i => funext fun j => by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact h
    rfl
  rw [this, numComponents_grid]

end Grid

section Traversal

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The point at which a strand that enters a tile at a given side enters the next tile. -/
def next (M : Toroidal m n) (p : ZMod m × ZMod n × Fin 4) : ZMod m × ZMod n × Fin 4 :=
  match (M.tile p.1 p.2.1).exit p.2.2 with
  | none => p
  | some 0 => (p.1, p.2.1 + 1, 2)
  | some 1 => (p.1 - 1, p.2.1, 3)
  | some 2 => (p.1, p.2.1 - 1, 0)
  | some 3 => (p.1 + 1, p.2.1, 1)

/-- Property. A strand stays on its component when it enters the next tile. -/
theorem componentSetoid_next (M : Toroidal m n) (p : M.ConnectionPoint) :
    ∃ h, M.componentSetoid p ⟨next M p.1, h⟩ := by
  obtain ⟨⟨i, j, s⟩, h⟩ := p
  obtain ⟨s', hs⟩ := Option.ne_none_iff_exists'.1 h
  have h' : (M.tile i j).exit s' ≠ none := by
    rw [(exit_eq_some_comm _ _ _).1 hs]
    exact Option.some_ne_none s
  have arc := componentSetoid_of_exit h h' hs
  simp only [next, hs]
  match s' with
  | 0 => exact ⟨(M.connected_row i j).not.1 h', Setoid.trans' _ arc (componentSetoid_right _ _)⟩
  | 1 =>
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
    simp only [add_sub_cancel_right]
    exact ⟨(M.connected_column i j).not.2 h',
      Setoid.trans' _ arc (Setoid.symm' _ (componentSetoid_bottom _ _))⟩
  | 2 =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
    simp only [add_sub_cancel_right]
    exact ⟨(M.connected_row i j).not.2 h',
      Setoid.trans' _ arc (Setoid.symm' _ (componentSetoid_right _ _))⟩
  | 3 => exact ⟨(M.connected_column i j).not.1 h', Setoid.trans' _ arc (componentSetoid_bottom _ _)⟩

/-- Property. If one strand passes through every arc, then the link is a knot. -/
theorem numComponents_eq_one (M : Toroidal m n) (p : M.ConnectionPoint)
    (h : ∀ i j s, (M.tile i j).exit s ≠ none → ∃ k : ℕ, (next M)^[k] p.1 = (i, j, s) ∨
      ∃ s', (next M)^[k] p.1 = (i, j, s') ∧ (M.tile i j).exit s = some s') :
    M.numComponents = 1 := by
  have iter (k : ℕ) : ∃ h, M.componentSetoid p ⟨(next M)^[k] p.1, h⟩ := by
    induction k with
    | zero => exact ⟨p.2, M.componentSetoid.refl p⟩
    | succ k ih =>
      obtain ⟨h, ih⟩ := ih
      obtain ⟨h', ih'⟩ := componentSetoid_next M ⟨_, h⟩
      rw [Function.iterate_succ_apply']
      exact ⟨h', Setoid.trans' _ ih ih'⟩
  refine (numComponents_eq_card (α := Unit) (fun _ _ _ => ()) (by simp) (by simp) (by simp)
    (fun _ => p) (by simp) ?_).trans Nat.card_unique
  rintro ⟨⟨i, j, s⟩, hp⟩
  obtain ⟨k, hk | ⟨s', hk, hs⟩⟩ := h i j s hp
  · obtain ⟨h, ih⟩ := iter k
    simpa only [hk] using ih
  · obtain ⟨h, ih⟩ := iter k
    simp only [hk] at ih h
    exact Setoid.trans' _ ih (Setoid.symm' _ (componentSetoid_of_exit hp h hs))

end Traversal

/-- Value. With a single tile, a crossing, the link has two components, and each smoothing joins
them. -/
theorem numComponents_smooth (b : Bool) :
    (grid (m := 1) (n := 1) fun _ _ => false).numComponents = 2 ∧
      ((grid (m := 1) (n := 1) fun _ _ => false).smooth 0 0 b).numComponents = 1 := by
  refine ⟨numComponents_grid _, numComponents_eq_one _ ⟨(0, 0, 2), ?_⟩ fun i j s _ => ?_⟩
  · cases b <;> decide
  · have : ∃ k : Fin 4, (next ((grid fun _ _ => false).smooth 0 0 b))^[k] (0, 0, 2) = (i, j, s) ∨
        ∃ s', (next ((grid fun _ _ => false).smooth 0 0 b))^[k] (0, 0, 2) = (i, j, s') ∧
          (((grid fun _ _ => false).smooth 0 0 b).tile i j).exit s = some s' := by
      revert i j s
      cases b <;> decide
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk⟩

/-- Example. A small circle around a common corner of four tiles, in a mosaic with three rows and
three columns. -/
theorem exists_circle : ∃ M : Toroidal 3 3, M.numComponents = 1 ∧
    M.tile = ![![.bottomRight, .leftBottom, .blank], ![.rightTop, .topLeft, .blank],
      ![.blank, .blank, .blank]] := by
  let M : Toroidal 3 3 :=
    { tile := ![![.bottomRight, .leftBottom, .blank], ![.rightTop, .topLeft, .blank],
        ![.blank, .blank, .blank]]
      connected_row := by decide
      connected_column := by decide }
  refine ⟨M, numComponents_eq_one M ⟨(0, 0, 3), by decide⟩ fun i j s h => ?_, rfl⟩
  have : ∀ i j s, (M.tile i j).exit s ≠ none → ∃ k : Fin 4, (next M)^[k] (0, 0, 3) = (i, j, s) ∨
      ∃ s', (next M)^[k] (0, 0, 3) = (i, j, s') ∧ (M.tile i j).exit s = some s' := by decide
  obtain ⟨k, hk⟩ := this i j s h
  exact ⟨k, hk⟩

/-- The right-handed trefoil knot as a mosaic with four rows and four columns. -/
def trefoil : Toroidal 4 4 where
  tile := ![![.blank, .bottomRight, .leftBottom, .blank],
    ![.bottomRight, .horizontalOver, .verticalOver, .leftBottom],
    ![.rightTop, .leftBottomRightTop, .horizontalOver, .topLeft],
    ![.blank, .rightTop, .topLeft, .blank]]
  connected_row := by decide
  connected_column := by decide

/-- Example. The trefoil is a knot. -/
theorem numComponents_trefoil : trefoil.numComponents = 1 :=
  numComponents_eq_one _ ⟨(1, 1, 2), by decide⟩ fun i j s h => by
    have : ∀ i j s, (trefoil.tile i j).exit s ≠ none → ∃ k : Fin 16,
        (next trefoil)^[k] (1, 1, 2) = (i, j, s) ∨
          ∃ s', (next trefoil)^[k] (1, 1, 2) = (i, j, s') ∧
            (trefoil.tile i j).exit s = some s' := by decide
    obtain ⟨k, hk⟩ := this i j s h
    exact ⟨k, hk⟩

end Published2.Mosaic.ToroidalSanity
