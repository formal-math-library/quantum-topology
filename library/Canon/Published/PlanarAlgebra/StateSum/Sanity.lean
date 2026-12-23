/-
Tests for state sums over labelled planar tangles.
-/
import Canon.Lemmas.Links.PlanarAlgebra.StateSum
import Canon.Published.PlanarAlgebra.StateSum

/-!
# Tests for state sums over labelled planar tangles

* A closed loop counts the indices, a zigzag is the identity, and a cup above a cap joins the two
  indices at the top and the two at the bottom.
* A box has its own tensor, also beside other strings, and a box on a closed string has the trace of
  its tensor.
* With the tensor that leads each index straight through a crossing, the state sum of a system of
  closed curves counts the ways to give its components indices: with two indices, two for the
  figure eight and four for two circles that meet in two points.
* The state sum does not change under isotopy moves, and it takes stacked tangles to products of
  matrices.
-/

namespace Published.PlanarAlgebra

namespace StateSumSanity

open PlanarAlgebraB

/-- Value. A closed loop counts the indices. -/
theorem stateSum_loop : stateSum (L := fun _ => Empty) (I := Fin 3) (K := ℤ) (fun _ l => l.elim)
    [Slice.cap 0, Slice.cup 0] [] [] = 3 := by
  decide

/-- Value. The two zigzags are the identity. -/
theorem stateSum_zigzag (a b : Fin 2) :
    stateSum (L := fun _ => Empty) (K := ℤ) (fun _ l => l.elim)
        [Slice.cap 0, Slice.cup 1] [a] [b] = (if a = b then 1 else 0) ∧
      stateSum (L := fun _ => Empty) (K := ℤ) (fun _ l => l.elim)
        [Slice.cap 1, Slice.cup 0] [a] [b] = if a = b then 1 else 0 := by
  decide +revert

/-- Value. A cup above a cap joins the two indices at the top and the two at the bottom. -/
theorem stateSum_cup_cap (a b c d : Fin 2) :
    stateSum (L := fun _ => Empty) (K := ℤ) (fun _ l => l.elim)
      [Slice.cup 0, Slice.cap 0] [a, b] [c, d] = if a = b ∧ c = d then 1 else 0 := by
  decide +revert

/-- Value. The entry of a box on two strings is that of its tensor at the two indices above and the
two below, each time read from the left. -/
theorem stateSum_box_entry (A : ∀ k, Unit → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℤ)
    (a b c d : Fin 2) :
    stateSum (L := fun _ => Unit) A [Slice.box (k := 2) 0 ()] [a, b] [c, d] =
      A 2 () ![a, b] ![c, d] := by
  simpa using stateSum_box (L := fun _ => Unit) A () ![a, b] ![c, d]

/-- Value. A closed string with one box has the trace of the tensor of the box. -/
theorem stateSum_closed_box (A : ∀ k, Unit → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℤ) :
    stateSum (L := fun _ => Unit) A [Slice.cap 0, Slice.box (k := 1) 0 (), Slice.cup 0] [] [] =
      A 1 () ![0] ![0] + A 1 () ![1] ![1] := by
  have h := stateSum_closeRight (L := fun _ => Unit) (s := false) A (a := 0) (b := 0)
    (w := [Slice.box (k := 1) 0 ()]) (by decide) (r := []) rfl []
  have h' (a : Fin 2) : stateSum (L := fun _ => Unit) A [Slice.box (k := 1) 0 ()] [a] [a] =
      A 1 () ![a] ![a] := by simpa using stateSum_box (L := fun _ => Unit) A () ![a] ![a]
  refine h.trans ?_
  simp [Fin.sum_univ_two, h']

/-- Value. A box on the second and third of three strings whose tensor allows the indices with the
same sum above and below: the first index stays and the sum of the others is preserved. -/
theorem stateSum_box_right (a b c a' b' c' : Fin 2) :
    stateSum (L := fun _ => Unit) (K := ℤ)
      (fun _ _ x y => if ∑ i, (x i).val = ∑ i, (y i).val then 1 else 0)
      [Slice.box (k := 2) 1 ()] [a, b, c] [a', b', c'] =
        if a = a' ∧ b.val + c.val = b'.val + c'.val then 1 else 0 := by
  decide +revert

/-- Example. The figure eight, a closed curve with one double point, through which the indices go
straight, has one component, which gets one of two indices. -/
theorem stateSum_eight : stateSum (L := fun _ => Unit) (I := Fin 2) (K := ℤ)
    (fun _ _ x y => if ∀ i, x i = y i.rev then 1 else 0)
    [Slice.cap 0, Slice.cap 1, Slice.box (k := 2) 0 (), Slice.cup 1, Slice.cup 0] [] [] = 2 := by
  decide

/-- Example. Two circles that meet in two points have two components, which get one of two indices
each. -/
theorem stateSum_two_circles : stateSum (L := fun _ => Unit) (I := Fin 2) (K := ℤ)
    (fun _ _ x y => if ∀ i, x i = y i.rev then 1 else 0)
    [Slice.cap 0, Slice.cap 1, Slice.box (k := 2) 0 (), Slice.box (k := 2) 0 (), Slice.cup 1,
      Slice.cup 0] [] [] = 4 := by
  decide

section General

universe u v w

variable {L : ℕ → Type u} {I : Type v} {K : Type w} [DecidableEq I] [CommRing K] [Fintype I]
  (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {a b c : ℕ}

/-- Value. A box of any size has the entries of its tensor. -/
theorem stateSum_box_ofFn {k : ℕ} (l : L k) (x y : Fin k → I) :
    stateSum A [Slice.box 0 l] (List.ofFn x) (List.ofFn y) = A k l x y :=
  stateSum_box A l x y

/-- Property. Lists of slices that differ by an isotopy move have the same state sum. -/
theorem stateSum_isotopy {w w' : List (Slice L)} (h : Step (fun _ => True) w w')
    (hw : Valid s a w b) (x : Fin a → I) (y : Fin b → I) :
    stateSum A w (List.ofFn x) (List.ofFn y) = stateSum A w' (List.ofFn x) (List.ofFn y) :=
  stateSum_eq_of_step A h hw (by simp) _

/-- Property. The state sum of two tangles, one above the other, is the sum over the indices
between them of the products of their state sums. -/
theorem stateSum_stack {w w' : List (Slice L)} (hw : Valid s a w b) (x : Fin a → I)
    (z : Fin c → I) : stateSum A (w ++ w') (List.ofFn x) (List.ofFn z) =
      ∑ y : Fin b → I, stateSum A w (List.ofFn x) (List.ofFn y) *
        stateSum A w' (List.ofFn y) (List.ofFn z) :=
  stateSum_append A hw w' (by simp) _

end General

end StateSumSanity

end Published.PlanarAlgebra
