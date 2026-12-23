/-
Tests for the sets of labelled planar tangles.
-/
import Canon.PlanarAlgebra.LabelledTangles
import Canon.PlanarAlgebra.Operations
import Canon.PlanarAlgebra.Tangle.Sanity
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Mathlib.Data.Matrix.Basis

/-!
# Tests for the sets `T_k(L)`

The tests check `PlanarAlgebraB.LabelledTangle L k` against what the set `T_k(L)` of the source
is.

* The labels: without labels there are no boxes, so that every tangle is made of strings and closed
  loops, as in the source's Temperley–Lieb example; a box of a size that has labels carries exactly
  one.
* The boxes: a box is not the identity tangle, boxes with different labels are different
  tangles, and so are the two ways of stacking two boxes with different labels; the source's
  example with the two labels `x` and `y` for the boxes of size one.
* Isotopy: the zigzag is the straight string, a box is itself after a full turn and, as the
  source remarks, it is not itself turned upside down; the isotopies fix the end points.
* The region at the far left is positively oriented: a box can be put on the string of a
  `1`-tangle with nothing on its left, and not on the right of the string.
* Level zero: networks are stacked in any order, and there is no tangle between a row of one
  end point and a row of none, so that the `k` of `T_k(L)` counts the end points of each of
  the two rows.
-/

namespace PlanarAlgebraB

namespace LabelledTangleSanity

universe u

variable {L : ℕ → Type u}

/-! ### Labels -/

/-- Without labels there are no boxes. -/
theorem labels_pempty :
    ∀ (k : ℕ) (T : LabelledTangle (fun _ => PEmpty.{1}) k), TangleB.labels T = 0 :=
  fun _ _ => Multiset.eq_zero_of_forall_notMem fun x _ => x.2.elim

/-- A size without labels has no boxes, whatever the labels of the other sizes are. -/
theorem fst_ne_of_isEmpty {j k : ℕ} [IsEmpty (L j)] (T : LabelledTangle L k) :
    ∀ x ∈ TangleB.labels T, x.1 ≠ j := by
  rintro ⟨i, x⟩ - rfl
  exact isEmptyElim x

/-- Without labels every tangle is drawn by cups and caps alone, as in the source's
Temperley–Lieb example. -/
theorem exists_ofWord_pempty {k : ℕ} (T : LabelledTangle (fun _ => PEmpty.{1}) k) :
    ∃ w h, T = TangleB.ofWord w h ∧ ∀ g ∈ w, ∃ i, g = Slice.cup i ∨ g = Slice.cap i := by
  obtain ⟨w, h, rfl⟩ := TangleSanity.exists_ofWord T
  refine ⟨w, h, rfl, ?_⟩
  rintro ⟨i, (_ | _) | x⟩ -
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩
  · exact x.2.elim

/-- The labels of the boxes of a box. -/
theorem labels_box {k : ℕ} (x : L k) (T : LabelledTangle L k) (hT : T = TangleB.box x) :
    T.labels = {⟨k, x⟩} :=
  hT ▸ rfl

/-! ### Boxes -/

/-- A box is not the identity tangle. -/
theorem box_ne_one {k : ℕ} (x : L k) (T : LabelledTangle L k) (hT : T = TangleB.box x) :
    T ≠ 1 := by
  intro h
  have hl := congrArg TangleB.labels h
  rw [labels_box x T hT] at hl
  exact Multiset.singleton_ne_zero _ hl

/-- Boxes with different labels are different tangles. -/
theorem box_injective {k : ℕ} (x y : L k) (T : LabelledTangle L k) (hx : T = TangleB.box x)
    (hy : T = TangleB.box y) : x = y := by
  have hl := (labels_box x T hx).symm.trans (labels_box y T hy)
  rw [Multiset.singleton_inj] at hl
  exact eq_of_heq (Sigma.mk.inj hl).2

/-- The product of two boxes is one box above the other, as in the multiplication tangle of the
source. -/
theorem box_mul_box {k : ℕ} (x y : L k) (h : Valid false k [Slice.box 0 x, Slice.box 0 y] k)
    (T : LabelledTangle L k) (hT : T = TangleB.box x * TangleB.box y) : T = TangleB.ofWord _ h :=
  hT

/-- The order in which two boxes with different labels are stacked on a string matters. -/
theorem box_mul_box_ne {x y : L 1} (hxy : x ≠ y) :
    (TangleB.box x * TangleB.box y : LabelledTangle L 1) ≠ TangleB.box y * TangleB.box x := by
  classical
  intro h
  let p : Fin 1 → Fin 2 := fun _ => 0
  let q : Fin 1 → Fin 2 := fun _ => 1
  have hpq : p ≠ q := fun e => absurd (congrFun e 0) (by decide)
  let τ : ∀ k, L k → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℤ := fun k b =>
    if (⟨k, b⟩ : Sigma L) = ⟨1, x⟩ then Matrix.single (fun _ => 0) (fun _ => 1) 1
    else Matrix.single (fun _ => 1) (fun _ => 0) 1
  have hx : τ 1 x = Matrix.single p q 1 := if_pos rfl
  have hy : τ 1 y = Matrix.single q p 1 :=
    if_neg fun e => hxy (eq_of_heq (Sigma.mk.inj e).2).symm
  have e := congrArg (Tensor.eval τ) h
  rw [Tensor.eval_mul, Tensor.eval_mul, Tensor.eval_box, Tensor.eval_box, hx, hy,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same] at e
  have e' := congrFun (congrFun e p) p
  rw [Matrix.single_apply_same, Matrix.single_apply_of_row_ne hpq.symm] at e'
  exact absurd e' (by decide)

/-- The labels of the source's example: the two labels `x` and `y`, here `true` and `false`,
for the boxes of size one, and no label for the other sizes. -/
def XY : ℕ → Type
  | 1 => Bool
  | _ => Empty

/-- The source's example: the multiplication tangle with its upper box labelled `x` and its
lower box labelled `y` is a tangle of `T_1(L)`, different from the one with the labels
exchanged. -/
theorem multiplication_example :
    (TangleB.box (L := XY) (k := 1) true * TangleB.box (L := XY) (k := 1) false :
        LabelledTangle XY 1) ≠
      TangleB.box (L := XY) (k := 1) false * TangleB.box (L := XY) (k := 1) true :=
  box_mul_box_ne (L := XY) (x := true) (y := false) (fun e => Bool.noConfusion e)

/-- In the source's example all boxes have size one. -/
theorem size_example (k : ℕ) (T : LabelledTangle XY k) : ∀ x ∈ TangleB.labels T, x.1 = 1 := by
  rintro ⟨i, x⟩ -
  match i, x with
  | 0, x => exact Empty.elim x
  | 1, _ => rfl
  | i + 2, x => exact Empty.elim x

/-- With one label of size one, there is one tangle with a box alone on the string. -/
theorem existsUnique_box_punit :
    ∃! T : LabelledTangle (fun _ => PUnit.{1}) 1,
      ∃ h, T = TangleB.ofWord [Slice.box (k := 1) 0 PUnit.unit] h :=
  ⟨_, ⟨⟨⟨Nat.le_refl 1, rfl⟩, rfl⟩, rfl⟩, fun _ ⟨_, hT⟩ => hT⟩

/-! ### The positively oriented region at the far left -/

/-- A box can be put on the string of a `1`-tangle with nothing on its left: the region at the
far left is positively oriented, as the region on the left of a box must be. -/
theorem exists_valid_box_zero (x : L 1) :
    ∃ (h : Valid false 1 [Slice.box 0 x] 1) (T : LabelledTangle L 1),
      T = TangleB.ofWord _ h ∧ T ≠ 1 :=
  ⟨⟨⟨Nat.le_refl 1, rfl⟩, rfl⟩, _, rfl, box_ne_one x _ rfl⟩

/-- On the right of the string of a `1`-tangle the region is negatively oriented, and a box
cannot be put there. -/
theorem not_valid_box_one (x : L 0) (T : LabelledTangle L 1) :
    ¬ ∃ h : Valid false 1 [Slice.box 1 x] 1, T = TangleB.ofWord _ h :=
  fun ⟨h, _⟩ => absurd h.1.2 (by decide)

/-! ### Isotopy -/

/-- A zigzag is isotopic to the straight string. -/
theorem zigzag (h : Valid false 1 [Slice.cap 0, Slice.cup 1] 1) (T : LabelledTangle L 1)
    (hT : T = TangleB.ofWord [Slice.cap 0, Slice.cup 1] h) : T = 1 :=
  hT.trans (TangleSanity.zigzag_left h)

/-- A box on a string is isotopic to itself after a full turn. -/
theorem full_turn (x : L 1) (h : Valid false 1 [Slice.box 0 x] 1)
    (h' : Valid false 1 [Slice.cap 0, Slice.cap 1, Slice.box 2 x, Slice.cup 2, Slice.cup 1] 1)
    (T : LabelledTangle L 1) (hT : T = TangleB.ofWord [Slice.box 0 x] h) :
    T = TangleB.ofWord [Slice.cap 0, Slice.cap 1, Slice.box 2 x, Slice.cup 2, Slice.cup 1] h' :=
  hT.trans (TangleSanity.full_turn x h h')

/-- As the source remarks, a labelled box turned upside down gives a different labelled
tangle: isotopies fix the boundary, and the first marked point of the box has moved. -/
theorem box_ne_half_turn :
    ∃ T T' : LabelledTangle (fun _ => Unit) 2,
      (∃ h : Valid false 2 [Slice.box (L := fun _ => Unit) (k := 2) 0 ()] 2,
        T = TangleB.ofWord _ h) ∧
      (∃ h' : Valid false 2 [Slice.cap 0, Slice.cap 1,
          Slice.box (L := fun _ => Unit) (k := 2) 2 (), Slice.cup 3, Slice.cup 2] 2,
        T' = TangleB.ofWord _ h') ∧
      T ≠ T' := by
  obtain ⟨h, h', hne⟩ := TangleSanity.box_ne_half_turn
  exact ⟨_, _, ⟨h, rfl⟩, ⟨h', rfl⟩, hne⟩

/-! ### Level zero and the number of end points -/

/-- At level zero the tangles are networks in the plane, and two of them are stacked in any
order. -/
theorem mul_comm_zero (X Y : LabelledTangle L 0) : X * Y = Y * X :=
  TangleB.closure_mul_comm (k := 0) X Y

/-- At level one there is a tangle, the straight string. -/
theorem nonempty_one : Nonempty (LabelledTangle (fun _ => PEmpty.{1}) 1) :=
  ⟨1⟩

/-- There is no tangle between a row of one end point and a row without end points: the
`k`-tangles have `k` end points on each of the two rows, `2k` in all. -/
theorem isEmpty_one_zero : IsEmpty (TangleB L false 1 0) :=
  TangleB.isEmpty_of_mod_two_ne false (by decide)

/-- A cap alone is not a tangle of `T_k(L)`: it has two more end points on its bottom edge than
on its top edge. -/
theorem not_valid_cap (k : ℕ) (T : LabelledTangle L k) :
    ¬ ∃ h : Valid false k [Slice.cap 0] k, T = TangleB.ofWord _ h := by
  rintro ⟨h, -⟩
  have h2 : k + 2 = k := h.2
  omega

end LabelledTangleSanity

end PlanarAlgebraB
