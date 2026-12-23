/-
Tests for labelled annular tangles.
-/
import Canon.PlanarAlgebra.LabelledAnnularTangle
import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.EmptyTangle

/-!
# Tests for labelled annular tangles

The tests check `PlanarAlgebraB.LabelledAnnularTangle L j k` against the annular tangles of the
source.

* The annular tangles of the source: the inner box alone, which surrounds a tangle by nothing;
  the one that closes the last string; the one that closes all the strings, as for the trace;
  the source's annular tangle with two marked points on each edge of the inner box, one on each
  edge of the outer box, and a labelled box.
* Annular tangles are put into annular tangles; a tangle surrounded by an annular tangle is
  drawn by putting its slices in the place of the inner box.
* What is not an annular tangle: a picture with two inner boxes, or with none, and an inner
  box with a negatively oriented region on its left; a string leads to an inner box that has
  marked points, so that surrounding never gives the empty network.
* The labelling: without labels there are no boxes, so that surrounding a tangle of strings and
  closed loops gives such a tangle again.
-/

namespace PlanarAlgebraB

namespace LabelledAnnularTangleSanity

universe u

variable {L : ℕ → Type u}

/-! ### Labelled annular tangles -/

/-- There is an annular tangle whose inner box has one marked point on each edge and whose
outer box has none: the inner box with its string closed around it. -/
theorem annular_nonempty_one_zero :
    Nonempty (LabelledAnnularTangle (fun _ => PEmpty.{1}) 1 0) :=
  ⟨AnnularTangle.ofWord [Slice.cap 0, (0, Sum.inr ⟨1, none⟩), Slice.cup 0]
    ⟨⟨Nat.le_refl 0, ⟨Nat.le_succ 1, rfl⟩, Nat.le_refl 2, rfl⟩, rfl⟩⟩

/-- The inner box alone is an annular tangle, and surrounding by it changes nothing. -/
theorem annular_exists_act_eq_self (k : ℕ) :
    ∃ A : LabelledAnnularTangle L k k, ∀ X : LabelledTangle L k, A.act X = X :=
  AnnularTangle.exists_act_eq_self k

/-- The source's annular tangles that lead from `k + 1` to `k`: the one that closes the last
string around the right. -/
theorem annular_exists_act_eq_closeRight (k : ℕ) :
    ∃ A : LabelledAnnularTangle L (k + 1) k, ∀ X : LabelledTangle L (k + 1),
      A.act X = TangleB.closeRight X :=
  AnnularTangle.exists_act_eq_closeRight k

/-- The source's annular tangle of the trace, without marked points on the outer box: it closes
all the strings around the right. -/
theorem annular_exists_act_eq_closure (k : ℕ) :
    ∃ A : LabelledAnnularTangle L k 0, ∀ X : LabelledTangle L k,
      A.act X = TangleB.closure k X := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul (1 : LabelledTangle L k)
  exact ⟨A, fun X => by rw [hA, mul_one]⟩

/-- Annular tangles are put into annular tangles. -/
theorem annular_exists_comp {i j k : ℕ} (A : LabelledAnnularTangle L j k)
    (B : LabelledAnnularTangle L i j) :
    ∃ C : LabelledAnnularTangle L i k, ∀ X : LabelledTangle L i, C.act X = A.act (B.act X) :=
  AnnularTangle.exists_comp A B

/-- A tangle surrounded by an annular tangle is drawn by putting its slices in the place of
the inner box. -/
theorem annular_act_ofWord {j k : ℕ} (w : List (Slice (Holed L)))
    (h : Valid false k w k ∧ holes w = [j]) (t : List (Slice L))
    (ht : Valid false j t j) (h' : Valid false k (fill t w) k)
    (A : LabelledAnnularTangle L j k) (hA : A = AnnularTangle.ofWord w h) :
    A.act (TangleB.ofWord t ht) = TangleB.ofWord (fill t w) h' := by
  subst hA
  rfl

/-- The labels of the source's example of an annular tangle: one label `Q` for the boxes of size
two, and no label for the other sizes. -/
def QTwo : ℕ → Type
  | 2 => Unit
  | _ => Empty

/-- The slices of the source's example of an annular tangle: below a cap, the inner box above
the box labelled `Q`, both on the first two strings, and a cup. -/
def qWord : List (Slice (Holed QTwo)) :=
  [Slice.cap 1, (0, Sum.inr ⟨2, none⟩), Slice.box 0 (k := 2) (some ()), Slice.cup 1]

/-- The source's example of an annular tangle with two marked points on each edge of its inner
box, one on each edge of its outer box and a box labelled `Q`.  Surrounding the two straight
strings by it gives the tangle with the labelled box alone between the cap and the cup. -/
theorem annular_example :
    ∃ A : LabelledAnnularTangle QTwo 2 1,
      (∃ h : Valid false 1 qWord 1 ∧ holes qWord = [2], A = AnnularTangle.ofWord qWord h) ∧
      ∃ h' : Valid false 1 [Slice.cap 1, Slice.box (L := QTwo) (k := 2) 0 (), Slice.cup 1] 1,
        A.act 1 = TangleB.ofWord _ h' :=
  ⟨AnnularTangle.ofWord qWord
      ⟨⟨Nat.le_refl 1, ⟨Nat.le_succ 2, rfl⟩, ⟨Nat.le_succ 2, rfl⟩, Nat.le_refl 3, rfl⟩, rfl⟩,
    ⟨_, rfl⟩, ⟨Nat.le_refl 1, ⟨Nat.le_succ 2, rfl⟩, Nat.le_refl 3, rfl⟩, rfl⟩

/-- A picture with two inner boxes is not an annular tangle. -/
theorem annular_holes_two {j k : ℕ} (A : LabelledAnnularTangle L j k)
    (w : List (Slice (Holed L)))
    (hw : w = [(0, Sum.inr ⟨1, none⟩), (0, Sum.inr ⟨1, none⟩)]) :
    ¬ ∃ h : Valid false k w k ∧ holes w = [j], A = AnnularTangle.ofWord w h := by
  rintro ⟨h, -⟩
  have h2 := h.2
  rw [hw] at h2
  exact absurd (congrArg List.length h2) (Nat.succ_ne_succ_iff.2 (Nat.succ_ne_zero 0))

/-- A picture without inner box is not an annular tangle: the tangles are not annular
tangles. -/
theorem annular_holes_map_unholed {j k : ℕ} (A : LabelledAnnularTangle L j k)
    (w : List (Slice L)) :
    ¬ ∃ h : Valid false k (w.map Slice.unholed) k ∧ holes (w.map Slice.unholed) = [j],
      A = AnnularTangle.ofWord _ h := by
  rintro ⟨h, -⟩
  have h2 := h.2
  rw [holes_map_unholed] at h2
  exact (List.cons_ne_nil j []).symm h2

/-- The region on the left of the inner box is positively oriented: the inner box cannot be on
the right of the string of a `1`-tangle. -/
theorem annular_not_valid_hole_one (A : LabelledAnnularTangle L 0 1)
    (w : List (Slice (Holed L))) (hw : w = [(1, Sum.inr ⟨0, none⟩)]) :
    ¬ ∃ h : Valid false 1 w 1 ∧ holes w = [0], A = AnnularTangle.ofWord w h := by
  rintro ⟨h, -⟩
  have h1 := h.1
  rw [hw] at h1
  exact absurd h1.1.2 (by decide)

/-- A string leads to an inner box that has marked points: surrounding by an annular tangle
without marked points on its outer box never gives the empty network. -/
theorem annular_act_ne_one {j : ℕ} (hj : j ≠ 0) (A : LabelledAnnularTangle L j 0)
    (X : LabelledTangle L j) : A.act X ≠ 1 :=
  AnnularTangle.act_ne_one hj A X

/-- Without labels there are no boxes: a tangle without labels that is surrounded by an annular
tangle without labels has none. -/
theorem annular_labels_pempty :
    ∀ (j k : ℕ) (A : LabelledAnnularTangle (fun _ => PEmpty.{1}) j k), (A.act 1).labels = 0 :=
  fun _ _ _ => Multiset.eq_zero_of_forall_notMem fun x _ => x.2.elim

end LabelledAnnularTangleSanity

end PlanarAlgebraB
