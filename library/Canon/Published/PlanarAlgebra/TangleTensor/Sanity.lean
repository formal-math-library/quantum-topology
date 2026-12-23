/-
Tests for the tensor of a labelled planar tangle.
-/
import Canon.Lemmas.Links.PlanarAlgebra.TangleTensor
import Canon.Published.PlanarAlgebra.TangleTensor
import Mathlib

/-!
# Tests for the tensor of a labelled planar tangle

* The tensor of a tangle is the state sum of any list of slices for it; a box has the tensor of its
  label and straight strings have the identity matrix.
* Stacking tangles multiplies their matrices, and closing the last string sums over a common last
  index; so a closed loop counts the indices, and the closure of a box on one string is the trace of
  its tensor.
* The generator `E` of two strings joins the two indices at the top and the two at the bottom.
* The presenting map takes a tangle to its tensor and is linear in the combination of tangles.
-/

namespace Published.PlanarAlgebra

namespace TangleTensorSanity

open PlanarAlgebraB

universe u v w

section General

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]
  (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {a b c k : ℕ}

/-- Property. The tensor of a tangle is the state sum of any list of slices for it. -/
theorem tangleTensor_word (w : List (Slice L)) (hw : Valid s a w b) (x : Fin a → I)
    (y : Fin b → I) : tangleTensor A (TangleB.ofWord w hw) x y =
      stateSum A w (List.ofFn x) (List.ofFn y) :=
  rfl

/-- Value. A box of any size has the tensor of its label. -/
theorem tangleTensor_singleBox (l : L k) : tangleTensor A (TangleB.box l) = A k l :=
  tangleTensor_box A l

/-- Value. Straight strings have the identity matrix. -/
theorem tangleTensor_one : tangleTensor A (1 : TangleB L s k k) = 1 := by
  ext x y
  exact if_congr List.ofFn_inj rfl rfl

/-- Property. Stacking tangles multiplies their matrices. -/
theorem tangleTensor_comp (T : TangleB L s a b) (S : TangleB L s b c) :
    tangleTensor A (T.comp S) = tangleTensor A T * tangleTensor A S := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := S
  ext x y
  exact stateSum_append A hw w' (by simp) _

/-- Property. Closing the last string around the right sums over a common last index. -/
theorem tangleTensor_close (T : TangleB L s (a + 1) (b + 1)) (x : Fin a → I) (y : Fin b → I) :
    tangleTensor A T.closeRight x y = ∑ i : I, tangleTensor A T (Fin.snoc x i : Fin (a + 1) → I)
      (Fin.snoc y i : Fin (b + 1) → I) :=
  tangleTensor_closeRight A T x y

/-- Value. A closed loop counts the indices. -/
theorem tangleTensor_loop (x y : Fin 0 → I) :
    tangleTensor A (TangleB.closeRight (1 : TangleB L s 1 1)) x y = Fintype.card I := by
  obtain rfl := Subsingleton.elim x y
  refine (tangleTensor_closeRight A _ x x).trans ?_
  simp only [tangleTensor_one, Matrix.one_apply_eq]
  simp

/-- Property. The closure of a tangle around the right is the trace of its matrix. -/
theorem tangleTensor_closure (T : TangleB L s k k) (x y : Fin 0 → I) :
    tangleTensor A (TangleB.closure k T) x y = Matrix.trace (tangleTensor A T) := by
  induction k with
  | zero =>
    obtain rfl := Subsingleton.elim x y
    simp [Matrix.trace, TangleB.closure, Unique.uniq _ x]
  | succ k ih =>
    rw [TangleB.closure, ih, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, tangleTensor_closeRight]
    rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type_right]
    rfl

/-- Property. The presenting map is the linear extension of the tensor of a tangle. -/
theorem tensorHom_apply (x : MonoidAlgebra K (TangleB L false k k)) :
    tensorHom A k x = x.coeff.sum fun T c => c • tangleTensor A T := by
  rw [tensorHom, MonoidAlgebra.lift_apply]
  rfl

end General

/-- Value. A box on two strings has the tensor of its label, with the indices at the upper and at
the lower end points read from the left. -/
theorem tangleTensor_label (A : ∀ k, Unit → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℤ) :
    tangleTensor (L := fun _ => Unit) A (TangleB.box (k := 2) ()) = A 2 () :=
  tangleTensor_box (L := fun _ => Unit) A ()

/-- Value. The presenting map takes a box to the tensor of its label. -/
theorem tensorHom_label (A : ∀ k, Unit → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℤ) :
    tensorHom (L := fun _ => Unit) A 2 (MonoidAlgebra.of ℤ _ (TangleB.box (k := 2) ())) = A 2 () :=
  (tensorHom_of (L := fun _ => Unit) A _).trans (tangleTensor_label A)

/-- Value. The generator of two strings joins the indices at the top and those at the bottom. -/
theorem tangleTensor_jonesE (a b c d : Fin 2) :
    tangleTensor (L := fun _ => Empty) (K := ℤ) (fun _ l => l.elim)
      (TangleB.jonesE (s := false) 2 1) ![a, b] ![c, d] = if a = b ∧ c = d then 1 else 0 := by
  decide +revert

end TangleTensorSanity

end Published.PlanarAlgebra
