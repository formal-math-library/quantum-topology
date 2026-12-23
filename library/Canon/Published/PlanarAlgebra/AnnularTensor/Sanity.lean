/-
Tests for the action of annular tangles on tensors.
-/
import Canon.Lemmas.Links.PlanarAlgebra.TangleTensor
import Canon.Published.PlanarAlgebra.AnnularTensor
import Mathlib

/-!
# Tests for the action of annular tangles on tensors

* The map of an annular tangle takes the tensor of a tangle to the tensor of the tangle in the hole
  of the annular tangle. When every tensor belongs to a label, it is the only map that does so.
* The hole alone acts as the identity, and a box above and a box below the hole multiply by their
  tensors on both sides.
* Closing the last string of the hole around the right is the partial trace.
-/

namespace Published.PlanarAlgebra

namespace AnnularTensorSanity

open PlanarAlgebraB

universe u v w

section General

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]
  (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {j k : ℕ}

/-- Property. The map of an annular tangle takes the tensor of a tangle to the tensor of the tangle
that is put into the hole of the annular tangle. -/
theorem annularTensor_act (T : AnnularTangle L j k) (S : TangleB L false j j) :
    annularTensor A T (tangleTensor A S) = tangleTensor A (T.act S) :=
  annularTensor_tangleTensor A T S

/-- Property. When every tensor is the tensor of a label, a map that takes the tensor of each tangle
to the tensor of the tangle in the hole is the map of the annular tangle. -/
theorem eq_annularTensor (hA : Function.Surjective (A j)) (T : AnnularTangle L j k)
    (M : Matrix (Fin j → I) (Fin j → I) K → Matrix (Fin k → I) (Fin k → I) K)
    (hM : ∀ S, M (tangleTensor A S) = tangleTensor A (T.act S)) : M = annularTensor A T := by
  ext1 X
  obtain ⟨l, rfl⟩ := hA X
  rw [← tangleTensor_box A l, hM, annularTensor_tangleTensor]

/-- A box of size `k` is a slice of a tangle on `k` strings. -/
theorem valid_box (l : Holed L k) : Valid false k [Slice.box 0 l] k := by
  simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade]

/-- The annular tangle with the box `l` above and the box `l'` below its hole. -/
def between (l l' : L k) : AnnularTangle L k k :=
  AnnularTangle.ofWord [Slice.box 0 (some l), Slice.box 0 none, Slice.box 0 (some l')]
    ⟨by simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade], rfl⟩

/-- Value. A box above and a box below the hole multiply by their tensors on both sides. -/
theorem annularTensor_between (l l' : L k) (X : Matrix (Fin k → I) (Fin k → I) K) :
    annularTensor A (between l l') X = A k l * (X * A k l') := by
  have h (l : Holed L k) (w : List (Slice (Holed L))) (x y : Fin k → I) :
      stateSum (holeTensor A X) (Slice.box 0 l :: w) (List.ofFn x) (List.ofFn y) =
        ∑ z : Fin k → I, holeTensor A X k l x z *
          stateSum (holeTensor A X) w (List.ofFn z) (List.ofFn y) := by
    refine (stateSum_append _ (valid_box l) w List.length_ofFn _).trans ?_
    simp only [stateSum_box]
  ext x y
  refine (h (some l) _ x y).trans (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
  refine (h none _ z y).trans (Finset.sum_congr rfl fun z' _ => ?_)
  rw [stateSum_box, holeTensor_none]
  rfl

/-- The annular tangle that closes the last string of its hole around the right. -/
def closing (k : ℕ) : AnnularTangle L (k + 1) k :=
  AnnularTangle.ofWord [Slice.cap k, Slice.box 0 none, Slice.cup k]
    ⟨⟨le_refl k, ⟨by change 0 + (k + 1) ≤ k + 2; omega, rfl⟩,
      by change k + 2 ≤ k + 2 - (k + 1) + (k + 1); omega,
      by change k + 2 - (k + 1) + (k + 1) - 2 = k; omega⟩, rfl⟩

/-- Value. Closing the last string of the hole around the right is the partial trace. -/
theorem annularTensor_closing (X : Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K)
    (x y : Fin k → I) : annularTensor A (closing k) X x y =
      ∑ i : I, X (Fin.snoc x i : Fin (k + 1) → I) (Fin.snoc y i : Fin (k + 1) → I) := by
  refine (stateSum_closeRight (holeTensor A X) (a := k) (b := k) (valid_box none)
    List.length_ofFn (List.ofFn y)).trans ?_
  simp only [← ofFn_snoc, stateSum_box, holeTensor_none]

end General

/-- Value. The annular tangle that is the hole alone acts as the identity. -/
theorem annularTensor_hole (X : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℤ) :
    annularTensor (L := fun _ => Empty) (fun _ l => l.elim)
      (AnnularTangle.ofWord (j := 1) (k := 1)
        [Slice.box (L := Holed fun _ => Empty) (k := 1) 0 none] (by decide)) X = X := by
  ext x y
  exact (stateSum_box (L := Holed fun _ => Empty) _ none x y).trans
    (congrFun (congrFun (holeTensor_none (L := fun _ => Empty) _ X) x) y)

end AnnularTensorSanity

end Published.PlanarAlgebra
