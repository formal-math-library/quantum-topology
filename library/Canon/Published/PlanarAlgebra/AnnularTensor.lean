/-
The action of annular tangles on tensors, after V. F. R. Jones, Planar algebras I.
-/
import Canon.Lemmas.Links.PlanarAlgebra.HoleTensor
import Mathlib.Data.Matrix.Basic

/-!
# The action of annular tangles on tensors

A labelled annular tangle has a hole, and every planar tangle that fits can be put into it. When
the labels stand for tensors, the tensor of the resulting tangle depends only on the tensor of the
tangle that is put into the hole: it is the state sum of the annular tangle with this tensor at the
hole. So the annular tangle acts on tensors by a linear map.

## Main definitions

* `Published.PlanarAlgebra.holeTensor`: the tensors at the boxes and at the hole.
* `Published.PlanarAlgebra.annularTensor`: the linear map given by an annular tangle.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]

/-- The tensors at the boxes of an annular tangle with a hole of size `j`: the tensor `A k l` at a
box labelled `l`, and the tensor `X` at the hole. There is no hole of another size. -/
def holeTensor (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {j : ℕ}
    (X : Matrix (Fin j → I) (Fin j → I) K) :
    ∀ k, Holed L k → Matrix (Fin k → I) (Fin k → I) K
  | k, none => Matrix.of fun x y => if h : j = k then X (x ∘ Fin.cast h) (y ∘ Fin.cast h) else 0
  | k, some l => A k l

/-- The linear map by which a labelled annular tangle acts on tensors, for tensors `A k l` at the
boxes labelled `l`. It sends a tensor `X` to the tensor of the annular tangle with `X` put into its
hole: the entry at given indices of the outer end points is the sum, over the states of the tangle
with these indices, of the products of the entries of the tensors at the boxes and at the hole.

See more: jones-planar-algebras-i p.17
See more: jones-planar-algebras-i p.38
Convention: the first index of a matrix lists the indices at the top of a tangle or hole, the second those at the bottom, both from the left. -/
def annularTensor (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {j k : ℕ}
    (T : AnnularTangle L j k) :
    Matrix (Fin j → I) (Fin j → I) K →ₗ[K] Matrix (Fin k → I) (Fin k → I) K where
  toFun X := Quot.lift
    (fun w => Matrix.of fun x y => stateSum (holeTensor A X) w.1 (List.ofFn x) (List.ofFn y))
    (fun w w' h => by
      ext x y
      exact stateSum_eq_of_step _ h w.2.1 List.length_ofFn _) T
  map_add' X Y := by
    obtain ⟨w, hw⟩ := T
    ext x y
    exact stateSum_add (A := holeTensor A X) (B := holeTensor A Y) (C := holeTensor A (X + Y))
      (fun _ _ => rfl) (fun _ _ => rfl) (by ext; simp [holeTensor]) hw.2 _ _
  map_smul' c X := by
    obtain ⟨w, hw⟩ := T
    ext x y
    exact stateSum_smul (A := holeTensor A X) (C := holeTensor A (c • X))
      (fun _ _ => rfl) (by ext; simp [holeTensor]) hw.2 _ _

end Published.PlanarAlgebra
