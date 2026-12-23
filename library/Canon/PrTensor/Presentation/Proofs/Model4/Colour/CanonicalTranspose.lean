import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.DiagramTranspose

/-!
# The condition on grids is stable under transposition

Exchanging middle factors twice changes nothing, so the trivial plane is its own transpose. Hence a
transposed grid has canonical units when the grid has, and the condition cutting out the model
agrees with its transpose: what is proved in one direction of grids holds in the other.

## Main results

* `BraidedDualizability.BrTensModel.trivialPlane_transpose`: the trivial plane transposed.
* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.transpose`: transposed units.
* `BraidedDualizability.BrTensModel.moritaGridCondition_transpose`: the transposed condition.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- Exchanging middle factors twice changes nothing. -/
theorem tensorμ_tensorμ (A B C D : (code k).Obj) :
    tensorμ A B C D ≫ tensorμ A C B D = 𝟙 _ :=
  tensor_hom_ext₄ fun a b c d ↦ by simp

/-- On trivial collages the exchange read backwards exchanges middle factors again. -/
theorem copowerInterchange_trivial_inv {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q}
    (g : p ≤ q) (g' : q ≤ r) (A B C D : (code k).Obj) :
    (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h' A B C D).inv =
      (copowerInterchange (trivialCollage k Q) (fun _ _ _ ↦ tensorCopower) g g' A C B D).hom := by
  refine (cancel_epi (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h'
    A B C D).hom).1 ?_
  refine (Iso.hom_inv_id _).trans ?_
  rw [copowerInterchange_trivial, copowerInterchange_trivial]
  exact (tensorμ_tensorμ A B C D).symm

/-- The trivial plane is its own transpose. -/
theorem trivialPlane_transpose : (trivialPlane k P Q).transpose = trivialPlane k Q P := by
  refine Plane.ext_of_heq (fun _ _ _ ↦ rfl) (fun {i j l} h h' ↦ heq_of_eq ?_)
    (fun i ↦ heq_of_eq ?_) (fun _ _ _ _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ ↦ HEq.rfl)
  · refine CollageProduct.ext_of_heq rfl (fun {p q r} g g' X Y X' Y' ↦ heq_of_eq (Iso.ext ?_))
      fun p ↦ heq_of_eq (Iso.ext ?_)
    · exact copowerInterchange_trivial_inv h h' g g' X X' Y Y'
    · change (λ_ (𝟙_ (code k).Obj)).inv = (tensorCopower.unitIso (𝟙_ (code k).Obj)).inv
      rw [show tensorCopower.unitIso (𝟙_ (code k).Obj) = λ_ _ from
        Iso.ext (unitIso_tensorCopower _)]
  · have h : ((tensorCopower.unitIso (𝟙_ (code k).Obj)).symm.symm : _ ≅ _) = λ_ _ :=
      Iso.ext (unitIso_tensorCopower _)
    change CollagePoint.mk _ _ _ _ _ _ = trivialPoint k Q
    unfold trivialPoint
    congr 1
    funext p q r g g'
    exact h

namespace GridData.HasCanonicalUnits

variable {L : GridData k m P Q}

/-- The transpose of a grid with canonical units has canonical units. -/
theorem transpose (hL : L.HasCanonicalUnits) : L.transpose.HasCanonicalUnits where
  plane_empty {S} hS := by
    change (L.plane S).transpose = _
    rw [hL.plane_empty hS, trivialPlane_transpose]
  level i j h := by
    rw [L.level_transpose]
    exact hL.colLevel i j h
  colLevel p q g := by
    rw [L.colLevel_transpose]
    exact hL.level p q g

end GridData.HasCanonicalUnits

variable (k) in
/-- The condition cutting out the model is its own transpose. -/
theorem moritaGridCondition_transpose :
    (moritaGridCondition k).transpose = moritaGridCondition k :=
  GridCondition.transpose_eq_self _ fun L ↦
    ⟨fun h ↦ L.transpose_transpose ▸ ⟨h.1.transpose, h.2.transpose⟩,
      fun h ↦ ⟨h.1.transpose, h.2.transpose⟩⟩

end BraidedDualizability.BrTensModel

end
