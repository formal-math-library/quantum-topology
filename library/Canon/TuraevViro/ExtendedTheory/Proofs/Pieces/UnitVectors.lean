/-
The unit vectors of cylinders.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CylinderGlue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralVectors

/-!
# Units

At simple colours a piece of each cylinder carries one nonzero idempotent of its product; these
are the unit vectors, and they are the only nonzero idempotent vectors on those pieces.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.UnitVectors.IsUnit`: nonzero idempotents.

## Main results

* `UnitVectors.exists_isUnit`: **there are units.**
* `UnitVectors.IsUnit.eq_vec`: they are unique.
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB TuraevViro
open BordismPresentation.Surfaces (circles)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.UnitVectors

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

/-- The vectors are nonzero idempotents of the products of their pieces. -/
structure IsUnit (U : UnitVectors A₀ r κ) : Prop where
  ne_zero : ∀ w X, U.vec w X ≠ 0
  idempotent : ∀ w X, (U.piece w).selfGlue D hD₀ X (U.vec w X) (U.vec w X) = U.vec w X

variable [Unique A₀.Letter]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

include hdim hobj hdual in
/-- The idempotents of a piece of a cylinder, one for each colouring. -/
theorem exists_idempotents (w : FreeMonoidalCategory PUnit.{1})
    (P : Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w))) :
    ∃ u : ∀ X, colourSpace r κ P X X, ∀ X, u X ≠ 0 ∧ P.selfGlue D hD₀ X (u X) (u X) = u X :=
  Classical.axiomOfChoice fun X =>
    ExistsUnique.exists (P.existsUnique_idempotent D hD₀ hdim σ₀ hobj hdual X)

include hdim hobj hdual in
/-- **There are units.** -/
theorem exists_isUnit : ∃ U : UnitVectors A₀ r κ, U.IsUnit D hD₀ := by
  have key : ∀ w : FreeMonoidalCategory PUnit.{1},
      ∃ P : Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w)), True :=
    fun w => ⟨(nonempty_piece (A := wordCurve A₀ w) (B := wordCurve A₀ w) _).some, trivial⟩
  choose P _ using key
  choose u hu using fun w => exists_idempotents (r := r) D hD₀ hdim σ₀ hobj hdual w (P w)
  refine ⟨{ piece := P, vec := u }, ?_⟩
  constructor
  · intro w X
    exact (hu w X).1
  · intro w X
    dsimp only
    exact (hu w X).2

include hdim hobj hdual in
/-- A nonzero idempotent vector on the piece of a unit is the unit. -/
theorem IsUnit.eq_vec {U : UnitVectors A₀ r κ} (hU : U.IsUnit D hD₀)
    (w : FreeMonoidalCategory PUnit.{1}) (X : WordColour κ.Colour w)
    {x : colourSpace r κ (U.piece w) X X} (hx : x ≠ 0)
    (hxx : (U.piece w).selfGlue D hD₀ X x x = x) : x = U.vec w X :=
  ((U.piece w).existsUnique_idempotent D hD₀ hdim σ₀ hobj hdual X).unique ⟨hx, hxx⟩
    ⟨hU.ne_zero w X, hU.idempotent w X⟩

end ShortProofs.TuraevViroExtended.Pieces.UnitVectors

end
