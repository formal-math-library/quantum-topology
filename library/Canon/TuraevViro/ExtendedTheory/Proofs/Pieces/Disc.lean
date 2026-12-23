/-
The pieces of a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.DiscValue
import Canon.Lemmas.TuraevViro.ClosureGenus
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece

/-!
# The values of the pieces of a disc

A piece of a contractible surface with one letter on its two ends together has as values the
morphisms of the centre from the unit to the colour of that letter, whatever the triangulations.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.nonempty_space_disc`: the isomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N}

/-- **The values of a disc piece** are the morphisms from the unit to its colour. -/
theorem nonempty_space_disc [Unique (B.sum A.reverse).Letter] (P : Piece A B f)
    [T2Space f.carrier] [ContractibleSpace f.carrier] (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (Y : B.Letter → DrinfeldCenter C) (X : A.Letter → DrinfeldCenter C) :
    Nonempty (P.space k r (fun j => Y j) (fun j => X j) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ Sum.elim Y X (default : (B.sum A.reverse).Letter))) := by
  have : PreconnectedSpace f.bendIn.carrier := inferInstanceAs (PreconnectedSpace f.carrier)
  have : T2Space f.bendIn.carrier := inferInstanceAs (T2Space f.carrier)
  have : ContractibleSpace f.bendIn.carrier := inferInstanceAs (ContractibleSpace f.carrier)
  have hS := TuraevViro.Surfaces.hasGenus_closure P.surface (by
    rw [Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace, Fintype.card_unique]
    norm_num)
  have hY : (fun j => ((Sum.elim Y X j : DrinfeldCenter C) : Center C)) =
      Sum.elim (fun j => (Y j : Center C)) (fun j => (X j : Center C)) :=
    funext fun j => by cases j <;> rfl
  have key := nonempty_discValue hdim r P.surface.closure hS (Sum.elim Y X)
  unfold Piece.space
  rw [← hY]
  exact key

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
