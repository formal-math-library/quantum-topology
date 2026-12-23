/-
The pieces of an annulus.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.AnnulusDim
import Canon.Lemmas.TuraevViro.ClosureGenus
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece

/-!
# The values of the pieces of an annulus

A piece of an annulus between two marked curves with one letter each has a line of values when
the simple colour of the outgoing letter and the one dualised on the incoming letter agree, and
none otherwise, whatever the triangulations.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.finrank_space_annulus`: the dimension.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat BordismB TuraevViro
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N}

open Classical in
/-- **The values of an annulus piece**: a line for equal simple colours, zero otherwise. -/
theorem finrank_space_annulus [Unique A.Letter] [Unique B.Letter] (P : Piece A B f)
    (e : f.carrier ≃ₜ Circle × I) (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (z w : TensorCat.SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (P.space k r (fun _ => (z.out : DrinfeldCenter C))
      (fun _ => (HasRightDual.rightDual w.out : DrinfeldCenter C))) = if z = w then 1 else 0 := by
  have hι : Fintype.card (B.sum A.reverse).Letter = 2 :=
    (Fintype.card_congr (Equiv.sumCongr (Equiv.ofUnique B.Letter PUnit.{1})
      (Equiv.ofUnique A.Letter PUnit.{1}))).trans (by simp)
  have hS := TuraevViro.Surfaces.hasGenus_closure_of_annulus hι e P.surface
  let Y : (B.sum A.reverse).Letter → DrinfeldCenter C :=
    Sum.elim (fun _ => z.out) fun _ => (HasRightDual.rightDual w.out : DrinfeldCenter C)
  have key := finrank_range_annulus k hdim r P.surface.closure
    (a := (Sum.inr (default : A.Letter) : (B.sum A.reverse).Letter))
    (b := (Sum.inl default : (B.sum A.reverse).Letter)) Sum.inr_ne_inl
    (by
      rintro (j | j)
      · exact Or.inr (congrArg Sum.inl (Unique.eq_default j))
      · exact Or.inl (congrArg Sum.inr (Unique.eq_default (α := A.Letter) j)))
    hS Y z w rfl rfl
  have hY : (fun j => (Y j : Center C)) = Sum.elim (fun _ => (z.out : DrinfeldCenter C))
      (fun _ => (HasRightDual.rightDual w.out : DrinfeldCenter C)) := rfl
  rw [hY] at key
  exact key

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
