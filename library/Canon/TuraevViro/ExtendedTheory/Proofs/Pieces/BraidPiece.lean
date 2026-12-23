/-
Pieces of the pair of pants moved onto the pair of pants with exchanged legs.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedEnds

/-!
# Pieces with exchanged legs

The pair of pants read through the exchange of its legs is the same surface.  So a piece of the
pair of pants between a curve at both legs moves by the identity to a piece of it with exchanged
legs, the letters of the legs exchanged and the directions of the sides of the discs kept.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_swappedLegs`: the moved piece.
-/

open Set Function BordismB DefectTQFT TuraevViro StringNet
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {W : BordismB (circle.sum circle) circle} {A : MarkedCurve circle}
  {B : MarkedCurve circle}

/-- **The moved piece**: a piece of the pair of pants moved by the identity onto the pair of
pants with exchanged legs. -/
theorem exists_swappedLegs (P : Piece (A.sum A) B W) :
    ∃ (Q : Piece (A.sum A) B (W.readIn legSwap))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure Q.surface.closure τ
        ((Equiv.refl B.Letter).sumCongr (Equiv.sumComm A.Letter A.Letter)) ∧
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      (∀ (y : P.surface.triangulation.complex.stdRealization)
        (y' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph y' = P.surface.triangulation.toHomeomorph y) ∧
      ∀ i, ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr i)),
        (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1) := by
  obtain ⟨Q, τ, hτ, hfaces, hpt⟩ := P.exists_transport (f' := W.readIn legSwap)
    (Diffeomorph.refl _ W.carrier _) (Manifold.Orientation.Preserves.id _)
    (MarkedCurve.Correspondence.sumSwap A A) (MarkedCurve.Correspondence.refl B)
    (fun x => rfl) fun x => rfl
  have hl : ((MarkedCurve.Correspondence.refl B).letters.sumCongr
      (MarkedCurve.Correspondence.sumSwap A A).letters).symm =
      (Equiv.refl B.Letter).sumCongr (Equiv.sumComm A.Letter A.Letter) :=
    Equiv.ext fun x => by rcases x with x | x <;> rfl
  refine ⟨Q, τ, hl ▸ hτ, hfaces, hpt, ?_⟩
  refine lt_iff_of_monotone (P := P) (P₁ := Q) (p := fun x => x) hpt
    (MarkedCurve.Correspondence.sumSwap A A)
    (MarkedCurve.Correspondence.refl B) (fun x => ?_) (fun _ => rfl)
    (MarkedCurve.Correspondence.keepsOrder_sumSwap A A)
    (MarkedCurve.Correspondence.keepsOrder_refl B)
  rcases x with x | x <;> rfl

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
