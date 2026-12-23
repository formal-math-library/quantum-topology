/-
The spines of cut pants and cut cylinders, with their circles.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedTreePieces

/-!
# The spines of cut pants and cut cylinders

The circles and two arcs of a piece of pants cut through the arcs of the braiding are a spine of
the sphere which meets every disc at its mark alone, and so are the circles and one arc of a piece
of the cylinder cut through those of the twist.  These are the parts from which the spines of the
seamed trees are joined.

## Main results

* `Piece.isPantsSpine`: **the spine of cut pants.**
* `Piece.isCylinderSpine`: **the spine of a cut cylinder.**
-/

open Set Function BordismB DefectTQFT TuraevViro TuraevViro.Surfaces
open BordismPresentation.Model Oriented Oriented.CobBicat

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A full spine of a sphere that meets every disc at its mark alone. -/
structure IsHangingSpine {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} (U : DiscClosure K O v) (Γ : Set K.OrdEdge) :
    Prop where
  isFullSpine : IsFullSpine U.toMap (range Sum.inl) Γ
  isSphereSpine : IsSphereSpine U.toMap (range Sum.inl) Γ
  isHangingCircle : ∀ x, IsHangingCircle U.toMap Γ (Sum.inr x) (v x)

variable {n : ℕ} {hN : 3 ≤ n + 1}

/-- **The spine of cut pants.** -/
theorem Piece.isPantsSpine {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
    {ι : BordismB.carrier m → ℂ}
    {P₀ : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
      (steppedCircle (n + 1) hN) m}
    {γ : Fin 3 → ℝ → (BordismB.bendIn m).carrier}
    {φ : Fin (3 * (n + 1)) → Fin P₀.surface.triangulation.numVertices}
    {v : Fin 3 → ℕ → Fin P₀.surface.triangulation.numVertices} (hs : IsStandardPants m ι)
    (hcut : IsCutThrough P₀.surface pantsLoops γ (n + 1) φ v)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = (BordismB.bendIn m).outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = (BordismB.bendIn m).outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) :
    IsHangingSpine P₀.surface.closure (spineEdges P₀.surface φ v {0, 1}) := by
  have hap := isApart_braid hs hγ hends n.succ_pos hcut
  obtain ⟨hf, hsp⟩ := isSphereSpine_braid hs pantsLetters hγ hends (by omega) hcut
    (A := {0, 1}) (Or.inl rfl)
  refine ⟨hf, hsp, fun x => ?_⟩
  have hm : P₀.surface.marked x = φ (finProdFinEquiv (pantsLetters x, ⟨0, n.succ_pos⟩)) :=
    hcut.marked_eq_of_point n.succ_pos (pants_point hN x)
  rw [hm]
  refine hcut.isHangingCircle isCircleLoops_pantsLoops hap (by omega)
    ((P₀.surface.closure.vert_discBase x).trans hm) ?_
  rcases x with _ | _ | _
  exacts [⟨0, by simp, Or.inl rfl⟩, ⟨1, by simp, Or.inr rfl⟩, ⟨0, by simp, Or.inr rfl⟩]

/-- **The spine of a cut cylinder.** -/
theorem Piece.isCylinderSpine
    {P₂ : Piece (steppedCircle (n + 1) hN) (steppedCircle (n + 1) hN) (BordismB.cylinder circle)}
    {γ : Fin 2 → ℝ → (BordismB.cylinder circle).bendIn.carrier}
    {φ : Fin (2 * (n + 1)) → Fin P₂.surface.triangulation.numVertices}
    {v : Fin 2 → ℕ → Fin P₂.surface.triangulation.numVertices}
    (hcut : IsCutThrough P₂.surface annulusLoops γ (n + 1) φ v)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t =
      annulusModel (S := BordismB.cylinder circle) (cylinderDiffeomorph circle).symm (γ i t))
    (hends : ∀ i, γ i 0 =
        (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) :
    IsHangingSpine P₂.surface.closure (spineEdges P₂.surface φ v {0}) := by
  have hap := isApart_twist hγ hends n.succ_pos hcut
  obtain ⟨hf, hsp⟩ := isSphereSpine_twist annulusLetters hγ hends (by omega) hcut 0
  refine ⟨hf, hsp, fun x => ?_⟩
  have hm : P₂.surface.marked x = φ (finProdFinEquiv (annulusLetters x, ⟨0, n.succ_pos⟩)) :=
    hcut.marked_eq_of_point n.succ_pos (annulus_point hN x)
  rw [hm]
  refine hcut.isHangingCircle isCircleLoops_annulusLoops hap (by omega)
    ((P₂.surface.closure.vert_discBase x).trans hm) ?_
  rcases x with _ | _
  exacts [⟨0, by simp, Or.inr rfl⟩, ⟨0, by simp, Or.inl rfl⟩]

end ShortProofs.TuraevViroExtended.Pieces
