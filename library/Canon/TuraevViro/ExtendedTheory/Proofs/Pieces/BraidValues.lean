/-
The braiding of the values of pants of a system of pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BraidDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidAct
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidLaw
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PantsSystemValues

/-!
# The braiding of values of pants

In the values of pants of a system of pieces whose vector of the exchange is absorbed by moving
to exchanged legs, the paragraph of `β` is followed by the braiding of the centre.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsPiecePantsValues.apply_act_beta`: **the law of `β`.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro
open BordismPresentation BordismPresentation.Model

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}} {κ : CircleColours k C} {I : BuildInput}
  {n : ℕ} {hN : 3 ≤ n + 1}
  {P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ}
  {σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C)}
  {Φ : ∀ i j y : κ.Colour, colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y ≃ₗ[k]
    (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ y).out : DrinfeldCenter C) ⊗
      ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
        (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)))}

set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The law of `β`.**  Let the expansion of the exchange carry every vector glued with the
vector of the exchange to the vector moved to exchanged legs.  Then a map which reads glued
vectors by the values of pants reads the paragraph of `β` as these values followed by the
braiding. -/
theorem IsPiecePantsValues.apply_act_beta (hΦ : IsPiecePantsValues D P σ₀ Φ) (hD₀ : D.1 ≠ 0)
    (habs : ∀ {Q : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
        (steppedCircle (n + 1) hN) (BordismB.readIn I.mul legSwap)}
      {τ : Fin (P.piece RibbonGen₁.m).surface.triangulation.numVertices ≃
        Fin Q.surface.triangulation.numVertices}
      (RQ : IsRelabelling (P.piece RibbonGen₁.m).surface.closure Q.surface.closure τ
        ((Equiv.refl (steppedCircle (n + 1) hN).Letter).sumCongr
          (Equiv.sumComm (steppedCircle (n + 1) hN).Letter (steppedCircle (n + 1) hN).Letter))),
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
        s ∈ (P.piece RibbonGen₁.m).surface.triangulation.faces) →
      (∀ (y : (P.piece RibbonGen₁.m).surface.triangulation.complex.stdRealization)
        (y' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin (P.piece RibbonGen₁.m).surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph y' =
          (P.piece RibbonGen₁.m).surface.triangulation.toHomeomorph y) →
      ∀ (i j y : κ.Colour) (w : colourSpace r κ (P.piece RibbonGen₁.m) (j, i) y),
        (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).value k r D Q (κ.obj ∘ letterColour _ y)
            (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
            (Class.ofDiffeo (absorbDiffeo legSwap I.mul))
            (P.glue D hD₀ RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
              (P.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) w) =
          Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
            (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_exchange κ.dual i j) w) :
    let S := P.system D hD₀ (G₂ := CylinderCell.{0}) fun c : CylinderCell _ _ =>
      dataHom₂ I.data c.1
    let z : κ.Colour → DrinfeldCenter C := fun i => (σ₀ i).out
    let W : κ.Colour → DrinfeldCenter C := fun i => HasRightDual.rightDual (σ₀ i).out
    ∀ (R' : ∀ i j y : κ.Colour, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W j ⊗ W i))),
      (∀ (i j y : κ.Colour) (v : S.space RibbonGen₁.m (j, i) y),
        R' i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
          (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = Φ j i y v) →
      ∀ (i j y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) y),
        R' i j y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩) (i, j) y v) =
          Φ i j y v ≫ z y ◁ (β_ (W i) (W j)).hom := by
  intro S z W R' hR' i j y v
  obtain ⟨hobj, hdual, ι, γ, hN', U, φ, v', z', E, K, Q₀, ⟨hs, ⟨κ₀, hcells⟩, hγ, hends⟩,
    ⟨hfree, hcut, hstep, hstr, hP, hord, -⟩, hE, -,
    ⟨hQ, -⟩, hΦ₀⟩ := hΦ
  obtain ⟨hp, T, hh, hT, hβ⟩ := exists_halfTwist_beta.{0} hs hcells
  obtain ⟨P', τ, RP, hfaces, hpt, hdisc⟩ := Piece.exists_swappedLegs (W := I.mul)
    (P.piece RibbonGen₁.m)
  obtain ⟨w, hw, hmove⟩ := exists_glue_eq_act_beta D hD₀ P hβ RP (habs RP hfaces hpt) i j y v
  obtain ⟨Φ₁, hΦ₁, hΦ₁x⟩ := hΦ₀ i j y
  obtain ⟨Φ₂, hΦ₂, hΦ₂x⟩ := hΦ₀ j i y
  refine (congrArg (R' i j y) hw).trans ((hR' i j y w).trans ?_)
  refine (hΦ₂x w).trans (Eq.trans ?_
    (congrArg (fun f => f ≫ z y ◁ (β_ (W i) (W j)).hom) (hΦ₁x v)).symm)
  exact Piece.pantsValue_eq_comp_braiding r D hs hD₀ hγ hends ⟨hfree, hcut,
    fun i i' a ha => (hstep i a ha).trans (hstep i' a ha).symm, hstr, hP, hord⟩ hE hQ hh hT RP
    hfaces hpt hdisc
    (κ.obj ∘ letterColour RibbonGen₁.A y) _ _ (letterColour_exchange κ.dual i j) (y := z y)
    (L := W i) (R := W j) (hobj y) (hdual i) (hdual j) (hobj y) (hdual j) (hdual i) hΦ₁ hΦ₂ v w
    hmove

end ShortProofs.TuraevViroExtended.Pieces

end
