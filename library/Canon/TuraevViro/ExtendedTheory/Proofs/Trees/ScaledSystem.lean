/-
The comparison of chosen pieces with data of the centre, up to scalars of the associator.
-/
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.Lemmas.TensorCat.FusionRules
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.TreeSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.PentagonValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.ScaledValues

/-!
# The comparison from values up to scalars

The vectors of the identity symbols are read on an annulus as multiples of the coevaluation, by
scalars `γ` which may depend on the colour.  So the associator acts on the values of two glued
pants as that of the centre up to the quotient of the scalars of the outer legs.  By the pentagon
this is enough for the comparison with the data that make the centre.

## Main results

* `isComparedWith_of_scaledPantsValues`: **the criterion.**
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model BordismPresentation.Classification
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve PieceChoice CircleColours)

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {I : BuildInput} (hI : I.IsCircleInput)
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ) (hD₀ : D.1 ≠ 0)

include hI in
/-- **The pentagon in the system of chosen pieces.** -/
theorem act_pentagon_pieceSystem (X Y) (v) :
    (pieceSystem D P hD₀).act pentagonLeft X Y v = (pieceSystem D P hD₀).act pentagonRight X Y v :=
  congrArg (fun c => (P.piece _).value k r D (P.piece _) _ _ c v)
    (evalParagraph_pentagon I.data hI.pentagon)

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))

include hI in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
/-- **The comparison from values of the pants whose associator has scalars** `γ` of the outer
legs. -/
theorem isComparedWith_of_scaledPantsValues
    (c : MarkedCurve.Correspondence A₀ A₀ (Inv.inv : Circle → Circle))
    (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
    (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : Pieces.WordColour κ.Colour a), P.symVec x X ≠ 0)
    (hinv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (Y : Pieces.WordColour κ.Colour b), P.symInvVec x Y ≠ 0)
    (hS : (pieceSystem D P hD₀).IsCoherent)
    {M : ModularObjectData V.toSymMonBicat} (hM : M.IsAnomalyFree)
    (hC : CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit M.assoc
        M.leftUnit M.rightUnit M.braid M.twist) :
    let S := pieceSystem D P hD₀
    let z : κ.Colour → DrinfeldCenter C := fun i => (σ₀ i).out
    let W : κ.Colour → DrinfeldCenter C := fun i => HasRightDual.rightDual (σ₀ i).out
    ∀ (Φ : ∀ i j y : κ.Colour, S.space RibbonGen₁.m (i, j) y ≃ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ W j))) (γ : κ.Colour → k), (∀ i, γ i ≠ 0) →
      (∃ R : ∀ i j l y : κ.Colour, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one
            RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
        (∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (j, l) x)
          (w : S.space RibbonGen₁.m (i, x) y), R i j l y (S.rightTree v w) =
            Φ i x y w ≫ z y ◁ (W i ◁ Pieces.bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
        ∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) x)
          (w : S.space RibbonGen₁.m (x, l) y),
          R i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
            (γ l / γ i) • (Φ x l y w ≫ z y ◁ (Pieces.bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷
              W l ≫ (α_ (W i) (W j) (W l)).hom))) →
      (∀ (R' : ∀ i j y : κ.Colour, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W j ⊗ W i))),
        (∀ (i j y : κ.Colour) (v : S.space RibbonGen₁.m (j, i) y),
          R' i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
            (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = Φ j i y v) →
        ∀ (i j y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) y),
          R' i j y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩) (i, j) y v) =
            Φ i j y v ≫ z y ◁ (β_ (W i) (W j)).hom) →
      (∀ (i : κ.Colour) (t : k),
        (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality).hom.app (W i) = t • 𝟙 (W i) →
        S.act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩) i i
          (S.symVec (.id RibbonGen₁.A) i) = t • S.symVec (.id RibbonGen₁.A) i) →
      IsComparedWith P hD₀ σ₀ M := by
  intro S z W Φ γ hγ hα hβ hθ
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  have hfus : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  have hW : Pieces.IsSimpleFamily k W :=
    (Pieces.isSimpleFamily_rightDual (TensorCat.isSplitSemisimple_out k hfus)
      TensorCat.SimpleClass.id_out_ne_zero).comp_equiv σ₀
  have hspan : S.IsSpanned := P.isSpanned_system hdim σ₀ hobj hdual D hD₀ _ hsym hinv
  obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso (C := DrinfeldCenter C) k
  let o := σ₀.symm (TensorCat.SimpleClass.unit k (DrinfeldCenter C))
  have e' : z o ≅ 𝟙_ (DrinfeldCenter C) := eqToIso (congrArg (fun x : TensorCat.SimpleClass _ =>
    x.out) (σ₀.apply_symm_apply _)) ≪≫ e
  have ι : 𝟙_ (DrinfeldCenter C) ≅ W o :=
    rightDualIso (@exactPairingCongrLeft _ _ _ _ _ _ exactPairingUnit e') HasRightDual.exact
  obtain ⟨Φ', hΦ', hα'⟩ := Pieces.PieceSystem.exists_unscaledValues z hW o ι Φ hspan hS hsym
    (act_pentagon_pieceSystem hI P hD₀) hγ hα
  refine isComparedWith_of_pantsValues hI P hD₀ σ₀ c hobj hdual hsym hinv hM hC
    Φ' hα' (fun R' hR' i j y v => ?_) hθ
  have h := hβ (fun i j y => γ y • R' i j y) (fun i j y v =>
    (congrArg (γ y • ·) (hR' i j y v)).trans (hΦ' j i y v)) i j y v
  rw [← hΦ', Linear.smul_comp] at h
  exact smul_right_injective _ (hγ y) h

end ShortProofs.TuraevViroExtended

end
