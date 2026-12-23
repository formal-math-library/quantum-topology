/-
The comparison of chosen pieces with data of the centre, from the values of the pants.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.GluedValue
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Proofs.TreeValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CopantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.DiscGenerators
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSpanned
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceSystem

/-!
# The comparison from the values of the pants

Let a choice of pieces on a symmetric marked circle, coloured by the simple objects of the centre,
have non-zero vectors at the structure symbols.  If its pieces of the pants have values in the
morphisms out of the unit of the centre on which the associator, the braiding and the twist act as
those of the centre, then its system is compared with all anomaly-free data that make the centre:
the values of the cup, the cap and the copants follow from those of discs and pants.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsComparedWith`: a choice of pieces is compared with data.

## Main results

* `ShortProofs.TuraevViroExtended.isComparedWith_of_pantsValues`: the criterion.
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
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {I : BuildInput} (hI : I.IsCircleInput)
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ) (hD₀ : D.1 ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))

/-- The centre is the category of the data `M`, by an equivalence for which the system of chosen
pieces is compared with the values of `M`, commuting with the associator, the braiding and the
twist. -/
def IsComparedWith (M : ModularObjectData V.toSymMonBicat) : Prop :=
  ∃ (E : DrinfeldCenter C ≌ Pieces.dataCat V M) (_ : E.functor.Additive) (_ : E.functor.Linear k)
    (hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k
      (Pieces.dataColour V M E (fun i => ((σ₀ i).outᘁ : DrinfeldCenter C)) g))
    (φ : Pieces.WordIso (pieceSystem D P hD₀) (Pieces.linearSystem V (fun _ => Pieces.dataCat V M)
      (dataHom.{_, _, _, 0} M)
      (Pieces.dataColour V M E fun i => ((σ₀ i).outᘁ : DrinfeldCenter C))
      (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc)),
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.alpha, .alpha⟩) ∧
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩) ∧
    φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩)

include hI in
set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
/-- **The comparison from the values of the pants.** -/
theorem isComparedWith_of_pantsValues
    (c : MarkedCurve.Correspondence A₀ A₀ (Inv.inv : Circle → Circle))
    (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
    (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : Pieces.WordColour κ.Colour a), P.symVec x X ≠ 0)
    (hinv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (Y : Pieces.WordColour κ.Colour b), P.symInvVec x Y ≠ 0)
    {M : ModularObjectData V.toSymMonBicat} (hM : M.IsAnomalyFree)
    (hC : CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit M.assoc
        M.leftUnit M.rightUnit M.braid M.twist) :
    let S := pieceSystem D P hD₀
    let z : κ.Colour → DrinfeldCenter C := fun i => (σ₀ i).out
    let W : κ.Colour → DrinfeldCenter C := fun i => HasRightDual.rightDual (σ₀ i).out
    ∀ Φ : ∀ i j y : κ.Colour, S.space RibbonGen₁.m (i, j) y ≃ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ W j)),
      (∀ (R : ∀ i j l y : κ.Colour, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one
            RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l)))),
        (∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (j, l) x)
          (w : S.space RibbonGen₁.m (i, x) y),
          R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
                RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
              (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
              (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
                (i, x) y
                (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                  (S.symVec (.id RibbonGen₁.A) i) v) w)) =
            Φ i x y w ≫ z y ◁ (W i ◁ Pieces.bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) →
        ∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) x)
          (w : S.space RibbonGen₁.m (x, l) y),
          R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.alpha, .alpha⟩) ((i, j), l) y
              (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
                (x, l) y
                (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
                  (S.symVec (.id RibbonGen₁.A) l)) w)) =
            Φ x l y w ≫ z y ◁ (Pieces.bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
              (α_ (W i) (W j) (W l)).hom)) →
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
  intro S z W Φ hRα hR'β hRθ
  classical
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  have hfus : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  obtain ⟨E, hadd, hlin, hc, hE⟩ := Pieces.exists_wordIso_of_treeValues hfus hM hC σ₀
  obtain ⟨R, hR⟩ := Pieces.exists_rightTreeValues z (S := S) hsym fun i j y =>
    (Φ i j y).toLinearMap
  obtain ⟨R', hR'⟩ := Pieces.exists_exchangedValues z (S := S) hsym fun i j y =>
    (Φ i j y).toLinearMap
  have hΔ := fun i j y => PieceChoice.nonempty_space_copants (hI := hI) (hdim := hdim) (D := D)
    (hD₀ := hD₀) (σ₀ := σ₀) (hobj := hobj) (hdual := hdual) P c
    (fun i j y => ⟨Φ i j y⟩) i j y
  exact ⟨E, hadd, hlin, hc, hE S (P.isSpanned_system hdim σ₀ hobj hdual D hD₀ _ hsym hinv) hsym hinv
    Φ (fun i j y => (hΔ i j y).some) (fun x y => (P.nonempty_space_cup hI hdim hobj x y).some)
    (fun x y => (P.nonempty_space_cap hI hdim hdual x y).some)
    R R' hR (hRα R hR) hR' (hR'β R' hR') hRθ⟩

end ShortProofs.TuraevViroExtended

end
