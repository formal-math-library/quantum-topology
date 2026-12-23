/-
The left tree of chosen pieces read in the row of its discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedChosenUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.LeftTreeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeReadings

/-!
# The left tree of chosen pieces

In a choice of pieces a vector of the pants and the vector of the identity lie side by side and
are glued to another vector of the pants.  Read on cut pants and a cut cylinder, glued in the same
way, the result is the value of the outer pants followed by the bent value of the inner ones,
regrouped, up to a scalar.

## Main results

* `PieceChoice.leftTree_reading`: **the left tree of chosen pieces.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Set Function Bicategory BordismB DefectTQFT TuraevViro StringNet TuraevViro.Surfaces
open BordismPresentation BordismPresentation.Model
open Oriented Oriented.CobBicat
open TuraevViro.Excision (castPairing)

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
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {I : BuildInput} {κ : CircleColours k C}

namespace PieceChoice

variable {A₀ : MarkedCurve circle} [Unique A₀.Letter]
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ) (hD₀ : D.1 ≠ 0)
  {σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C)}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The left tree of chosen pieces read in the row of its discs.** -/
theorem leftTree_reading
    (Φ : ∀ i j y : κ.Colour, colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ y).out : DrinfeldCenter C) ⊗
        ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
          (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C))))
    (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
    (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
    (hpair : ∀ i, κ.pairing i = (show κ.dual i ⊗ κ.obj i ⟶ 𝟙_ (Center C) from
      (eqToHom (hdual i) ⊗ₘ eqToHom (hobj i)) ≫ ε_ ((σ₀ i).out : DrinfeldCenter C)
        (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)))
    -- cut pants and a cut cylinder
    {P₀ : Piece (A₀.sum A₀) A₀ I.mul} {P₂ : Piece A₀ A₀ (BordismB.cylinder circle)}
    {Γ₀ : Set P₀.complex.OrdEdge} {Γ₂ : Set P₂.complex.OrdEdge}
    (H₀ : IsHangingSpine P₀.surface.closure Γ₀) (H₂ : IsHangingSpine P₂.surface.closure Γ₂)
    {n : ℕ} (hn : n ≠ 0) {b : A₀.Letter} {Q : Fin 5 → Fin (n + 1) → P₀.complex.Dart}
    (hval : ∀ i j y, ∃ Φ₀, IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₀.surface.closure
        (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
          (κ.dual ∘ letterColour (A₀ := A₀) (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)))
        Γ₀ Q (Sum.inl b) (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr b)) (eqToIso (hobj y))
        (eqToIso (hdual i)) (eqToIso (hdual j)) Φ₀ ∧
      ∀ x, Φ i j y x = Φ₀ ((P.piece RibbonGen₁.m).value k r D P₀
        (κ.obj ∘ letterColour RibbonGen₁.A y)
        (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)) (Class.id _) x))
    {l : κ.Colour} {QA : Fin 3 → List P₂.complex.Dart} {c₀ : k}
    (hann : IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₂.surface.closure
      (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A l)
        (κ.dual ∘ letterColour (A₀ := A₀) RibbonGen₁.A l))
      Γ₂ (Sum.inl b) (Sum.inr b) (eqToIso (hobj l)) (eqToIso (hdual l)) QA
      ((P.piece (BinarySentence.id RibbonGen₁.A)).value k r D P₂
        (κ.obj ∘ letterColour RibbonGen₁.A l) (κ.dual ∘ letterColour RibbonGen₁.A l)
        (Class.id _) (P.symVec (.id RibbonGen₁.A) l)) c₀)
    -- the glued piece
    {L : Piece ((A₀.sum A₀).sum A₀) A₀ (seamedLeft I.mul)}
    {P' : Piece ((A₀.sum A₀).sum A₀) (A₀.sum A₀) (homSum I.mul (𝟙 (CobBicat.of circle)))}
    {i₁ : Fin P₀.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices}
    {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices}
    {gA gR}
    (hU : Piece.IsUnion (f := I.mul) (f' := BordismB.cylinder circle) P' P₀ P₂ i₁ i₂)
    (hL : Piece.IsPrismPiece L P' P₀ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circle.sum circle))) gA gR)
    {Γ : Set L.complex.OrdEdge}
    (hΓ : IsTwiceJoined L.surface.closure Γ P₂.surface.closure Γ₂ (Sum.inl b)
      (P'.surfaceMap L gA ∘ i₂) P₀.surface.closure Γ₀ (Sum.inl b) (P'.surfaceMap L gA ∘ i₁)
      P₀.surface.closure Γ₀ (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl b)) (P₀.surfaceMap L gR))
    {i j y : κ.Colour}
    {Ψ : L.space k ⟨r.1, r.2.1⟩ (κ.obj ∘ letterColour RibbonGen₁.A y)
        (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
          ((i, j), l)) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ discRow (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
          (κ.dual ∘ letterColour (A₀ := A₀)
            ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)))
        [Sum.inl b, Sum.inr (Sum.inl (Sum.inl b)), Sum.inr (Sum.inl (Sum.inr b)),
          Sum.inr (Sum.inr b)])}
    (hΨ : IsRowReading ⟨r.1, r.2.1⟩ D.1⁻¹ L.surface.closure
      (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
        (κ.dual ∘ letterColour (A₀ := A₀)
          ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)))
      Γ (Prod.map (P₀.surfaceMap L gR) (P₀.surfaceMap L gR) (Q 4 0).1) _ Ψ)
    (x : κ.Colour) (v : colourSpace r κ (P.piece RibbonGen₁.m) (i, j) x)
    (w : colourSpace r κ (P.piece RibbonGen₁.m) (x, l) y) :
    Ψ ((P.piece (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
          (RibbonGen₁.one RibbonGen₁.A)))).value k r D L (κ.obj ∘ letterColour RibbonGen₁.A y)
        (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
          ((i, j), l))
        (Class.ofDiffeo (seamedLeftMap I.mul).symm)
        (P.glue D hD₀ RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A))
          ((i, j), l) (x, l) y
          (P.unionEquiv D hD₀ RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l
            (v ⊗ₜ P.symVec (.id RibbonGen₁.A) l)) w)) ≫
        rowLegs (eqToHom (hobj y)) (eqToHom (hdual i)) (eqToHom (hdual j)) (eqToHom (hdual l)) =
      ((D.1⁻¹ ^ (n + ((QA 1).length - 1)) *
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
        (D.1⁻¹ ^ (n + n) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
        (Φ x l y w ≫ ((σ₀ y).out : DrinfeldCenter C) ◁
          (bendEquiv k ((σ₀ x).out : DrinfeldCenter C)
              ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
                (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)) (Φ i j x v) ▷
              (HasRightDual.rightDual (σ₀ l).out : DrinfeldCenter C) ≫
            (α_ (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)
              (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)
              (HasRightDual.rightDual (σ₀ l).out : DrinfeldCenter C)).hom)) := by
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  obtain ⟨Φ₃, hΦ₃, hΦ₃x⟩ := hval x l y
  obtain ⟨Φ₁, hΦ₁, hΦ₁x⟩ := hval i j x
  obtain ⟨Rm, _, next, sign, side, j', h, hs, pair, b₀, T, arcs, segs, hrim, hp, hb₀, hread⟩ := hΨ
  have hu := P.value_glue_union D hD₀ RibbonGen₁.m RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A)
    (Ps := P₀) (Ps' := P₂) (Pt := P₀) hU hL (i, j) x l l y v (P.symVec (.id RibbonGen₁.A) l) w
  let cA := letterColour (A₀ := A₀) (I := κ.Colour) RibbonGen₁.A
  let cAA := letterColour (A₀ := A₀) (I := κ.Colour) (RibbonGen₁.A.tensor RibbonGen₁.A)
  let cAAA := letterColour (A₀ := A₀) (I := κ.Colour)
    ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
  have hz : Sum.elim (κ.obj ∘ cA x) (κ.obj ∘ cA l) = κ.obj ∘ cAA (x, l) :=
    comp_letterColour_tensor κ.obj (a := RibbonGen₁.A) (b := RibbonGen₁.A) x l
  have hX : Sum.elim (κ.dual ∘ cAA (i, j)) (κ.dual ∘ cA l) = κ.dual ∘ cAAA ((i, j), l) :=
    comp_letterColour_tensor κ.dual (a := RibbonGen₁.A.tensor RibbonGen₁.A) (b := RibbonGen₁.A)
      (i, j) l
  have key := Piece.leftTree_row (r := ⟨r.1, r.2.1⟩) (w := D.1⁻¹) (Γ := Γ) hL hU
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl (a := b)
    (fun c => Subsingleton.elim c b) hdim r.2.2.1 (inv_ne_zero hD₀) H₀ H₂ (Y := κ.obj ∘ cA y)
    (Y₁ := κ.obj ∘ cA x) (Y₂ := κ.obj ∘ cA l) (X₂ := κ.dual ∘ cA l) (z' := κ.dual ∘ cAA (x, l))
    (z := κ.obj ∘ cAA (x, l)) (X₁ := κ.dual ∘ cAA (i, j)) (X := κ.dual ∘ cAAA ((i, j), l)) hz hX hn
    hΦ₃ hann hΦ₁ (π := fun j => κ.pairing (cAA (x, l) j))
  have hπA : castPairing (congrFun hz (Sum.inr b)) rfl (κ.pairing (cAA (x, l) (Sum.inr b))) =
      (show κ.dual l ⊗ κ.obj l ⟶ 𝟙_ (Center C) from
        ((eqToIso (hdual l)).hom ⊗ₘ (eqToIso (hobj l)).hom) ≫
          ε_ ((σ₀ l).out : DrinfeldCenter C)
            (HasRightDual.rightDual (σ₀ l).out : DrinfeldCenter C)) :=
    (Category.id_comp _).trans (hpair l)
  have hπB : castPairing (congrFun hz (Sum.inl b)) rfl (κ.pairing (cAA (x, l) (Sum.inl b))) =
      (show κ.dual x ⊗ κ.obj x ⟶ 𝟙_ (Center C) from
        ((eqToIso (hdual x)).hom ⊗ₘ (eqToIso (hobj x)).hom) ≫
          ε_ ((σ₀ x).out : DrinfeldCenter C)
            (HasRightDual.rightDual (σ₀ x).out : DrinfeldCenter C)) :=
    (Category.id_comp _).trans (hpair x)
  have key₂ := fun V hV => key hπA hπB hΓ h hs hrim hp hb₀ rfl rfl rfl rfl
    ((P.piece RibbonGen₁.m).value k r D P₀ (κ.obj ∘ cA x) (κ.dual ∘ cAA (i, j)) (Class.id _) v)
    ((P.piece RibbonGen₁.m).value k r D P₀ (κ.obj ∘ cA y) (κ.dual ∘ cAA (x, l)) (Class.id _) w)
    (V := V) hV (Ψ V) (hread V)
  rw [hΦ₃x w, hΦ₁x v]
  refine Eq.trans (congrArg (fun f => _ ≫ f) ?_) (key₂ _ (hu.trans
    (congr (congrArg DFunLike.coe (congr (congrArg DFunLike.coe rfl) rfl)) rfl)))
  congr 1 <;> exact (Category.id_comp _).symm

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
