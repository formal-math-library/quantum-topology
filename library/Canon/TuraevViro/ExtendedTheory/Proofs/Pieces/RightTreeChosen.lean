/-
The right tree of chosen pieces read on regrouped legs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AlphaAct
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedChosenUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.RightTreeReading

/-!
# The right tree of chosen pieces on regrouped legs

In a choice of pieces the vector of the identity and a vector of the pants lie side by side and
are glued to another vector of the pants.  Read on cut pants and a cut cylinder, glued in the same
way and moved to regrouped legs, the result is the value of the outer pants followed by the bent
value of the inner ones, up to a scalar.

## Main results

* `PieceChoice.rightTree_reading`: **the right tree of chosen pieces.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Set Function Bicategory BordismB DefectTQFT TuraevViro StringNet TuraevViro.Surfaces
open BordismPresentation BordismPresentation.Model
open Oriented Oriented.CobBicat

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
set_option maxHeartbeats 4000000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The right tree of chosen pieces read on regrouped legs.** -/
theorem rightTree_reading
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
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
    {i : κ.Colour} {QA : Fin 3 → List P₂.complex.Dart} {c₀ : k}
    (hann : IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₂.surface.closure
      (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A i)
        (κ.dual ∘ letterColour (A₀ := A₀) RibbonGen₁.A i))
      Γ₂ (Sum.inl b) (Sum.inr b) (eqToIso (hobj i)) (eqToIso (hdual i)) QA
      ((P.piece (BinarySentence.id RibbonGen₁.A)).value k r D P₂
        (κ.obj ∘ letterColour RibbonGen₁.A i) (κ.dual ∘ letterColour RibbonGen₁.A i)
        (Class.id _) (P.symVec (.id RibbonGen₁.A) i)) c₀)
    -- the glued piece
    {R : Piece (A₀.sum (A₀.sum A₀)) A₀ (BordismB.glue (BordismB.glue
      (homSum (𝟙 (CobBicat.of circle)) I.mul) (BordismB.cylinder (circle.sum circle))) I.mul)}
    {P' : Piece (A₀.sum (A₀.sum A₀)) (A₀.sum A₀) (homSum (𝟙 (CobBicat.of circle)) I.mul)}
    {i₁ : Fin P₂.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices}
    {i₂ : Fin P₀.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices}
    {gA gR}
    (hU : Piece.IsUnion (f := BordismB.cylinder circle) (f' := I.mul) P' P₂ P₀ i₁ i₂)
    (hR : Piece.IsPrismPiece R P' P₀ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circle.sum circle))) gA gR)
    -- the moved piece
    {R' : Piece ((A₀.sum A₀).sum A₀) A₀ (seamedRight I.mul)}
    {τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices}
    (hτm : StrictMono τ) (hτ : IsRelabelling R.surface.closure R'.surface.closure τ
      ((Equiv.refl A₀.Letter).sumCongr (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm))
    {Γ : Set R.complex.OrdEdge}
    (hΓ : IsTwiceJoined R.surface.closure Γ P₀.surface.closure Γ₀ (Sum.inl b)
      (P'.surfaceMap R gA ∘ i₂) P₂.surface.closure Γ₂ (Sum.inl b) (P'.surfaceMap R gA ∘ i₁)
      P₀.surface.closure Γ₀ (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl b)) (P₀.surfaceMap R gR))
    {j l y : κ.Colour}
    {Ψ : R'.space k ⟨r.1, r.2.1⟩ (κ.obj ∘ letterColour RibbonGen₁.A y)
        (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
          ((i, j), l)) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ discRow (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
          (κ.dual ∘ letterColour (A₀ := A₀)
            ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)))
        [Sum.inl b, Sum.inr (Sum.inl (Sum.inl b)), Sum.inr (Sum.inl (Sum.inr b)),
          Sum.inr (Sum.inr b)])}
    (hΨ : IsRowReading ⟨r.1, r.2.1⟩ D.1⁻¹ R'.surface.closure
      (Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
        (κ.dual ∘ letterColour (A₀ := A₀)
          ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)))
      (hτ.cells.edge '' Γ)
      (Prod.map (τ ∘ P₀.surfaceMap R gR) (τ ∘ P₀.surfaceMap R gR) (Q 4 0).1) _ Ψ)
    (x : κ.Colour) (v : colourSpace r κ (P.piece RibbonGen₁.m) (j, l) x)
    (w : colourSpace r κ (P.piece RibbonGen₁.m) (i, x) y) :
    Ψ (Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) hτ
        (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_regroup κ.dual i j l)
        ((P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m))).value k r D R (κ.obj ∘ letterColour RibbonGen₁.A y)
          (κ.dual ∘ letterColour (RibbonGen₁.A.tensor (RibbonGen₁.A.tensor RibbonGen₁.A))
            (i, (j, l)))
          (Class.ofDiffeo (seamedDiffeo (homSum (𝟙 (CobBicat.of circle)) I.mul) I.mul).symm)
          (P.glue D hD₀ RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)
            (i, (j, l)) (i, x) y
            (P.unionEquiv D hD₀ (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
              (P.symVec (.id RibbonGen₁.A) i ⊗ₜ v)) w))) ≫
        rowLegs (eqToHom (hobj y)) (eqToHom (hdual i)) (eqToHom (hdual j)) (eqToHom (hdual l)) =
      ((D.1⁻¹ ^ (n + n) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
        (D.1⁻¹ ^ (n + ((QA 1).length - 1)) *
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
        (Φ i x y w ≫ ((σ₀ y).out : DrinfeldCenter C) ◁
          ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ◁
            bendEquiv k ((σ₀ x).out : DrinfeldCenter C)
              ((HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C) ⊗
                (HasRightDual.rightDual (σ₀ l).out : DrinfeldCenter C)) (Φ j l x v))) := by
  obtain ⟨Φ₃, hΦ₃, hΦ₃x⟩ := hval i x y
  obtain ⟨Φ₂, hΦ₂, hΦ₂x⟩ := hval j l x
  have hu := P.value_glue_union D hD₀ RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m
    (Ps := P₂) (Ps' := P₀) (Pt := P₀) hU hR i i (j, l) x y (P.symVec (.id RibbonGen₁.A) i) v w
  let cA := letterColour (A₀ := A₀) (I := κ.Colour) RibbonGen₁.A
  let cAA := letterColour (A₀ := A₀) (I := κ.Colour) (RibbonGen₁.A.tensor RibbonGen₁.A)
  let cAAA := letterColour (A₀ := A₀) (I := κ.Colour)
    (RibbonGen₁.A.tensor (RibbonGen₁.A.tensor RibbonGen₁.A))
  have hz : Sum.elim (κ.obj ∘ cA i) (κ.obj ∘ cA x) = κ.obj ∘ cAA (i, x) :=
    comp_letterColour_tensor κ.obj (a := RibbonGen₁.A) (b := RibbonGen₁.A) i x
  have hX : Sum.elim (κ.dual ∘ cA i) (κ.dual ∘ cAA (j, l)) = κ.dual ∘ cAAA (i, (j, l)) :=
    comp_letterColour_tensor κ.dual (a := RibbonGen₁.A) (b := RibbonGen₁.A.tensor RibbonGen₁.A)
      i (j, l)
  have hπ : ∀ (i : κ.Colour) (h : κ.obj i = κ.obj i), κ.pairing i =
      (show κ.dual i ⊗ κ.obj i ⟶ 𝟙_ (Center C) from
        ((eqToIso (hdual i)).hom ⊗ₘ (eqToHom h ≫ (eqToIso (hobj i)).hom)) ≫
          ε_ ((σ₀ i).out : DrinfeldCenter C)
            (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)) := fun i h =>
    (hpair i).trans (congrArg (fun f : (κ.obj i : DrinfeldCenter C) ⟶ (σ₀ i).out =>
      (((eqToIso (hdual i)).hom : (κ.dual i : DrinfeldCenter C) ⟶ _) ⊗ₘ f) ≫
        ε_ ((σ₀ i).out : DrinfeldCenter C) (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
      (Category.id_comp _).symm)
  have key := fun u hu => hR.rightTree_reading (r := r) (w₀ := D.1⁻¹) (Γ := Γ)
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl hU (b₁ := b) (b₂ := b)
    (fun c => Subsingleton.elim c b) (fun c => Subsingleton.elim c b) hdim H₂ H₀ H₀
    (inv_ne_zero hD₀) (e := b) (a₁ := b) (a₂ := Sum.inl b) (a₃ := Sum.inr b) hΓ (Y := κ.obj ∘ cA y)
    (Y₁ := κ.obj ∘ cA i) (Y₂ := κ.obj ∘ cA x) (X₁ := κ.dual ∘ cA i) (X₂ := κ.dual ∘ cAA (j, l))
    (z' := κ.dual ∘ cAA (i, x)) (z := κ.obj ∘ cAA (i, x)) (X := κ.dual ∘ cAAA (i, (j, l)))
    (congrArg₂ Sum.elim hz hX) (π := fun j => κ.pairing (cAA (i, x) j)) hn hΦ₃ hΦ₂ hann (hπ x _)
    (hπ i _) (eb := Equiv.refl _) hτ hτm rfl (letterColour_regroup κ.dual i j l) hΨ rfl rfl rfl rfl
    ((P.piece RibbonGen₁.m).value k r D P₀ (κ.obj ∘ cA x) (κ.dual ∘ cAA (j, l)) (Class.id _) v)
    ((P.piece RibbonGen₁.m).value k r D P₀ (κ.obj ∘ cA y) (κ.dual ∘ cAA (i, x)) (Class.id _) w)
    (u := u) hu
  rw [hΦ₃x w, hΦ₂x v]
  refine Eq.trans (congrArg (fun f => _ ≫ f) ?_) (key _ (hu.trans
    (congr (congrArg DFunLike.coe (congr (congrArg DFunLike.coe rfl) rfl)) rfl)))
  congr 1 <;> exact (Category.id_comp _).symm

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
