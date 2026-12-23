/-
The regrouping glued to the right tree of pants is absorbed.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AlphaAct
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidAbsorption
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidUnit

/-!
# The absorption of the regrouping

In a choice of pieces whose vectors of the symbols are moved units and whose system has the right
unit law, the expansion of the regrouping of three circles carries a vector of the right tree of
pants glued with the vector of the regrouping to the vector moved to regrouped legs.

## Main results

* `PieceChoice.symVec_assoc`: the vector of the regrouping.
* `PieceChoice.value_absorb_glue_assoc`: **the absorption.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open Oriented Oriented.CobBicat
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The regrouping of three circles. -/
abbrev legRegroup :
    Tight (((CobBicat.of circle).sum (CobBicat.of circle)).sum (CobBicat.of circle))
    ((CobBicat.of circle).sum ((CobBicat.of circle).sum (CobBicat.of circle))) :=
  Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle} [Unique A₀.Letter]
  {κ : CircleColours k C} {I : BuildInput} (U : UnitVectors A₀ r κ)

open RibbonGen₁ (A) in
omit [Unique A₀.Letter] in
/-- The vector of the regrouping is the moved unit at the value of the regrouping. -/
theorem PieceChoice.symVec_assoc
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ ((A.tensor A).tensor A))
      (wordCurve A₀ (A.tensor (A.tensor A))) legRegroup.1))
    (i j l : κ.Colour)
    (hz : letterColour (A.tensor (A.tensor A)) (i, (j, l)) ∘ hc.some.letters =
      letterColour (A₀ := A₀) ((A.tensor A).tensor A) ((i, j), l)) :
    P.symVec (.assoc A A A) ((i, j), l) =
      (U.movedPiece (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A))
        legRegroup hc).value k r D
        (P.piece RibbonGen₁.a)
        (κ.obj ∘ letterColour (A.tensor (A.tensor A)) (i, (j, l)))
        (κ.dual ∘ letterColour ((A.tensor A).tensor A) ((i, j), l))
        (Class.id (BordismB.ofDiffeo legRegroup.1 legRegroup.2))
        (U.moved (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A)) legRegroup hc hz) := by
  have hsd : Class.ofDiffeo (structuralDiffeo (fun _ : PUnit.{1} => circle)
      (fun x => dataHom.{1, 1, 1, 0} I.data x) RibbonGen₁.a trivial).symm =
      Class.id (BordismB.ofDiffeo legRegroup.1 legRegroup.2) :=
    ofDiffeo_symm_eq_id (structuralMark_hom _ _ _ _).symm
  refine (hsym (.assoc A A A) ((i, j), l)).trans (Eq.trans ?_
    (congrArg (fun c => (U.movedPiece (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A))
      legRegroup hc).value k r D (P.piece RibbonGen₁.a)
      (κ.obj ∘ letterColour (A.tensor (A.tensor A)) (i, (j, l)))
      (κ.dual ∘ letterColour ((A.tensor A).tensor A) ((i, j), l)) c
      (U.moved (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A)) legRegroup hc hz)) hsd))
  rfl

open RibbonGen₁ (A) in
set_option maxHeartbeats 1000000 in
-- the pieces of the sentences are compared with those of the bordisms
/-- **The absorption of the regrouping.** The expansion of the regrouping carries a vector of the
right tree glued with the vector of the regrouping to the vector moved to regrouped legs, when the
system has the right unit law at the composite. -/
theorem PieceChoice.value_absorb_glue_assoc (hD₀ : D.1 ≠ 0)
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁ a b →
      BinarySentence RibbonGen₁ a b → Type}
    (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁ a b},
      G₂ f g → ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
          (fun x => dataHom.{1, 1, 1, 0} I.data x) f ⟶
        (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
          (fun x => dataHom.{1, 1, 1, 0} I.data x) g))
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hright : ∀ (X : WordColour κ.Colour ((A.tensor A).tensor A)) (Y : WordColour κ.Colour A)
      (v : (P.system D hD₀ t₂).space ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) X Y),
      (P.system D hD₀ t₂).act (.ofSym (.rightUnitComp ((RibbonGen₁.m.comp
          ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a))) X Y
        ((P.system D hD₀ t₂).glue ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
            RibbonGen₁.m)).comp RibbonGen₁.a) (BinarySentence.id ((A.tensor A).tensor A)) X X Y
          ((P.system D hD₀ t₂).symVec (.id ((A.tensor A).tensor A)) X) v) = v)
    {Q : Piece ((A₀.sum A₀).sum A₀) A₀ (BordismB.readIn (Model.rightTree I.mul) legRegroup)}
    {τ : Fin (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m))).surface.triangulation.numVertices ≃
      Fin Q.surface.triangulation.numVertices}
    (RQ : IsRelabelling (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m))).surface.closure Q.surface.closure τ
      ((Equiv.refl A₀.Letter).sumCongr (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm))
    (hfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
      s ∈ (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m))).surface.triangulation.faces)
    (hpt : ∀ (x : (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m))).surface.triangulation.complex.stdRealization)
      (x' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (x : Fin (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
          RibbonGen₁.m))).surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph x' =
        (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
          RibbonGen₁.m))).surface.triangulation.toHomeomorph x)
    (i j l y : κ.Colour) (g : colourSpace r κ (P.piece (RibbonGen₁.m.comp
      ((RibbonGen₁.one A).tensor RibbonGen₁.m))) (i, (j, l)) y) :
    (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a)).value k r D Q (κ.obj ∘ letterColour _ y)
        (κ.dual ∘ letterColour ((A.tensor A).tensor A) ((i, j), l))
        (Class.ofDiffeo (absorbDiffeo legRegroup (Model.rightTree I.mul)))
        (P.glue D hD₀ (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)) RibbonGen₁.a
          ((i, j), l) (i, (j, l)) y (P.symVec (.assoc A A A) ((i, j), l)) g) =
      Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
        (Y := κ.obj ∘ letterColour A y) rfl (letterColour_regroup κ.dual i j l) g := by
  have hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ ((A.tensor A).tensor A))
      (wordCurve A₀ (A.tensor (A.tensor A))) legRegroup.1) :=
    ⟨MarkedCurve.Correspondence.sumAssoc A₀ A₀ A₀⟩
  have hlet : hc.some.letters = Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter :=
    MarkedCurve.Correspondence.letters_eq hc.some (MarkedCurve.Correspondence.sumAssoc A₀ A₀ A₀)
      rfl (MarkedCurve.injective_point _)
  have hz : letterColour (A.tensor (A.tensor A)) (i, (j, l)) ∘ hc.some.letters =
      letterColour (A₀ := A₀) ((A.tensor A).tensor A) ((i, j), l) := by
    rw [hlet]
    exact funext fun x => by rcases x with (x | x) | x <;> rfl
  refine (P.value_glue_of_eq D hD₀ (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m))
    RibbonGen₁.a (g₀ := (Model.rightTree I.mul)) (by rfl) rfl
    (U.movedPiece (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A)) legRegroup hc)
    (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m))) rfl (h :=
      (BordismB.readIn (M' := circles ((A.tensor A).tensor A))
        (M := circles (A.tensor (A.tensor A))) (N := circles A) (Model.rightTree I.mul)
        legRegroup)) Q
    (absorbDiffeo (X' := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
        ((A.tensor A).tensor A)))
      (X := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor (A.tensor A))))
      (Y := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) A)) legRegroup
      (Model.rightTree I.mul))
    HEq.rfl ((i, j), l) (i, (j, l)) y
    (U.moved (a := (A.tensor A).tensor A) (b := A.tensor (A.tensor A)) legRegroup hc hz)
    (fun Ps hPs => by
      obtain rfl := eq_of_heq hPs
      exact heq_of_eq (P.symVec_assoc D U hsym hc i j l hz)) g HEq.rfl).trans ?_
  have hmono : ∀ u v, (wordCurve A₀ ((A.tensor A).tensor A)).letter u =
      (wordCurve A₀ ((A.tensor A).tensor A)).letter v → u < v →
        hc.some.ends.e u < hc.some.ends.e v := fun u v hl' h => by
    rw [MarkedCurve.Correspondence.ends_eq hc.some
      (MarkedCurve.Correspondence.sumAssoc A₀ A₀ A₀) rfl]
    exact MarkedCurve.Correspondence.keepsOrder_sumAssoc A₀ A₀ A₀ u v hl' h
  have hu : ∀ (Q : Piece (wordCurve A₀ ((A.tensor A).tensor A)) (wordCurve A₀ A)
      (BordismB.readIn (M' := circles ((A.tensor A).tensor A))
        (M := circles (A.tensor (A.tensor A))) (N := circles A) (Model.rightTree I.mul)
        legRegroup))
      (x : colourSpace r κ (a := (A.tensor A).tensor A) (b := A) Q ((i, j), l) y),
      (Piece.seamPiece (a := (A.tensor A).tensor A) (b := (A.tensor A).tensor A) (c := A)
          (U.piece ((A.tensor A).tensor A)) Q).value k r D Q (κ.obj ∘ letterColour A y)
        (κ.dual ∘ letterColour ((A.tensor A).tensor A) ((i, j), l))
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles ((A.tensor A).tensor A)))
          (BordismB.readIn (M' := circles ((A.tensor A).tensor A))
            (M := circles (A.tensor (A.tensor A))) (N := circles A) (Model.rightTree I.mul)
            legRegroup)).trans
          (leftUnitDiffeo (BordismB.readIn (M' := circles ((A.tensor A).tensor A))
            (M := circles (A.tensor (A.tensor A))) (N := circles A) (Model.rightTree I.mul)
            legRegroup) 1 one_pos)))
        (Piece.seamGlue (a := (A.tensor A).tensor A) (b := (A.tensor A).tensor A) (c := A)
          (U.piece ((A.tensor A).tensor A)) Q ((i, j), l) ((i, j), l) y
          (U.vec ((A.tensor A).tensor A) ((i, j), l)) x) = x := by
    intro Q x
    obtain ⟨gA, gR, hJ⟩ := Piece.exists_isPrismPiece_seamPiece
      (U.piece ((A.tensor A).tensor A))
      (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a))
    have h₀ := fun v => P.value_unitIn D t₂ U hD₀ hsym (a := (A.tensor A).tensor A) (b := A)
      ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a)
      ((i, j), l) y (hright ((i, j), l) y)
      (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a))
      hJ v
    have p : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x)
        ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a))
        (BordismB.readIn (M' := circles ((A.tensor A).tensor A))
          (M := circles (A.tensor (A.tensor A))) (N := circles A) (Model.rightTree I.mul)
          legRegroup) :=
      absorbDiffeo (X' := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
          ((A.tensor A).tensor A)))
        (X := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor (A.tensor A))))
        (Y := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) A)) legRegroup
        (Model.rightTree I.mul)
    delta Piece.seamGlue Piece.seamGlued
    have key := Piece.value_unitIn_of_diffeo D hD₀ (a := (A.tensor A).tensor A) (b := A) p
      (U.piece ((A.tensor A).tensor A))
      (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m)).comp RibbonGen₁.a))
      Q hJ
      (Piece.exists_isPrismPiece_seamPiece (a := (A.tensor A).tensor A)
        (b := (A.tensor A).tensor A) (c := A) (U.piece ((A.tensor A).tensor A))
        Q).choose_spec.choose_spec
      ((i, j), l) y (U.vec ((A.tensor A).tensor A) ((i, j), l))
      (fun v => by with_reducible exact h₀ v) x
    with_reducible exact key
  refine Eq.trans ?_ (U.value_absorb_seamGlue D (a := (A.tensor A).tensor A)
    (b := A.tensor (A.tensor A)) (c := A) legRegroup (Model.rightTree I.mul) hc hmono hD₀
    (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one A).tensor RibbonGen₁.m))) Q
    (ea := (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm) (by rw [hlet]; rfl) RQ hfaces hpt
    ((i, j), l) (i, (j, l)) y hz (letterColour_regroup κ.dual i j l)
    (by have h := hu Q; with_reducible exact h) g)
  delta seamedDiffeo
  with_reducible rfl

end ShortProofs.TuraevViroExtended.Pieces

end
