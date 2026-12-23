/-
The naturality of the unitors in the state-sum system of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumNaturality
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitEmpty

/-!
# Naturality of the unitors

The vector of the identity of the empty word is the state without vertices when the vectors of the
structure symbols are moved units.  So its union with a vector is that vector up to the unitors, and
a system of pieces that carries squares has natural unitors.

## Main results

* `PieceChoice.coe_symVec_id_unit`: the vector of the identity of the empty word.
* `PieceChoice.leftUnitNat_system`, `rightUnitNat_system`: **the unitors are natural.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open PreAbstractSimplicialComplex StringNet
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    IsDiffeoClass (t₂ e))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {a b : FreeMonoidalCategory PUnit.{1}}


namespace UnitVectors

variable {D} {hD₀}

omit [Unique A₀.Letter] in
/-- **The moved units of the empty word are the states.** -/
theorem IsUnit.coe_moved_unit {U : UnitVectors A₀ r κ} (hU : UnitVectors.IsUnit D hD₀ U)
    (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) .unit)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) .unit))
    (hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ .unit) (wordCurve A₀ .unit) φ.1))
    [IsEmpty (Fin (U.piece .unit).surface.triangulation.numVertices)]
    [IsEmpty (Fin (U.movedPiece φ hc).surface.triangulation.numVertices)]
    {X Y : WordColour κ.Colour .unit}
    (hY : letterColour .unit Y ∘ hc.some.letters = letterColour (A₀ := A₀) .unit X) :
    (U.moved φ hc hY).1 = emptyState k (U.movedPiece φ hc).surface.closure
      (Sum.elim (κ.obj ∘ letterColour .unit Y) (κ.dual ∘ letterColour .unit X)) :=
  (Piece.coe_moveVector_smul_emptyState k ⟨r.1, r.2.1⟩ r.2.2.1 (U.isRelabelling_movedPiece φ hc)
    (Y₀ := κ.obj ∘ letterColour .unit X) (X₀ := κ.dual ∘ letterColour .unit X)
    (Y := κ.obj ∘ letterColour .unit Y) (X := κ.dual ∘ letterColour .unit X)
    (congrArg (κ.obj ∘ ·) hY).symm rfl 1 (U.vec .unit X)
    ((hU.coe_vec_unit k D X).trans (one_smul k _).symm)).trans (one_smul k _)

end UnitVectors

namespace PieceChoice

variable {U : UnitVectors A₀ r κ} (hU : UnitVectors.IsUnit D hD₀ U)
  (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (X : WordColour κ.Colour a), P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)

/-- The identity of the empty word has no points. -/
instance isEmpty_id_unit : IsEmpty (valueBordism (fun _ : PUnit.{1} => circle) m
    (BinarySentence.id .unit)).carrier :=
  UnitVectors.isEmpty_cylinder_unit

include hU hsym in
omit [Unique A₀.Letter] in
set_option maxHeartbeats 800000 in
-- the cylinder of the empty word is compared with the value of its identity
/-- **The vector of the identity of the empty word is the state.** -/
theorem coe_symVec_id_unit
    [IsEmpty (Fin (P.piece (BinarySentence.id .unit)).surface.triangulation.numVertices)] :
    (P.symVec (.id .unit) PUnit.unit).1 =
      emptyState k (P.piece (BinarySentence.id .unit)).surface.closure
        (Sum.elim (κ.obj ∘ letterColour .unit PUnit.unit)
          (κ.dual ∘ letterColour .unit PUnit.unit)) := by
  have : IsEmpty (Fin (U.piece .unit).surface.triangulation.numVertices) :=
    @Piece.isEmpty_vertices _ _ UnitVectors.isEmpty_cylinder_unit
      (U.piece .unit).surface.triangulation
  have hφ : IsEmpty (BordismB.ofDiffeo
      (structuralTight (fun _ : PUnit.{1} => circle) (BinarySentence.id (G₁ := G₁) .unit) trivial).1
      (structuralTight (fun _ : PUnit.{1} => circle)
        (BinarySentence.id (G₁ := G₁) .unit) trivial).2).carrier :=
    UnitVectors.isEmpty_cylinder_unit
  have : IsEmpty (Fin (U.movedPiece
      (structuralTight (fun _ : PUnit.{1} => circle) (BinarySentence.id (G₁ := G₁) .unit) trivial)
      ⟨structuralCorrespondence (BinarySentence.id (G₁ := G₁) .unit)
        trivial⟩).surface.triangulation.numVertices) :=
    @Piece.isEmpty_vertices _ _ hφ (U.movedPiece _ _).surface.triangulation
  refine (congrArg Subtype.val (hsym (.id .unit) PUnit.unit)).trans ?_
  refine Piece.coe_value_emptyState k r D hD₀ (U.movedPiece
      (structuralTight (fun _ : PUnit.{1} => circle) (BinarySentence.id (G₁ := G₁) .unit) trivial)
      ⟨structuralCorrespondence (BinarySentence.id (G₁ := G₁) .unit) trivial⟩)
    (P.piece (BinarySentence.id .unit))
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m (BinarySentence.id .unit) trivial).symm _ _
    (U.moved _ _ (letterColour_some (BinarySentence.id (G₁ := G₁) .unit) trivial PUnit.unit)) ?_
  exact hU.coe_moved_unit _ _ _

include ht hU hsym in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- the piece of the tensor product is compared with a union through its carrier
/-- **The left unitor is natural.** -/
theorem leftUnitNat_system (hsq : P.CarriesSquares D hD₀) (f : BinarySentence G₁ a b)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
    (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSym (.leftUnitNat f)) (PUnit.unit, X) Y
        ((P.system D hD₀ t₂).glue f (.word (.sym (.leftUnitor a))) (PUnit.unit, X) X Y
          ((P.system D hD₀ t₂).symVec (.leftUnitor a) (PUnit.unit, X)) v) =
      (P.system D hD₀ t₂).glue (.word (.sym (.leftUnitor b))) ((BinarySentence.id .unit).tensor f)
        (PUnit.unit, X) (PUnit.unit, Y) Y
        ((P.system D hD₀ t₂).union (BinarySentence.id .unit) f PUnit.unit PUnit.unit X Y
          ((P.system D hD₀ t₂).symVec (.id .unit) PUnit.unit) v)
        ((P.system D hD₀ t₂).symVec (.leftUnitor b) (PUnit.unit, Y)) := by
  have : IsEmpty (Fin (P.piece (BinarySentence.id .unit)).surface.triangulation.numVertices) :=
    @Piece.isEmpty_vertices _ _ isEmpty_id_unit
      (P.piece (BinarySentence.id .unit)).surface.triangulation
  have h := Piece.IsUnion.exists_left_moveVector k ⟨r.1, r.2.1⟩ r.2.2.1
    (P.isUnion (BinarySentence.id .unit) f)
  refine h.elim fun σ h => h.elim fun R h => ?_
  have hm := @h.2.2.2 (κ.obj ∘ letterColour .unit PUnit.unit) (κ.obj ∘ letterColour b Y)
    (κ.dual ∘ letterColour .unit PUnit.unit) (κ.dual ∘ letterColour a X)
    (funext fun j => by rcases j with j | j; exacts [isEmptyElim j, rfl])
    (funext fun j => by rcases j with j | j; exacts [isEmptyElim j, rfl])
    (P.symVec (.id .unit) PUnit.unit) (P.coe_symVec_id_unit D hD₀ hU hsym) v
  have hX : κ.dual ∘ letterColour (A₀ := A₀) (FreeMonoidalCategory.unit.tensor a) (PUnit.unit, X) =
      (κ.dual ∘ letterColour a X) ∘ Equiv.emptySum (wordCurve A₀ .unit).Letter _ :=
    funext fun j => by rcases j with j | j; exacts [isEmptyElim j, rfl]
  have hY : κ.obj ∘ letterColour (A₀ := A₀) (FreeMonoidalCategory.unit.tensor b) (PUnit.unit, Y) =
      (κ.obj ∘ letterColour b Y) ∘ Equiv.emptySum (wordCurve A₀ .unit).Letter _ :=
    funext fun j => by rcases j with j | j; exacts [isEmptyElim j, rfl]
  have hc := Piece.moveVector_rangeCast ⟨r.1, r.2.1⟩ R
    (comp_letterColour_tensor κ.obj (a := .unit) PUnit.unit Y)
    (comp_letterColour_tensor κ.dual (a := .unit) PUnit.unit X) rfl rfl _ _ hY hX hm
  refine P.act_of_carriesSquares D t₂ ht hD₀ hsq (.leftUnitor a) (.leftUnitor b)
    ((BinarySentence.id .unit).tensor f) f (.leftUnitNat f)
    (emptyHomSum ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f))
    (isOver_emptyHomSum _) (inv_evalSymbol₂_leftUnitNat m f)
    (fun _ p => by rcases p with p | p; exacts [isEmptyElim p, rfl])
    (U := P.united (BinarySentence.id .unit) f) (V := P.piece f) (σ := σ)
    (ea := Equiv.emptySum _ _) (eb := Equiv.emptySum _ _) (X := (PUnit.unit, X)) (X' := X)
    (Y := (PUnit.unit, Y)) (Y' := Y) (p := P.symVec (.leftUnitor a) (PUnit.unit, X))
    (q := P.symVec (.leftUnitor b) (PUnit.unit, Y))
    (u := Piece.rangeCast k (P.united (BinarySentence.id .unit) f).surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj (a := .unit) PUnit.unit Y)
          (comp_letterColour_tensor κ.dual (a := .unit) PUnit.unit X))
        ((P.isUnion (BinarySentence.id .unit) f).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _
          (P.symVec (.id .unit) PUnit.unit ⊗ₜ v))) (u' := v)
    rfl rfl R h.1 h.2.1 h.2.2.1 rfl rfl hX hY ?_ ?_ ?_
  · refine Eq.trans ?_ (Eq.trans hc (Piece.rangeCast_rfl ⟨r.1, r.2.1⟩ _ _))
    exact DFunLike.congr rfl (DFunLike.congr rfl (by rfl))
  · exact (P.unionEquiv_tmul D hD₀ (BinarySentence.id .unit) f PUnit.unit PUnit.unit X Y
      (P.symVec (.id .unit) PUnit.unit) v).symm
  · exact Piece.value_ofDiffeo_refl D hD₀ (P.piece f) X Y v

include ht hU hsym in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- the piece of the tensor product is compared with a union through its carrier
/-- **The right unitor is natural.** -/
theorem rightUnitNat_system (hsq : P.CarriesSquares D hD₀) (f : BinarySentence G₁ a b)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
    (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSym (.rightUnitNat f)) X (Y, PUnit.unit)
        ((P.system D hD₀ t₂).glue (f.tensor (BinarySentence.id .unit))
          (.word (.sym (.rightUnitor a))) X (X, PUnit.unit) (Y, PUnit.unit)
          ((P.system D hD₀ t₂).symVec (.rightUnitor a) X)
          ((P.system D hD₀ t₂).union f (BinarySentence.id .unit) X Y PUnit.unit PUnit.unit v
            ((P.system D hD₀ t₂).symVec (.id .unit) PUnit.unit))) =
      (P.system D hD₀ t₂).glue (.word (.sym (.rightUnitor b))) f X Y (Y, PUnit.unit) v
        ((P.system D hD₀ t₂).symVec (.rightUnitor b) Y) := by
  have : IsEmpty (Fin (P.piece (BinarySentence.id .unit)).surface.triangulation.numVertices) :=
    @Piece.isEmpty_vertices _ _ isEmpty_id_unit
      (P.piece (BinarySentence.id .unit)).surface.triangulation
  have h := Piece.IsUnion.exists_right_moveVector k ⟨r.1, r.2.1⟩ r.2.2.1
    (P.isUnion f (BinarySentence.id .unit))
  refine h.elim fun σ h => h.elim fun R h => ?_
  have hm := @h.2.2.2 (κ.obj ∘ letterColour .unit PUnit.unit) (κ.obj ∘ letterColour b Y)
    (κ.dual ∘ letterColour .unit PUnit.unit) (κ.dual ∘ letterColour a X) rfl rfl
    (P.symVec (.id .unit) PUnit.unit) (P.coe_symVec_id_unit D hD₀ hU hsym) v
  have hX : κ.dual ∘ letterColour (A₀ := A₀) a X =
      (κ.dual ∘ letterColour (a.tensor FreeMonoidalCategory.unit) (X, PUnit.unit)) ∘
        (Equiv.sumEmpty _ (wordCurve A₀ .unit).Letter).symm := rfl
  have hY : κ.obj ∘ letterColour (A₀ := A₀) b Y =
      (κ.obj ∘ letterColour (b.tensor FreeMonoidalCategory.unit) (Y, PUnit.unit)) ∘
        (Equiv.sumEmpty _ (wordCurve A₀ .unit).Letter).symm := rfl
  have hc := Piece.moveVector_rangeCast ⟨r.1, r.2.1⟩ R rfl rfl
    (comp_letterColour_tensor κ.obj (b := .unit) Y PUnit.unit)
    (comp_letterColour_tensor κ.dual (b := .unit) X PUnit.unit) _ _ hY hX hm
  refine P.act_of_carriesSquares D t₂ ht hD₀ hsq (.rightUnitor a) (.rightUnitor b) f
    (f.tensor (BinarySentence.id .unit)) (.rightUnitNat f)
    (homSumEmpty (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
      (valueBordism (fun _ : PUnit.{1} => circle) m f)).symm
    (isCellMap_symm (isOver_homSumEmpty _)) (inv_evalSymbol₂_rightUnitNat m f)
    (fun _ _ => rfl)
    (U := P.piece f) (V := P.united f (BinarySentence.id .unit)) (σ := σ)
    (ea := (Equiv.sumEmpty _ _).symm) (eb := (Equiv.sumEmpty _ _).symm) (X := X)
    (X' := (X, PUnit.unit)) (Y := Y) (Y' := (Y, PUnit.unit)) (p := P.symVec (.rightUnitor a) X)
    (q := P.symVec (.rightUnitor b) Y) (u := v)
    (u' := Piece.rangeCast k (P.united f (BinarySentence.id .unit)).surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj (b := .unit) Y PUnit.unit)
          (comp_letterColour_tensor κ.dual (b := .unit) X PUnit.unit))
        ((P.isUnion f (BinarySentence.id .unit)).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _
          (v ⊗ₜ P.symVec (.id .unit) PUnit.unit)))
    rfl rfl R h.1 h.2.1 h.2.2.1 rfl rfl hX hY ?_ ?_ ?_
  · refine Eq.trans ?_ (Eq.trans hc ?_)
    · exact DFunLike.congr rfl (Piece.rangeCast_rfl ⟨r.1, r.2.1⟩ _ _).symm
    · exact DFunLike.congr rfl (by rfl)
  · exact Piece.value_ofDiffeo_refl D hD₀ (P.piece f) X Y v
  · exact (P.unionEquiv_tmul D hD₀ f (BinarySentence.id .unit) X Y PUnit.unit PUnit.unit v
      (P.symVec (.id .unit) PUnit.unit)).symm

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
