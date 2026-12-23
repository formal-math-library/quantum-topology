/-
The unit laws at pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AbsorbedUnit
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValue
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.TreeModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralVectors

/-!
# Units are absorbed on the pieces of sentences

A piece moved along the identity carries the values of the identity class.  So, when the structure
symbols carry moved units and gluing with the vector of an identity sentence is undone by the unit
isomorphisms, a unit glued to any piece of the value of a sentence is absorbed by the squeeze.

## Main results

* `Piece.value_eq_moveVector`: values of the identity are moves along the identity.
* `PieceChoice.value_unitIn`, `PieceChoice.value_unitOut`: **units are absorbed.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped Manifold ContDiff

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

/-- **The value of the identity class is the move along the identity.** -/
theorem Piece.value_eq_moveVector {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f : BordismB M N} {P P' : Piece A B f}
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices}
    (hD₀ : D.1 ≠ 0) {ea : A.Letter ≃ A.Letter} {eb : B.Letter ≃ B.Letter}
    (hea : ea = Equiv.refl _) (heb : eb = Equiv.refl _)
    (R : IsRelabelling P.surface.closure P'.surface.closure σ (eb.sumCongr ea))
    (hfaces : ∀ s, s.image σ ∈ P'.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hpt : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P'.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P'.surface.triangulation.numVertices → ℝ) (σ u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P'.surface.triangulation.toHomeomorph x' = P.surface.triangulation.toHomeomorph x)
    {Y : B.Letter → Center C} {X : A.Letter → Center C} (hY : Y = Y ∘ eb) (hX : X = X ∘ ea)
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    P.value k r D P' Y X (Class.ofDiffeo (CollarDiffeo.refl f)) x =
      Piece.moveVector k ⟨r.1, r.2.1⟩ R hY hX x := by
  subst hea heb
  have hid : BordismB.IsOver (S := f) (T := f) (ClosedOrientedManifold.OrientedDiffeo.refl M).1
      (ClosedOrientedManifold.OrientedDiffeo.refl N).1 (Diffeomorph.refl _ _ _) :=
    ⟨(CollarDiffeo.refl f).preserves, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := Piece.value_moveVector k r D (P := P) (P₁ := P) (Q := P) (Q₁ := P') hid hid
    Piece.isRelabelling_self (fun s => by simp) (fun y y' h => congrArg _ (Subtype.ext (funext h)))
    R hfaces hpt (fun j d _ => Iff.rfl) hD₀ (CollarDiffeo.refl f) (CollarDiffeo.refl f)
    (fun _ => rfl) (Y := Y) (X := X) rfl rfl x
  refine (congrArg (P.value k r D P' Y X (Class.ofDiffeo (CollarDiffeo.refl f)))
    (Piece.moveVector_self k r Y X x).symm).trans (h.trans (congrArg _ ?_))
  exact (LinearMap.congr_fun ((congrArg (P.value k r D P Y X) (Class.ofDiffeo_refl f)).trans
    (Piece.value_refl k r D P Y X hD₀)) x)

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (U : UnitVectors A₀ r κ) (hD₀ : D.1 ≠ 0)
  (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (X : WordColour κ.Colour a),
    P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
  {a b : FreeMonoidalCategory PUnit.{1}}

set_option maxHeartbeats 1000000 in
-- the moved unit is compared with the unit through two cylinders
include hD₀ hsym in
omit [Unique A₀.Letter] in
/-- The vector of an identity sentence is the unit, read by the identity class. -/
theorem PieceChoice.symVec_id (a : FreeMonoidalCategory PUnit.{1}) (X : WordColour κ.Colour a) :
    P.symVec (.id a) X = (U.piece a).value k r D (P.piece (BinarySentence.id a))
      (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
      (Class.id (BordismB.cylinder (circles a))) (U.vec a X) := by
  let φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a) := Tight.refl _
  let hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ a) φ.1) :=
    ⟨structuralCorrespondence (.word (.sym (.id a)) : BinarySentence G₁ a a) trivial⟩
  have hY : letterColour a X ∘ hc.some.letters = letterColour (A₀ := A₀) a X :=
    letterColour_some (.word (.sym (.id a)) : BinarySentence G₁ a a) trivial X
  have hlet : hc.some.letters = Equiv.refl _ :=
    MarkedCurve.Correspondence.letters_eq hc.some (MarkedCurve.Correspondence.refl _) rfl
      (MarkedCurve.injective_point _)
  have hmoved : U.moved φ hc hY = (U.piece a).value k r D (U.movedPiece φ hc)
      (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles a)))) (U.vec a X) :=
    (Piece.value_eq_moveVector D (P := U.piece a) (P' := U.movedPiece φ hc) hD₀ rfl hlet
      (U.isRelabelling_movedPiece φ hc) (U.mem_faces_movedPiece φ hc)
      (fun x x' h => U.point_movedPiece φ hc x x' h) (congrArg (κ.obj ∘ ·) hY).symm rfl
      (U.vec a X)).symm
  have hsd : Class.ofDiffeo (structuralDiffeo (fun _ : PUnit.{1} => circle) m
      (.word (.sym (.id a))) trivial).symm = Class.id (BordismB.cylinder (circles a)) := by
    have h : Class.ofDiffeo (structuralDiffeo (fun _ : PUnit.{1} => circle) m
        (.word (.sym (.id a))) trivial) = Class.id (BordismB.cylinder (circles a)) :=
      (structuralMark_hom _ _ _ _).symm
    exact (Class.vcomp_id _).symm.trans ((congrArg (Class.vcomp _) h.symm).trans
      ((Class.vcomp_ofDiffeo _ _).trans ((congrArg Class.ofDiffeo
        (CollarDiffeo.ext fun x => CollarDiffeo.apply_symm_apply _ x)).trans
          (Class.ofDiffeo_refl _))))
  refine (hsym (.id a) X).trans ?_
  show (U.movedPiece φ hc).value k r D (P.piece (BinarySentence.id a))
      (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (structuralDiffeo (fun _ : PUnit.{1} => circle) m
        (.word (.sym (.id a))) trivial).symm) (U.moved φ hc hY) = _
  rw [hmoved]
  refine (Piece.value_comp k r D (U.piece a) (U.movedPiece φ hc) (P.piece (BinarySentence.id a))
    _ _ hD₀ _ _ _).trans ?_
  exact congrArg (fun c => (U.piece a).value k r D (P.piece (BinarySentence.id a))
    (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X) c (U.vec a X))
    ((Class.vcomp_ofDiffeo _ _).symm.trans ((congrArg₂ Class.vcomp (Class.ofDiffeo_refl _)
      hsd).trans (Class.id_vcomp _)))

set_option maxHeartbeats 1600000 in
-- the glued pieces are compared with those of the composite
include hD₀ hsym in
/-- **A unit at the incoming end of a piece of a sentence is absorbed.** -/
theorem PieceChoice.value_unitIn (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b)
    (hlaw : ∀ v : (P.system D hD₀ t₂).space s X Y,
      (P.system D hD₀ t₂).act (.ofSym (.rightUnitComp s)) X Y
        ((P.system D hD₀ t₂).glue s (BinarySentence.id a) X X Y
          ((P.system D hD₀ t₂).symVec (.id a) X) v) = v)
    (PF : Piece (wordCurve A₀ a) (wordCurve A₀ b) (valueBordism (fun _ : PUnit.{1} => circle) m s))
    {J : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.glue (BordismB.glue
      (BordismB.cylinder (circles a)) (BordismB.cylinder (circles a)))
        (valueBordism (fun _ : PUnit.{1} => circle) m s))}
    {gA : Fin (U.piece a).T.numVertices → Fin J.T.numVertices}
    {gR : Fin PF.T.numVertices → Fin J.T.numVertices}
    (hJ : Piece.IsPrismPiece J (U.piece a) PF (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles a))) gA gR)
    (x : colourSpace r κ PF X Y) :
    J.value k r D PF (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a))
          (valueBordism (fun _ : PUnit.{1} => circle) m s)).trans
            (leftUnitDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s) 1 one_pos)))
        ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
            (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
            (fun j => κ.pairing (letterColour a X j)) (U.vec a X) x) = x := by
  let F := valueBordism (fun _ : PUnit.{1} => circle) m s
  let sid : BinarySentence G₁ a a := BinarySentence.id a
  obtain ⟨gA', gR', hR', e⟩ := P.exists_glued_eq s sid
  let Φ : CollarDiffeo (BordismB.glue (BordismB.glue (BordismB.cylinder (circles a))
      (BordismB.cylinder (circles a))) F) (BordismB.glue (BordismB.glue
        (valueBordism (fun _ : PUnit.{1} => circle) m sid) (BordismB.cylinder (circles a))) F) :=
    CollarDiffeo.refl _
  have key := Piece.IsPrismPiece.value_glue.{0} k r D hJ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl rfl
    (CollarDiffeo.refl (BordismB.cylinder (circles a))) (CollarDiffeo.refl F) Φ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD₀
    (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X) (κ.obj ∘ letterColour a X)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour a X j)) (U.vec a X) x
  have hv : (U.piece a).value k r D (P.piece sid) (κ.obj ∘ letterColour a X)
      (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles a)))) (U.vec a X) =
        P.symVec (.id a) X :=
    (LinearMap.congr_fun (congrArg ((U.piece a).value k r D (P.piece sid) _ _)
      (Class.ofDiffeo_refl _)) _).trans (P.symVec_id D U hD₀ hsym a X).symm
  let v := PF.value k r D (P.piece s) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo (CollarDiffeo.refl F)) x
  have hglue : J.value k r D (P.joined s sid) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo Φ)
      ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
        r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
          (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
          (fun j => κ.pairing (letterColour a X j)) (U.vec a X) x) =
      P.joinedGlue s sid X X Y (P.symVec (.id a) X) v := by
    refine key.trans ?_
    refine Eq.trans ?_ (congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece sid) (P.piece s)
      (P.joined s sid) => G.glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
        (fun j => κ.pairing (letterColour a X j)) (P.symVec (.id a) X) v) e.symm)
    rw [← hv]
  let lu := leftUnitDiffeo F 1 one_pos
  have hact : (P.piece (s.comp sid)).value k r D (P.piece s) (κ.obj ∘ letterColour b Y)
      (κ.dual ∘ letterColour a X) (Class.ofDiffeo lu)
      ((P.joined s sid).value k r D (P.piece (s.comp sid)) (κ.obj ∘ letterColour b Y)
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo (seamDiffeo _ F))
        (P.joinedGlue s sid X X Y (P.symVec (.id a) X) v)) = v := by
    have hc : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        (.ofSym (.rightUnitComp s)) = Class.ofDiffeo lu :=
      show (Bicategory.leftUnitor
        ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)).hom = _ from rfl
    exact (LinearMap.congr_fun (congrArg ((P.piece (s.comp sid)).value k r D (P.piece s)
      (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)) hc.symm) _).trans (hlaw v)
  rw [← hglue] at hact
  let sd := seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m sid) F
  have hact' := ((Piece.value_comp k r D J (P.piece (s.comp sid)) (P.piece s) _ _ hD₀
    (Φ.trans sd) lu _).symm.trans ((congrArg ((P.piece (s.comp sid)).value k r D (P.piece s)
      _ _ (Class.ofDiffeo lu)) (Piece.value_comp k r D J (P.joined s sid) (P.piece (s.comp sid))
        _ _ hD₀ Φ sd _).symm).trans hact))
  refine Eq.trans ?_ (Piece.value_symm_value k r D PF (P.piece s) _ _ hD₀ (CollarDiffeo.refl F) x)
  refine Eq.trans ?_ (congrArg ((P.piece s).value k r D PF _ _
    (Class.ofDiffeo (CollarDiffeo.refl F).symm)) hact')
  refine Eq.trans ?_ (Piece.value_comp k r D J (P.piece s) PF _ _ hD₀ _ _ _).symm
  refine congrArg (fun c => J.value k r D PF (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    c _) ?_
  refine (Class.vcomp_ofDiffeo (seamedDiffeo _ _) _).symm.trans
    ((congrArg (fun c => Class.vcomp c _) (ofDiffeo_seamedDiffeo _ F)).trans
      ((Class.vcomp_ofDiffeo _ _).trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))))

set_option maxHeartbeats 1600000 in
-- the glued pieces are compared with those of the composite
include hD₀ hsym in
/-- **A unit at the outgoing end of a piece of a sentence is absorbed.** -/
theorem PieceChoice.value_unitOut (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b)
    (hlaw : ∀ v : (P.system D hD₀ t₂).space s X Y,
      (P.system D hD₀ t₂).act (.ofSym (.leftUnitComp s)) X Y
        ((P.system D hD₀ t₂).glue (BinarySentence.id b) s X Y Y v
          ((P.system D hD₀ t₂).symVec (.id b) Y)) = v)
    (PF : Piece (wordCurve A₀ a) (wordCurve A₀ b) (valueBordism (fun _ : PUnit.{1} => circle) m s))
    {J : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.glue (BordismB.glue
      (valueBordism (fun _ : PUnit.{1} => circle) m s) (BordismB.cylinder (circles b)))
        (BordismB.cylinder (circles b)))}
    {gA : Fin PF.T.numVertices → Fin J.T.numVertices}
    {gR : Fin (U.piece b).T.numVertices → Fin J.T.numVertices}
    (hJ : Piece.IsPrismPiece J PF (U.piece b) (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR)
    (x : colourSpace r κ PF X Y) :
    J.value k r D PF (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
          (BordismB.cylinder (circles b))).trans
            (rightUnitDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s) 1 one_pos)))
        ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour b Y)
            (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
            (fun j => κ.pairing (letterColour b Y j)) x (U.vec b Y)) = x := by
  let F := valueBordism (fun _ : PUnit.{1} => circle) m s
  let sid : BinarySentence G₁ b b := BinarySentence.id b
  obtain ⟨gA', gR', hR', e⟩ := P.exists_glued_eq sid s
  let Φ : CollarDiffeo (BordismB.glue (BordismB.glue F (BordismB.cylinder (circles b)))
      (BordismB.cylinder (circles b))) (BordismB.glue (BordismB.glue F
        (BordismB.cylinder (circles b))) (valueBordism (fun _ : PUnit.{1} => circle) m sid)) :=
    CollarDiffeo.refl _
  have key := Piece.IsPrismPiece.value_glue.{0} k r D hJ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl rfl
    (CollarDiffeo.refl F) (CollarDiffeo.refl (BordismB.cylinder (circles b))) Φ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD₀
    (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour b Y) (κ.obj ∘ letterColour b Y)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b Y j)) x (U.vec b Y)
  have hv : (U.piece b).value k r D (P.piece sid) (κ.obj ∘ letterColour b Y)
      (κ.dual ∘ letterColour b Y)
      (Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles b)))) (U.vec b Y) =
        P.symVec (.id b) Y :=
    (LinearMap.congr_fun (congrArg ((U.piece b).value k r D (P.piece sid) _ _)
      (Class.ofDiffeo_refl _)) _).trans (P.symVec_id D U hD₀ hsym b Y).symm
  let v := PF.value k r D (P.piece s) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo (CollarDiffeo.refl F)) x
  have hglue : J.value k r D (P.joined sid s) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo Φ)
      ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
        r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour b Y)
          (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
          (fun j => κ.pairing (letterColour b Y j)) x (U.vec b Y)) =
      P.joinedGlue sid s X Y Y v (P.symVec (.id b) Y) := by
    refine key.trans ?_
    refine Eq.trans ?_ (congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece s) (P.piece sid)
      (P.joined sid s) => G.glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour b Y)
        (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (fun j => κ.pairing (letterColour b Y j)) v (P.symVec (.id b) Y)) e.symm)
    rw [← hv]
  let ru := rightUnitDiffeo F 1 one_pos
  let sd := seamDiffeo F (valueBordism (fun _ : PUnit.{1} => circle) m sid)
  have hact : (P.piece (sid.comp s)).value k r D (P.piece s) (κ.obj ∘ letterColour b Y)
      (κ.dual ∘ letterColour a X) (Class.ofDiffeo ru)
      ((P.joined sid s).value k r D (P.piece (sid.comp s)) (κ.obj ∘ letterColour b Y)
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo sd)
        (P.joinedGlue sid s X Y Y v (P.symVec (.id b) Y))) = v := by
    have hc : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        (.ofSym (.leftUnitComp s)) = Class.ofDiffeo ru :=
      show (Bicategory.rightUnitor
        ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)).hom = _ from rfl
    exact (LinearMap.congr_fun (congrArg ((P.piece (sid.comp s)).value k r D (P.piece s)
      (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)) hc.symm) _).trans (hlaw v)
  rw [← hglue] at hact
  have hact' := ((Piece.value_comp k r D J (P.piece (sid.comp s)) (P.piece s) _ _ hD₀
    (Φ.trans sd) ru _).symm.trans ((congrArg ((P.piece (sid.comp s)).value k r D (P.piece s)
      _ _ (Class.ofDiffeo ru)) (Piece.value_comp k r D J (P.joined sid s) (P.piece (sid.comp s))
        _ _ hD₀ Φ sd _).symm).trans hact))
  refine Eq.trans ?_ (Piece.value_symm_value k r D PF (P.piece s) _ _ hD₀ (CollarDiffeo.refl F) x)
  refine Eq.trans ?_ (congrArg ((P.piece s).value k r D PF _ _
    (Class.ofDiffeo (CollarDiffeo.refl F).symm)) hact')
  refine Eq.trans ?_ (Piece.value_comp k r D J (P.piece s) PF _ _ hD₀ _ _ _).symm
  refine congrArg (fun c => J.value k r D PF (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    c _) ?_
  refine (Class.vcomp_ofDiffeo (seamedDiffeo _ _) _).symm.trans
    ((congrArg (fun c => Class.vcomp c _) (ofDiffeo_seamedDiffeo F _)).trans
      ((Class.vcomp_ofDiffeo _ _).trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))))

end ShortProofs.TuraevViroExtended.Pieces

end
