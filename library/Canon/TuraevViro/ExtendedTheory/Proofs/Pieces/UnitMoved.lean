/-
Glued copies of a moved unit.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.CompanionSeam
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitVectors
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved

/-!
# Glued copies of a moved unit

Copies of a unit moved to two bordisms along compatible diffeomorphisms, glued along the seam and
read on a third, are the unit moved there.

## Main results

* `UnitVectors.IsUnit.value_seamGlue_moved`: **two moved units glue to a moved unit.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open MarkedCurve.Correspondence (KeepsOrder)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- The seam of two copies of the cylinder of a word, chosen from the unitors, has the class of
the two squeezes. -/
theorem ofDiffeo_cylinderSeam (w : FreeMonoidalCategory PUnit.{1}) :
    Class.ofDiffeo (cylinderSeam w) = Class.ofDiffeo (companionSeam
      (Tight.refl ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) w))
      (Tight.refl ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) w))) := by
  let c := BordismB.cylinder (circles w)
  have e : Class.ofDiffeo (exists_rightUnitorDiffeo c).choose =
      Class.ofDiffeo (rightUnitDiffeo c 1 one_pos) :=
    (exists_rightUnitorDiffeo c).choose_spec
  refine (Class.vcomp_ofDiffeo _ _).symm.trans ((congrArg₂ Class.vcomp ?_ e).trans
    (Class.vcomp_ofDiffeo _ _))
  exact (Class.hglue_ofDiffeo _ _).symm.trans
    ((congrArg (fun t => Class.hglue t (Class.ofDiffeo (CollarDiffeo.refl c))) e).trans
      (Class.hglue_ofDiffeo _ _))

namespace Piece

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C} {a b c : FreeMonoidalCategory PUnit.{1}}
  {f : BordismB (circles a) (circles b)}
  {g : BordismB (circles b) (circles c)} (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
  (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)

/-- The canonical gluing of a seam piece is that of its prism. -/
theorem seamGlued_eq :
    (seamGlued (r := r) P Q : Glued.{0} k ⟨r.1, r.2.1⟩ P Q (seamPiece P Q)) =
      (exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec.glued.{0}
        (isGluing_glueL_glueR f (BordismB.cylinder (circles b))) (isGluing_glueL_glueR _ g) rfl k
        ⟨r.1, r.2.1⟩ r.2.2.1 := by
  delta seamGlued
  rfl

/-- The gluing of two pieces, by the insertions of the prism. -/
theorem seamGlue_apply (X : WordColour κ.Colour a) (z : WordColour κ.Colour b)
    (Y : WordColour κ.Colour c) (x : colourSpace r κ P X z) (y : colourSpace r κ Q z Y) :
    seamGlue P Q X z Y x y =
      ((exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec.glued.{0}
          (isGluing_glueL_glueR f (BordismB.cylinder (circles b))) (isGluing_glueL_glueR _ g) rfl k
          ⟨r.1, r.2.1⟩ r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
        (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
        (fun j => κ.pairing (letterColour b z j)) x y := by
  refine Eq.trans (b := (seamGlued (r := r) P Q).glue (κ.obj ∘ letterColour c Y)
    (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
    (fun j => κ.pairing (letterColour b z j)) x y) ?_ ?_
  · delta seamGlue
    with_reducible rfl
  · exact congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ P Q (seamPiece P Q) =>
      G.glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
        (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) x y)
      (seamGlued_eq P Q)

/-- The product is the value of the seam on the glued vectors. -/
theorem selfGlue_apply {w : FreeMonoidalCategory PUnit.{1}}
    (R : Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w)))
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
    (X : WordColour κ.Colour w) (v v' : colourSpace r κ R X X) :
    R.selfGlue D hD₀ X v v' = (seamPiece R R).value k r D R (κ.obj ∘ letterColour w X)
      (κ.dual ∘ letterColour w X) (Class.ofDiffeo (cylinderSeam w))
      (seamGlue R R X X X v v') := by
  delta selfGlue
  exact (LinearMap.compr₂_apply _ _ _ _).trans (Piece.coe_valueEquiv k r D _ _ _ _ hD₀ _ _)

end Piece

namespace UnitVectors

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  {U : UnitVectors A₀ r κ} {a x y z : FreeMonoidalCategory PUnit.{1}}
  {α : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) x)}
  {β : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) y)}
  {γ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) z)}
  {cx : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ x) α.1}
  {cy : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ y) β.1}
  {cz : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ z) γ.1}
  {ex : (wordCurve A₀ a).Letter ≃ (wordCurve A₀ x).Letter} (hex : cx.letters = ex)
  (hcx : KeepsOrder cx) (hcy : KeepsOrder cy) (hcz : KeepsOrder cz)
  {f : BordismB (circles x) (circles y)} {g : BordismB (circles y) (circles z)}
  {h : BordismB (circles x) (circles z)}
  {pf : (BordismB.cylinder (circles a)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f.carrier}
  {pg : (BordismB.cylinder (circles a)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ g.carrier}
  {ph : (BordismB.cylinder (circles a)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ h.carrier}
  (hP : BordismB.IsOver α.1 β.1 pf) (hQ : BordismB.IsOver β.1 γ.1 pg)
  (hH : BordismB.IsOver α.1 γ.1 ph)
  {Φ : (BordismB.glue (BordismB.glue (BordismB.cylinder (circles a))
      (BordismB.cylinder (circles a))) (BordismB.cylinder (circles a))).carrier ≃ₘ^∞⟮𝓡∂ 2,
    𝓡∂ 2⟯ (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles y))) g).carrier}
  (hΦ : BordismB.IsOver α.1 γ.1 Φ)
  (hΦP : ∀ p, Φ (glueL _ _ (glueL _ _ p)) = glueL _ _ (glueL _ _ (pf p)))
  (hΦT : ∀ p, Φ (glueL _ _ (glueR (BordismB.cylinder (circles a))
      (BordismB.cylinder (circles a)) p)) =
    glueL _ _ (glueR _ _ (cylinderCongrDiffeomorph β.1 p)))
  (hΦQ : ∀ p, Φ (glueR _ _ p) = glueR _ _ (pg p))
  {q : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles y))) g) h}
  (hseam : ∀ p, q (Φ p) = ph (companionSeam (Tight.refl _) (Tight.refl _) p))
  {P : Piece (wordCurve A₀ x) (wordCurve A₀ y) f}
  {Q : Piece (wordCurve A₀ y) (wordCurve A₀ z) g}
  {H : Piece (wordCurve A₀ x) (wordCurve A₀ z) h}
  {σP : Fin (U.piece a).surface.triangulation.numVertices ≃
    Fin P.surface.triangulation.numVertices}
  {σQ : Fin (U.piece a).surface.triangulation.numVertices ≃
    Fin Q.surface.triangulation.numVertices}
  {σH : Fin (U.piece a).surface.triangulation.numVertices ≃
    Fin H.surface.triangulation.numVertices}
  (RP : IsRelabelling (U.piece a).surface.closure P.surface.closure σP
    (cy.letters.sumCongr ex))
  (hPfaces : ∀ s, s.image σP ∈ P.surface.triangulation.faces ↔
    s ∈ (U.piece a).surface.triangulation.faces)
  (hPpt : ∀ (p : (U.piece a).surface.triangulation.complex.stdRealization)
    (p' : P.surface.triangulation.complex.stdRealization),
    (∀ u, (p' : Fin P.surface.triangulation.numVertices → ℝ) (σP u) =
      (p : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) →
    P.surface.triangulation.toHomeomorph p' =
      pf ((U.piece a).surface.triangulation.toHomeomorph p))
  (RQ : IsRelabelling (U.piece a).surface.closure Q.surface.closure σQ
    (cz.letters.sumCongr cy.letters))
  (hQfaces : ∀ s, s.image σQ ∈ Q.surface.triangulation.faces ↔
    s ∈ (U.piece a).surface.triangulation.faces)
  (hQpt : ∀ (p : (U.piece a).surface.triangulation.complex.stdRealization)
    (p' : Q.surface.triangulation.complex.stdRealization),
    (∀ u, (p' : Fin Q.surface.triangulation.numVertices → ℝ) (σQ u) =
      (p : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) →
    Q.surface.triangulation.toHomeomorph p' =
      pg ((U.piece a).surface.triangulation.toHomeomorph p))
  (RH : IsRelabelling (U.piece a).surface.closure H.surface.closure σH
    (cz.letters.sumCongr ex))
  (hHfaces : ∀ s, s.image σH ∈ H.surface.triangulation.faces ↔
    s ∈ (U.piece a).surface.triangulation.faces)
  (hHpt : ∀ (p : (U.piece a).surface.triangulation.complex.stdRealization)
    (p' : H.surface.triangulation.complex.stdRealization),
    (∀ u, (p' : Fin H.surface.triangulation.numVertices → ℝ) (σH u) =
      (p : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) →
    H.surface.triangulation.toHomeomorph p' =
      ph ((U.piece a).surface.triangulation.toHomeomorph p))

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The pairings at equal colours. -/
theorem pairing_cast {i i' : κ.Colour} (h : i = i') :
    κ.pairing i = castPairing (congrArg κ.obj h) (congrArg κ.dual h) (κ.pairing i') := by
  subst h
  exact (Category.id_comp _).symm

include hex hcx hcy hcz hP hQ hH hΦ hΦP hΦT hΦQ hseam hPfaces hPpt hQfaces hQpt hHfaces hHpt in
/-- **Two moved units glue to a moved unit.** -/
theorem IsUnit.value_seamGlue_moved (hU : U.IsUnit D hD₀) {X : WordColour κ.Colour a}
    {Xx : WordColour κ.Colour x} {Yy : WordColour κ.Colour y} {Zz : WordColour κ.Colour z}
    (hXx : letterColour x Xx ∘ ex = letterColour (A₀ := A₀) a X)
    (hYy : letterColour y Yy ∘ cy.letters = letterColour (A₀ := A₀) a X)
    (hZz : letterColour z Zz ∘ cz.letters = letterColour (A₀ := A₀) a X) :
    (Piece.seamPiece P Q).value k r D H (κ.obj ∘ letterColour z Zz)
        (κ.dual ∘ letterColour x Xx) (Class.ofDiffeo q)
        (Piece.seamGlue P Q Xx Yy Zz
          (Piece.moveVector k ⟨r.1, r.2.1⟩ RP (congrArg (κ.obj ∘ ·) hYy).symm
            (congrArg (κ.dual ∘ ·) hXx).symm (U.vec a X))
          (Piece.moveVector k ⟨r.1, r.2.1⟩ RQ (congrArg (κ.obj ∘ ·) hZz).symm
            (congrArg (κ.dual ∘ ·) hYy).symm (U.vec a X))) =
      Piece.moveVector k ⟨r.1, r.2.1⟩ RH (congrArg (κ.obj ∘ ·) hZz).symm
        (congrArg (κ.dual ∘ ·) hXx).symm (U.vec a X) := by
  subst hex
  refine Exists.elim
    ((Piece.exists_isPrismPiece_seamPiece (U.piece a) (U.piece a)).choose_spec.choose_spec
      |>.exists_moved.{0} k ⟨r.1, r.2.1⟩ r.2.2.1
      (isGluing_glueL_glueR _ (BordismB.cylinder (circles a))) (isGluing_glueL_glueR _ _) rfl
      (Piece.exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec
      (isGluing_glueL_glueR _ (BordismB.cylinder (circles y))) (isGluing_glueL_glueR _ _) rfl
      cy hcy RP hPfaces hPpt RQ hQfaces hQpt
      (Piece.moved_outVertex hPpt cy hP.map_outEnd) (Piece.moved_inVertex hQpt cy hQ.map_inEnd)
      Φ hΦ.1 hΦP hΦQ fun t p => hΦT _) fun ρ h' => h'.elim fun S h'' => ?_
  have hf := h''.1
  have hp := h''.2.1
  have hmove := @h''.2.2.2.2
  have hm := hmove (Y₁ := κ.obj ∘ letterColour z Zz) (w' := κ.dual ∘ letterColour y Yy)
    (w := κ.obj ∘ letterColour y Yy) (X₁ := κ.dual ∘ letterColour x Xx)
    (congrArg (κ.obj ∘ ·) hZz).symm (congrArg (κ.dual ∘ ·) hYy).symm
    (congrArg (κ.obj ∘ ·) hYy).symm (congrArg (κ.dual ∘ ·) hXx).symm
    (fun j => κ.pairing (letterColour a X j)) (fun j => κ.pairing (letterColour y Yy j))
    (fun j => pairing_cast (congrFun hYy j).symm) (U.vec a X) (U.vec a X)
  have e : Piece.seamGlue P Q Xx Yy Zz
        (Piece.moveVector k ⟨r.1, r.2.1⟩ RP (congrArg (κ.obj ∘ ·) hYy).symm
          (congrArg (κ.dual ∘ ·) hXx).symm (U.vec a X))
        (Piece.moveVector k ⟨r.1, r.2.1⟩ RQ (congrArg (κ.obj ∘ ·) hZz).symm
          (congrArg (κ.dual ∘ ·) hYy).symm (U.vec a X)) =
      Piece.moveVector k ⟨r.1, r.2.1⟩ S (congrArg (κ.obj ∘ ·) hZz).symm
        (congrArg (κ.dual ∘ ·) hXx).symm
        (Piece.seamGlue (U.piece a) (U.piece a) X X X (U.vec a X) (U.vec a X)) :=
    (Piece.seamGlue_apply P Q Xx Yy Zz _ _).trans (hm.symm.trans (congrArg
      (Piece.moveVector k ⟨r.1, r.2.1⟩ S _ _) (Piece.seamGlue_apply _ _ X X X _ _).symm))
  refine (congrArg ((Piece.seamPiece P Q).value k r D H _ _
    (Class.ofDiffeo q)) e).trans ?_
  refine (Piece.value_moveVector k r D hΦ hH S hf hp RH hHfaces hHpt
    (Piece.lt_iff_of_monotone hp cx cz hΦ.map_inEnd hΦ.map_outEnd hcx hcz) hD₀
    (companionSeam (Tight.refl _) (Tight.refl _)) q hseam _ _ _).trans ?_
  refine congrArg (Piece.moveVector k ⟨r.1, r.2.1⟩ RH _ _) ?_
  refine (LinearMap.congr_fun (congrArg ((Piece.seamPiece _ _).value k r D (U.piece a) _ _)
    (ofDiffeo_cylinderSeam a)) _).symm.trans ?_
  refine (Piece.selfGlue_apply (U.piece a) D hD₀ X (U.vec a X) (U.vec a X)).symm.trans ?_
  exact hU.idempotent a X

end UnitVectors

end ShortProofs.TuraevViroExtended.Pieces

end
