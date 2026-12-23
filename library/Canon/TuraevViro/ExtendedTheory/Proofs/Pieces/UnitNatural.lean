/-
Moved units are natural and compose.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitMoved

/-!
# Moved units

A unit moved at both ends along one diffeomorphism of words is the unit of the other word.  So
moved units along two diffeomorphisms in a row glue to the moved unit along the composite.

## Main results

* `UnitVectors.IsUnit.value_moved_ends`: **units are natural.**
* `UnitVectors.IsUnit.value_seamGlue_movedPiece`: **moved units compose.**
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

/-- The product of the segment with the identity is the identity. -/
theorem cylinderCongr_refl {X : Oriented.CobBicat 1} (p : (BordismB.cylinder X.as).carrier) :
    cylinderCongrDiffeomorph (Tight.refl X).1 p = p :=
  (BordismB.cylinderDiffeomorph X.as).symm_apply_apply p

namespace Piece

variable {M N M₁ N₁ M₂ N₂ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {A₂ : MarkedCurve M₂}
  {B₂ : MarkedCurve N₂} {f : BordismB M N} {f₁ : BordismB M₁ N₁} {f₂ : BordismB M₂ N₂}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁} {P₂ : Piece A₂ B₂ f₂}

/-- Points moved twice are moved by the composite. -/
theorem point_trans
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
    {τ : Fin P₁.surface.triangulation.numVertices ≃ Fin P₂.surface.triangulation.numVertices}
    {p : f.carrier → f₁.carrier} {q : f₁.carrier → f₂.carrier}
    (hσf : ∀ s, s.image σ ∈ P₁.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hσ : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph y' = p (P.surface.triangulation.toHomeomorph y))
    (hτ : ∀ (y : P₁.surface.triangulation.complex.stdRealization)
      (y' : P₂.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin P₂.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P₁.surface.triangulation.numVertices → ℝ) u) →
      P₂.surface.triangulation.toHomeomorph y' = q (P₁.surface.triangulation.toHomeomorph y))
    (y : P.surface.triangulation.complex.stdRealization)
    (y'' : P₂.surface.triangulation.complex.stdRealization)
    (h : ∀ u, (y'' : Fin P₂.surface.triangulation.numVertices → ℝ) ((σ.trans τ) u) =
      (y : Fin P.surface.triangulation.numVertices → ℝ) u) :
    P₂.surface.triangulation.toHomeomorph y'' =
      q (p (P.surface.triangulation.toHomeomorph y)) := by
  classical
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization σ.injective
    (fun s hs => (hσf s).2 hs) y
  have hu : ∀ u, (y' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
      (y : Fin P.surface.triangulation.numVertices → ℝ) u := fun u => by
    rw [hy', σ.injective.extend_apply]
  rw [← hσ y y' hu]
  refine hτ y' y'' fun v => ?_
  obtain ⟨u, rfl⟩ := σ.surjective v
  exact (h u).trans (hu u).symm

/-- Simplices moved twice are simplices. -/
theorem faces_trans
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
    {τ : Fin P₁.surface.triangulation.numVertices ≃ Fin P₂.surface.triangulation.numVertices}
    (hσ : ∀ s, s.image σ ∈ P₁.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    (hτ : ∀ s, s.image τ ∈ P₂.surface.triangulation.faces ↔ s ∈ P₁.surface.triangulation.faces)
    (s : Finset (Fin P.surface.triangulation.numVertices)) :
    s.image (σ.trans τ) ∈ P₂.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces := by
  rw [Equiv.coe_trans, ← Finset.image_image, hτ, hσ]

section Seam

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle}
  {κ : CircleColours k C} {a b c : FreeMonoidalCategory PUnit.{1}}
  {f f' : BordismB (circles a) (circles b)} {g g' : BordismB (circles b) (circles c)}

/-- The value of a glued isomorphism on two glued vectors. -/
theorem value_seamGlue (hD₀ : D.1 ≠ 0) (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b) f')
    (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)
    (Q' : Piece (wordCurve A₀ b) (wordCurve A₀ c) g') (q₁ : CollarDiffeo f f')
    (q₂ : CollarDiffeo g g')
    (Φ : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g)
      (BordismB.glue (BordismB.glue f' (BordismB.cylinder (circles b))) g'))
    (hP : ∀ p, Φ (glueL _ _ (glueL _ _ p)) = glueL _ _ (glueL _ _ (q₁ p)))
    (hQ : ∀ p, Φ (glueR _ _ p) = glueR _ _ (q₂ p))
    (hT : ∀ p, Φ (glueL _ _ (glueR f (BordismB.cylinder (circles b)) p)) =
      glueL _ _ (glueR _ _ p))
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P X z) (y : colourSpace r κ Q z Y) :
    (seamPiece P Q).value k r D (seamPiece P' Q') (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo Φ) (seamGlue P Q X z Y x y) =
      seamGlue P' Q' X z Y
        (P.value k r D P' (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
          (Class.ofDiffeo q₁) x)
        (Q.value k r D Q' (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
          (Class.ofDiffeo q₂) y) := by
  refine (congrArg _ (seamGlue_apply P Q X z Y x y)).trans
    (Eq.trans ?_ (seamGlue_apply P' Q' X z Y _ _).symm)
  exact (exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec.value_glue.{0} k r D
    (isGluing_glueL_glueR f (BordismB.cylinder (circles b))) (isGluing_glueL_glueR _ g) rfl
    (exists_isPrismPiece_seamPiece P' Q').choose_spec.choose_spec
    (isGluing_glueL_glueR f' (BordismB.cylinder (circles b))) (isGluing_glueL_glueR _ g') rfl rfl
    q₁ q₂ Φ hP hQ hT hD₀ _ _ _ _ _ _ _

/-- The value of the identity isomorphism fixes the vectors. -/
theorem value_ofDiffeo_refl (hD₀ : D.1 ≠ 0) (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (x : colourSpace r κ P X Y) :
    P.value k r D P (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (CollarDiffeo.refl f)) x = x :=
  (LinearMap.congr_fun (congrArg (P.value k r D P _ _) (Class.ofDiffeo_refl f)) x).trans
    (LinearMap.congr_fun (value_refl k r D _ _ _ hD₀) x)

/-- The value of an isomorphism of the second part on two glued vectors. -/
theorem value_seamGlue_right (hD₀ : D.1 ≠ 0) (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)
    (Q' : Piece (wordCurve A₀ b) (wordCurve A₀ c) g') (q₂ : CollarDiffeo g g')
    (Φ : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g)
      (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g'))
    (hP : ∀ p, Φ (glueL _ g p) = glueL _ g' p) (hQ : ∀ p, Φ (glueR _ _ p) = glueR _ _ (q₂ p))
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P X z) (y : colourSpace r κ Q z Y) :
    (seamPiece P Q).value k r D (seamPiece P Q') (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo Φ) (seamGlue P Q X z Y x y) =
      seamGlue P Q' X z Y x
        (Q.value k r D Q' (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
          (Class.ofDiffeo q₂) y) :=
  (value_seamGlue D hD₀ P P Q Q' (CollarDiffeo.refl f) q₂ Φ (fun _ => hP _) hQ (fun _ => hP _)
    X z Y x y).trans (congrArg (fun w => seamGlue P Q' X z Y w _)
      (value_ofDiffeo_refl D hD₀ P X z x))

end Seam

end Piece

namespace UnitVectors

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  {U : UnitVectors A₀ r κ}

include hdim hobj hdual in
/-- **Units are natural**: a unit moved at both ends along a diffeomorphism is the unit. -/
theorem IsUnit.value_moved_ends (hU : U.IsUnit D hD₀) {a b : FreeMonoidalCategory PUnit.{1}}
    {φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
    {c : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1} (hc : KeepsOrder c)
    {P : Piece (wordCurve A₀ b) (wordCurve A₀ b) (BordismB.cylinder (circles b))}
    {σ : Fin (U.piece a).surface.triangulation.numVertices ≃
      Fin P.surface.triangulation.numVertices}
    (R : IsRelabelling (U.piece a).surface.closure P.surface.closure σ
      (c.letters.sumCongr c.letters))
    (hfaces : ∀ s, s.image σ ∈ P.surface.triangulation.faces ↔
      s ∈ (U.piece a).surface.triangulation.faces)
    (hpt : ∀ (p : (U.piece a).surface.triangulation.complex.stdRealization)
      (p' : P.surface.triangulation.complex.stdRealization),
      (∀ u, (p' : Fin P.surface.triangulation.numVertices → ℝ) (σ u) =
        (p : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) →
      P.surface.triangulation.toHomeomorph p' =
        cylinderCongrDiffeomorph φ.1 ((U.piece a).surface.triangulation.toHomeomorph p))
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b}
    (hY : letterColour b Y ∘ c.letters = letterColour (A₀ := A₀) a X) :
    P.value k r D (U.piece b) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour b Y)
        (Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles b))))
        (Piece.moveVector k ⟨r.1, r.2.1⟩ R (congrArg (κ.obj ∘ ·) hY).symm
          (congrArg (κ.dual ∘ ·) hY).symm (U.vec a X)) =
      U.vec b Y := by
  refine hU.eq_vec D hD₀ hdim σ₀ hobj hdual b Y (fun h0 => hU.ne_zero a X ?_) ?_
  · exact (Piece.moveVector k ⟨r.1, r.2.1⟩ R _ _).map_eq_zero_iff.1
      ((P.valueEquiv k r D (U.piece b) _ _ hD₀ (CollarDiffeo.refl _)).map_eq_zero_iff.1
        ((Piece.coe_valueEquiv k r D P (U.piece b) _ _ hD₀ _ _).trans h0))
  refine (Piece.selfGlue_apply (U.piece b) D hD₀ Y _ _).trans ?_
  refine (exists_seamMap φ (Tight.refl _) (Tight.refl _)).elim fun Φ h => ?_
  let q : CollarDiffeo (BordismB.glue (BordismB.glue (BordismB.cylinder (circles b))
      (BordismB.cylinder (circles b))) (BordismB.cylinder (circles b)))
      (BordismB.cylinder (circles b)) :=
    companionSeam (Tight.refl _) (Tight.refl _)
  have hov : BordismB.IsOver (S := BordismB.cylinder (circles a))
      (T := BordismB.cylinder (circles b)) φ.1 φ.1 (cylinderCongrDiffeomorph φ.1) :=
    isOver_cylinderCongr_companion φ (Tight.refl _)
  have hm := hU.value_seamGlue_moved D hD₀ (α := φ) (β := φ) (γ := φ) (cx := c) (cy := c)
    (cz := c) rfl hc hc hc (f := BordismB.cylinder (circles b))
    (g := BordismB.cylinder (circles b)) (h := BordismB.cylinder (circles b))
    hov hov hov (Φ := Φ) h.1 h.2.1 h.2.2.1 h.2.2.2.1 (q := q) h.2.2.2.2
    (P := P) (Q := P) (H := P) R hfaces hpt R hfaces hpt R hfaces hpt hY hY hY
  let g : CollarDiffeo (BordismB.glue (BordismB.glue (BordismB.cylinder (circles b))
      (BordismB.cylinder (circles b))) (BordismB.cylinder (circles b)))
      (BordismB.glue (BordismB.glue (BordismB.cylinder (circles b))
        (BordismB.cylinder (circles b))) (BordismB.cylinder (circles b))) :=
    CollarDiffeo.refl _
  have hg := fun x : colourSpace r κ P Y Y => Piece.value_seamGlue D hD₀ P (U.piece b) P
    (U.piece b) (CollarDiffeo.refl _) (CollarDiffeo.refl _) g (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) Y Y Y x x
  refine (congrArg ((Piece.seamPiece _ _).value k r D (U.piece b) _ _ _) (hg _).symm).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ g (cylinderSeam b) _).trans ?_
  have hq : Class.ofDiffeo (cylinderSeam b) = Class.ofDiffeo q := ofDiffeo_cylinderSeam b
  have hclass : Class.ofDiffeo (g.trans (cylinderSeam b)) =
      Class.ofDiffeo (q.trans (CollarDiffeo.refl (BordismB.cylinder (circles b)))) :=
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)).trans
      (hq.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)))
  refine (LinearMap.congr_fun (congrArg ((Piece.seamPiece P P).value k r D (U.piece b) _ _)
    hclass) _).trans ?_
  refine (Piece.value_comp k r D (Piece.seamPiece P P) P (U.piece b) _ _ hD₀ q
    (CollarDiffeo.refl _) _).symm.trans ?_
  exact congrArg (P.value k r D (U.piece b) _ _ _) hm

include hdim hobj hdual in
/-- A moved unit is the value of a copy of the unit of an earlier word. -/
theorem IsUnit.exists_moved_eq_value (hU : U.IsUnit D hD₀)
    {a b c : FreeMonoidalCategory PUnit.{1}}
    (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
    (ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c))
    (hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))
    (hψ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ b) (wordCurve A₀ c) ψ.1))
    (hχ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ c) (φ.trans ψ).1))
    (kφ : KeepsOrder hφ.some) (kψ : KeepsOrder hψ.some)
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b} {Z : WordColour κ.Colour c}
    (hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X)
    (hZ : letterColour c Z ∘ hψ.some.letters = letterColour (A₀ := A₀) b Y)
    (hZX : letterColour c Z ∘ hχ.some.letters = letterColour (A₀ := A₀) a X) :
    ∃ (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) (BordismB.ofDiffeo ψ.1 ψ.2))
      (τ : Fin (U.piece a).surface.triangulation.numVertices ≃
        Fin Q.surface.triangulation.numVertices)
      (RQ : IsRelabelling (U.piece a).surface.closure Q.surface.closure τ
        (hχ.some.letters.sumCongr hφ.some.letters)),
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
        s ∈ (U.piece a).surface.triangulation.faces) ∧
      (∀ (p : (U.piece a).surface.triangulation.complex.stdRealization)
        (p' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (p' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (p : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph p' =
          cylinderCongrDiffeomorph φ.1 ((U.piece a).surface.triangulation.toHomeomorph p)) ∧
      U.moved ψ hψ hZ = Q.value k r D (U.movedPiece ψ hψ) (κ.obj ∘ letterColour c Z)
        (κ.dual ∘ letterColour b Y)
        (Class.ofDiffeo (CollarDiffeo.refl (BordismB.ofDiffeo ψ.1 ψ.2)))
        (Piece.moveVector k ⟨r.1, r.2.1⟩ RQ
          (Y := κ.obj ∘ letterColour c Z) (X := κ.dual ∘ letterColour b Y)
          (congrArg (κ.obj ∘ ·) hZX).symm (congrArg (κ.dual ∘ ·) hY).symm (U.vec a X)) := by
  refine Exists.elim ((U.piece a).exists_transport (f' := BordismB.cylinder (circles b))
    (cylinderCongrDiffeomorph φ.1) (isOver_cylinderCongr_companion φ (Tight.refl _)).1
    (hφ.some.symm (φ := φ.1.toEquiv)) (hφ.some.symm (φ := φ.1.toEquiv))
    (fun x => ((isOver_cylinderCongr_companion φ (Tight.refl _)).map_inEnd _).trans
      (congrArg _ (φ.1.apply_symm_apply x)))
    (fun x => ((isOver_cylinderCongr_companion φ (Tight.refl _)).map_outEnd _).trans
      (congrArg _ (φ.1.apply_symm_apply x)))) fun P' h => h.elim fun τ h => ?_
  have hR' : IsRelabelling (U.piece a).surface.closure P'.surface.closure τ
      (hφ.some.letters.sumCongr hφ.some.letters) := h.1
  have hf' := h.2.1
  have hp' := h.2.2
  refine Exists.elim (Piece.exists_companion ψ hψ.some P') fun Q h => h.elim fun τ' h => ?_
  have hR'' := h.1
  have hfQ := Piece.faces_trans hf' h.2.1
  have hpQ := Piece.point_trans (p := cylinderCongrDiffeomorph φ.1)
    (q := (id : (BordismB.ofDiffeo ψ.1 ψ.2).carrier → (BordismB.ofDiffeo ψ.1 ψ.2).carrier))
    hf' hp' h.2.2
  have hlet : hχ.some.letters = hφ.some.letters.trans hψ.some.letters :=
    MarkedCurve.Correspondence.letters_eq hχ.some (hφ.some.trans hψ.some) rfl
      (MarkedCurve.injective_point _)
  have RQ : IsRelabelling (U.piece a).surface.closure Q.surface.closure (τ.trans τ')
      (hχ.some.letters.sumCongr hφ.some.letters) := by
    have he : hχ.some.letters.sumCongr hφ.some.letters =
        (hφ.some.letters.sumCongr hφ.some.letters).trans
          (hψ.some.letters.sumCongr (Equiv.refl _)) := by
      rw [hlet]
      exact Equiv.ext fun j => by rcases j with j | j <;> rfl
    exact he ▸ IsRelabelling.trans hR' hR''
  have hov : BordismB.IsOver (S := BordismB.cylinder (circles b))
      (T := BordismB.ofDiffeo ψ.1 ψ.2)
      (Tight.refl ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)).1 ψ.1
      (Diffeomorph.refl _ _ _) :=
    ⟨(CollarDiffeo.refl (BordismB.cylinder (circles b))).preserves, 1, one_pos, fun _ _ => rfl,
      fun q _ => congrArg (fun y => (BordismB.cylinder (circles b)).outCollar (q.1, y))
        (ψ.1.symm_apply_apply q.2).symm⟩
  refine ⟨Q, τ.trans τ', RQ, hfQ, hpQ, ?_⟩
  have e := hU.value_moved_ends D hD₀ hdim σ₀ hobj hdual kφ hR' hf' hp' hY
  have e3 := Piece.value_moveVector k r D hov hov hR'' h.2.1 h.2.2
    (U.isRelabelling_movedPiece ψ hψ) (U.mem_faces_movedPiece ψ hψ) (U.point_movedPiece ψ hψ)
    (Piece.lt_iff_of_monotone h.2.2 (MarkedCurve.Correspondence.refl _) hψ.some hov.map_inEnd
      hov.map_outEnd (MarkedCurve.Correspondence.keepsOrder_refl _) kψ) hD₀
    (CollarDiffeo.refl _) (CollarDiffeo.refl _) (fun _ => rfl)
    (Y₀ := κ.obj ∘ letterColour b Y) (X₀ := κ.dual ∘ letterColour b Y)
    (Y := κ.obj ∘ letterColour c Z) (X := κ.dual ∘ letterColour b Y)
    (congrArg (κ.obj ∘ ·) hZ).symm rfl
  have e4 := Piece.moveVector_trans k ⟨r.1, r.2.1⟩ r.2.2.1 hR' hR'' RQ (fun _ => rfl)
    (fun _ => rfl) (fun j => congrFun (congrArg DFunLike.coe hlet) j)
    (Y := κ.obj ∘ letterColour b Y) (X := κ.dual ∘ letterColour b Y)
    (Y' := κ.obj ∘ letterColour c Z) (X' := κ.dual ∘ letterColour b Y)
    (congrArg (κ.obj ∘ ·) hY).symm (congrArg (κ.dual ∘ ·) hY).symm
    (congrArg (κ.obj ∘ ·) hZ).symm rfl (congrArg (κ.obj ∘ ·) hZX).symm
    (congrArg (κ.dual ∘ ·) hY).symm (U.vec a X)
  delta UnitVectors.moved
  refine (congrArg (fun w : colourSpace r κ (U.piece b) Y Y =>
    (Piece.moveVector k ⟨r.1, r.2.1⟩ (U.isRelabelling_movedPiece ψ hψ)
      (Y := κ.obj ∘ letterColour c Z) (X := κ.dual ∘ letterColour b Y)
      (congrArg (κ.obj ∘ ·) hZ).symm rfl w)) e).symm.trans ?_
  refine (e3 _).symm.trans ?_
  exact congrArg (Q.value k r D (U.movedPiece ψ hψ) _ _ _) e4

omit [Unique A₀.Letter] in
/-- A moved unit is the unit moved along the letters at the far end. -/
theorem moved_eq {a b : FreeMonoidalCategory PUnit.{1}}
    (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
    (hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b}
    (hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X)
    (hX : κ.dual ∘ letterColour (A₀ := A₀) a X = κ.dual ∘ letterColour (A₀ := A₀) a X ∘
      ⇑(Equiv.refl (wordCurve A₀ a).reverse.Letter)) :
    U.moved φ hφ hY = Piece.moveVector k ⟨r.1, r.2.1⟩ (U.isRelabelling_movedPiece φ hφ)
      (X₀ := κ.dual ∘ letterColour a X) (X := κ.dual ∘ letterColour a X)
      (congrArg (κ.obj ∘ ·) hY).symm
      hX (U.vec a X) := by
  rfl

include hdim hobj hdual in
/-- **Moved units compose.** -/
theorem IsUnit.value_seamGlue_movedPiece (hU : U.IsUnit D hD₀)
    {a b c : FreeMonoidalCategory PUnit.{1}}
    (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
    (ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c))
    (hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))
    (hψ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ b) (wordCurve A₀ c) ψ.1))
    (hχ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ c) (φ.trans ψ).1))
    (kφ : KeepsOrder hφ.some) (kψ : KeepsOrder hψ.some) (kχ : KeepsOrder hχ.some)
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b} {Z : WordColour κ.Colour c}
    (hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X)
    (hZ : letterColour c Z ∘ hψ.some.letters = letterColour (A₀ := A₀) b Y)
    (hZX : letterColour c Z ∘ hχ.some.letters = letterColour (A₀ := A₀) a X) :
    (Piece.seamPiece (U.movedPiece φ hφ) (U.movedPiece ψ hψ)).value k r D
        (U.movedPiece (φ.trans ψ) hχ) (κ.obj ∘ letterColour c Z) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo (companionSeam φ ψ))
        (Piece.seamGlue (U.movedPiece φ hφ) (U.movedPiece ψ hψ) X Y Z (U.moved φ hφ hY)
          (U.moved ψ hψ hZ)) =
      U.moved (φ.trans ψ) hχ hZX := by
  refine (hU.exists_moved_eq_value D hD₀ hdim σ₀ hobj hdual φ ψ hφ hψ hχ kφ kψ hY hZ hZX).elim
    fun Q h => h.elim fun τ h => h.elim fun RQ h => ?_
  have hfQ := h.1
  have hpQ := h.2.1
  have hψv := h.2.2
  refine (congrArg (fun y => (Piece.seamPiece (U.movedPiece φ hφ) (U.movedPiece ψ hψ)).value k r D
    (U.movedPiece (φ.trans ψ) hχ) (κ.obj ∘ letterColour c Z) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo (companionSeam φ ψ))
    (Piece.seamGlue (U.movedPiece φ hφ) (U.movedPiece ψ hψ) X Y Z (U.moved φ hφ hY) y))
    hψv).trans ?_
  let g : CollarDiffeo (BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2)
      (BordismB.cylinder (circles b))) (BordismB.ofDiffeo ψ.1 ψ.2))
      (BordismB.glue (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2)
      (BordismB.cylinder (circles b))) (BordismB.ofDiffeo ψ.1 ψ.2)) :=
    CollarDiffeo.refl _
  have hg := Piece.value_seamGlue_right D hD₀ (U.movedPiece φ hφ) Q (U.movedPiece ψ hψ)
    (CollarDiffeo.refl (BordismB.ofDiffeo ψ.1 ψ.2)) g (fun _ => rfl) (fun _ => rfl) X Y Z
    (U.moved φ hφ hY) (Piece.moveVector k ⟨r.1, r.2.1⟩ RQ
      (Y := κ.obj ∘ letterColour c Z) (X := κ.dual ∘ letterColour b Y)
      (congrArg (κ.obj ∘ ·) hZX).symm (congrArg (κ.dual ∘ ·) hY).symm (U.vec a X))
  refine (congrArg ((Piece.seamPiece (U.movedPiece φ hφ) (U.movedPiece ψ hψ)).value k r D
    (U.movedPiece (φ.trans ψ) hχ) (κ.obj ∘ letterColour c Z) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo (companionSeam φ ψ))) hg.symm).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ g (companionSeam φ ψ) _).trans ?_
  have hclass : Class.ofDiffeo (g.trans (companionSeam φ ψ)) =
      Class.ofDiffeo (companionSeam φ ψ) := congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)
  refine (LinearMap.congr_fun (congrArg ((Piece.seamPiece (U.movedPiece φ hφ) Q).value k r D
    (U.movedPiece (φ.trans ψ) hχ) _ _) hclass) _).trans ?_
  refine (exists_seamMap (Tight.refl _) φ ψ).elim fun Φ hΦ => ?_
  refine Eq.trans (congrArg (fun v => (Piece.seamPiece (U.movedPiece φ hφ) Q).value k r D
    (U.movedPiece (φ.trans ψ) hχ) _ _ (Class.ofDiffeo (companionSeam φ ψ))
    (Piece.seamGlue (U.movedPiece φ hφ) Q X Y Z v _)) (moved_eq φ hφ hY ?hX))
    (Eq.trans ?main (moved_eq (φ.trans ψ) hχ hZX ?hX).symm)
  case main =>
    have hmain := hU.value_seamGlue_moved D hD₀ (α := Tight.refl _) (β := φ) (γ := φ.trans ψ)
      (cx := MarkedCurve.Correspondence.refl _) (cy := hφ.some) (cz := hχ.some)
      (f := (BordismB.ofDiffeo φ.1 φ.2 : BordismB (circles a) (circles b)))
      (g := (BordismB.ofDiffeo ψ.1 ψ.2 : BordismB (circles b) (circles c)))
      (h := (BordismB.ofDiffeo (φ.trans ψ).1 (φ.trans ψ).2 : BordismB (circles a) (circles c)))
      (ex := Equiv.refl (wordCurve A₀ a).reverse.Letter) rfl
      (MarkedCurve.Correspondence.keepsOrder_refl _) kφ kχ
      (isOver_cylinderCongr_companion (Tight.refl _) φ) (isOver_cylinderCongr_companion φ ψ)
      (isOver_cylinderCongr_companion (Tight.refl _) (φ.trans ψ)) (Φ := Φ) hΦ.1 hΦ.2.1 hΦ.2.2.1
      hΦ.2.2.2.1 (q := companionSeam φ ψ) hΦ.2.2.2.2
      (U.isRelabelling_movedPiece φ hφ) (U.mem_faces_movedPiece φ hφ)
      (fun p p' e => (U.point_movedPiece φ hφ p p' e).trans (cylinderCongr_refl _).symm)
      RQ hfQ hpQ (U.isRelabelling_movedPiece (φ.trans ψ) hχ) (U.mem_faces_movedPiece _ hχ)
      (fun p p' e => (U.point_movedPiece _ hχ p p' e).trans (cylinderCongr_refl _).symm)
      rfl hY hZX
    exact hmain

end UnitVectors

end ShortProofs.TuraevViroExtended.Pieces

end
