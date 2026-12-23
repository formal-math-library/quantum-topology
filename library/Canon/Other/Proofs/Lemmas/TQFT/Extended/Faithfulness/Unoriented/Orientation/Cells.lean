import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Colouring

/-!
# Orientations of pastings of cusps and symmetry cells

An orientation of the source of a coherence cell, a cusp or a symmetry cell of the unoriented
presentation extends to an oriented cell with the same value, and so does one of its target.
Hence so does an orientation of the source of any pasting of them.

## Main results

* `Bord2.Unoriented.exists_orients_paragraph`: every pasting lifts along an orientation of its
  source.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

open Oriented (Point)

/-- The source of an oriented sentence has the same value. -/
theorem Orients.source_eq {v w : Word Unit} {f : Sentence Elbow v w} {x y : Word Point}
    {f' : Sentence SignedElbow x y} (h : Orients f f') :
    (Free.universalModel (P := presentation)).evalObj v = forgetSigns.evalObj x :=
  h.ends.1.evalObj_eq

/-- The target of an oriented sentence has the same value. -/
theorem Orients.target_eq {v w : Word Unit} {f : Sentence Elbow v w} {x y : Word Point}
    {f' : Sentence SignedElbow x y} (h : Orients f f') :
    (Free.universalModel (P := presentation)).evalObj w = forgetSigns.evalObj y :=
  h.ends.2.evalObj_eq

/-- The form of an orientation of a sentence: the same structure sentence on oriented words, or a
composite or tensor product of orientations. -/
def OrientationForm : ∀ {v w : Word Unit}, Sentence Elbow v w →
    ∀ {x y : Word Point}, Sentence SignedElbow x y → Prop
  | _, _, .id v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .id a⟩
  | _, _, .idInv v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .idInv a⟩
  | _, _, .assoc u v w, x, y, f' => ∃ a b c, OrientsWord u a ∧ OrientsWord v b ∧ OrientsWord w c ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .assoc a b c⟩
  | _, _, .assocInv u v w, x, y, f' => ∃ a b c, OrientsWord u a ∧ OrientsWord v b ∧
      OrientsWord w c ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .assocInv a b c⟩
  | _, _, .leftUnitor v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .leftUnitor a⟩
  | _, _, .leftUnitorInv v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .leftUnitorInv a⟩
  | _, _, .rightUnitor v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .rightUnitor a⟩
  | _, _, .rightUnitorInv v, x, y, f' => ∃ a, OrientsWord v a ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .rightUnitorInv a⟩
  | _, _, .braiding u v, x, y, f' => ∃ a b, OrientsWord u a ∧ OrientsWord v b ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .braiding a b⟩
  | _, _, .braidingInv u v, x, y, f' => ∃ a b, OrientsWord u a ∧ OrientsWord v b ∧
      (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .braidingInv a b⟩
  | _, _, .comp f g, x, y, f' => ∃ (z : Word Point) (f₁ : Sentence SignedElbow x z)
      (g₁ : Sentence SignedElbow z y), Orients f f₁ ∧ Orients g g₁ ∧ f' = .comp f₁ g₁
  | _, _, .tensor f g, x, y, f' => ∃ (a a' b b' : Word Point) (f₁ : Sentence SignedElbow a a')
      (g₁ : Sentence SignedElbow b b'), Orients f f₁ ∧ Orients g g₁ ∧
        (⟨x, y, f'⟩ : Σ x y, Sentence SignedElbow x y) = ⟨_, _, .tensor f₁ g₁⟩
  | _, _, .of _, _, _, _ => True

/-- An orientation has the form prescribed by the sentence. -/
theorem Orients.form {v w : Word Unit} {f : Sentence Elbow v w} {x y : Word Point}
    {f' : Sentence SignedElbow x y} (h : Orients f f') : OrientationForm f f' := by
  cases h <;>
    first
      | exact trivial
      | exact ⟨_, by assumption, rfl⟩
      | exact ⟨_, _, by assumption, by assumption, rfl⟩
      | exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl⟩
      | exact ⟨_, _, _, by assumption, by assumption, rfl⟩
      | exact ⟨_, _, _, _, _, _, by assumption, by assumption, rfl⟩

/-- The cusps and symmetry cells read in the presented bicategory. -/
abbrev twistsReading : (restrictComputad twists).Interpretation presentation.Free :=
  restrictInterpretation (Free.universalModel (P := presentation))

/-- A cell between oriented sentences and its inverse forget their signs alike. -/
theorem Orients.symm_heq {v w : Word Unit} {f g : Sentence Elbow v w} {x y : Word Point}
    {f' g' : Sentence SignedElbow x y} (hf : Orients f f') (hg : Orients g g')
    {i : twistsReading.evalHom g ≅ twistsReading.evalHom f}
    {i' : forgetSigns.evalHom g' ≅ forgetSigns.evalHom f'} (hi : HEq i i') :
    HEq i.symm i'.symm :=
  iso_symm_heq hi hg.source_eq hg.target_eq hg.evalHom_heq hf.evalHom_heq

set_option maxHeartbeats 1000000 in
-- Each case inverts two orientations.
/-- An orientation of either end of a coherence cell extends to the cell. -/
theorem exists_orients_coherence : ∀ {v w : Word Unit} {f g : Sentence Elbow v w}
    (c : (restrictComputad twists).Coherence f g) {x y : Word Point},
    (∀ {f' : Sentence SignedElbow x y}, Orients f f' →
      ∃ (g' : Sentence SignedElbow x y) (c' : signedComputad.Coherence f' g'), Orients g g' ∧
        HEq (twistsReading.evalCoherence c) (forgetSigns.evalCoherence c')) ∧
    (∀ {g' : Sentence SignedElbow x y}, Orients g g' →
      ∃ (f' : Sentence SignedElbow x y) (c' : signedComputad.Coherence f' g'), Orients f f' ∧
        HEq (twistsReading.evalCoherence c) (forgetSigns.evalCoherence c'))
  | _, _, _, _, .identity _, _, _ =>
    ⟨fun hf => ⟨_, Coherence.identity (G := signedComputad) _, hf,
        iso_refl_heq hf.source_eq hf.target_eq hf.evalHom_heq⟩,
      fun hg => ⟨_, Coherence.identity (G := signedComputad) _, hg,
        iso_refl_heq hg.source_eq hg.target_eq hg.evalHom_heq⟩⟩
  | _, _, _, _, .compAssoc _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, h₁, k1, rfl⟩ := hf.form
      obtain ⟨_, _, _, h₂, h₃, rfl⟩ := k1.form
      refine ⟨_, Coherence.compAssoc (G := signedComputad) _ _ _, ?k1, hf.symm_heq ?k1 (assoc_heq
        h₁.source_eq h₁.target_eq h₂.target_eq h₃.target_eq h₁.evalHom_heq h₂.evalHom_heq
        h₃.evalHom_heq)⟩
      exact .comp (.comp h₁ h₂) h₃
    · obtain ⟨_, _, _, k1, h₃, rfl⟩ := hg.form
      obtain ⟨_, _, _, h₁, h₂, rfl⟩ := k1.form
      refine ⟨_, Coherence.compAssoc (G := signedComputad) _ _ _, ?k2, Orients.symm_heq ?k2 hg
        (assoc_heq h₁.source_eq h₁.target_eq h₂.target_eq h₃.target_eq h₁.evalHom_heq
        h₂.evalHom_heq h₃.evalHom_heq)⟩
      exact .comp h₁ (.comp h₂ h₃)
  | _, _, _, _, .idComp _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, h, rfl⟩ := hf.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      exact ⟨_, Coherence.idComp (G := signedComputad) _, h, leftUnitorIso_heq h.source_eq
        h.target_eq h.evalHom_heq⟩
    · have h := hg
      exact ⟨_, Coherence.idComp (G := signedComputad) _, .comp (.id h.ends.1) h, leftUnitorIso_heq
        h.source_eq h.target_eq h.evalHom_heq⟩
  | _, _, _, _, .compId _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, h, k1, rfl⟩ := hf.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      exact ⟨_, Coherence.compId (G := signedComputad) _, h, rightUnitorIso_heq h.source_eq
        h.target_eq h.evalHom_heq⟩
    · have h := hg
      exact ⟨_, Coherence.compId (G := signedComputad) _, .comp h (.id h.ends.2),
        rightUnitorIso_heq h.source_eq h.target_eq h.evalHom_heq⟩
  | _, _, _, _, .tensorId _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, k1, e⟩ := hf.form
      cases e
      cases k1 with | tensor ha hb => ?_
      refine ⟨_, Coherence.tensorId (G := signedComputad) _ _, ?k3, hf.symm_heq ?k3 (congr_obj₂ (fun
        a b : presentation.Free => tensorId a b) ha.evalObj_eq hb.evalObj_eq)⟩
      exact .tensor (.id ha) (.id hb)
    · obtain ⟨_, _, _, _, _, _, k1, k2, e⟩ := hg.form
      cases e
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, hb, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.tensorId (G := signedComputad) _ _, ?k4, Orients.symm_heq ?k4 hg
        (congr_obj₂ (fun a b : presentation.Free => tensorId a b) ha.evalObj_eq hb.evalObj_eq)⟩
      exact .id (.tensor ha hb)
  | _, _, _, _, .tensorComp _ _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, _, _, _, h₁, h₂, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, h₃, h₄, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.tensorComp (G := signedComputad) _ _ _ _, ?k5, hf.symm_heq ?k5
        (tensorMapComp_heq h₁.source_eq h₂.source_eq h₁.target_eq h₂.target_eq h₃.target_eq
        h₄.target_eq h₁.evalHom_heq h₂.evalHom_heq h₃.evalHom_heq h₄.evalHom_heq)⟩
      exact .tensor (.comp h₁ h₃) (.comp h₂ h₄)
    · obtain ⟨_, _, _, _, _, _, k1, k2, e⟩ := hg.form
      cases e
      obtain ⟨_, _, _, h₁, h₃, rfl⟩ := k1.form
      obtain ⟨_, _, _, h₂, h₄, rfl⟩ := k2.form
      refine ⟨_, Coherence.tensorComp (G := signedComputad) _ _ _ _, ?k6, Orients.symm_heq ?k6 hg
        (tensorMapComp_heq h₁.source_eq h₂.source_eq h₁.target_eq h₂.target_eq h₃.target_eq
        h₄.target_eq h₁.evalHom_heq h₂.evalHom_heq h₃.evalHom_heq h₄.evalHom_heq)⟩
      exact .comp (.tensor h₁ h₂) (.tensor h₃ h₄)
  | _, _, _, _, .idUnit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, ha, e⟩ := hf.form
      cases e
      exact ⟨_, Coherence.idUnit (G := signedComputad) _, .comp (.id ha) (.idInv ha), congr_obj₁
        (fun a : presentation.Free => (λ_ (𝟙 a)).symm) ha.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.idUnit (G := signedComputad) _, .id ha, congr_obj₁ (fun a :
        presentation.Free => (λ_ (𝟙 a)).symm) ha.evalObj_eq⟩
  | _, _, _, _, .idCounit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.idCounit (G := signedComputad) _, .id ha, congr_obj₁ (fun a :
        presentation.Free => λ_ (𝟙 a)) ha.evalObj_eq⟩
    · obtain ⟨_, ha, e⟩ := hg.form
      cases e
      exact ⟨_, Coherence.idCounit (G := signedComputad) _, .comp (.idInv ha) (.id ha), congr_obj₁
        (fun a : presentation.Free => λ_ (𝟙 a)) ha.evalObj_eq⟩
  | _, _, _, _, .assocUnit _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, k1, e⟩ := hf.form
      cases e
      cases k1 with | tensor k2 hc => ?_
      cases k2 with | tensor ha hb => ?_
      exact ⟨_, Coherence.assocUnit (G := signedComputad) _ _ _, .comp (.assoc ha hb hc) (.assocInv
        ha hb hc), congr_obj₃ (fun a b c : presentation.Free =>
        (SymmetricMonoidalBicategoryData.associator a b c).unit) ha.evalObj_eq hb.evalObj_eq
        hc.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, ha, hb, hc, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.assocUnit (G := signedComputad) _ _ _, .id ((ha.tensor hb).tensor hc),
        congr_obj₃ (fun a b c : presentation.Free => (SymmetricMonoidalBicategoryData.associator a
        b c).unit) ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq⟩
  | _, _, _, _, .assocCounit _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, ha, hb, hc, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.assocCounit (G := signedComputad) _ _ _, .id (ha.tensor (hb.tensor hc)),
        congr_obj₃ (fun a b c : presentation.Free => (SymmetricMonoidalBicategoryData.associator a
        b c).counit) ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq⟩
    · obtain ⟨_, k1, e⟩ := hg.form
      cases e
      cases k1 with | tensor ha k2 => ?_
      cases k2 with | tensor hb hc => ?_
      exact ⟨_, Coherence.assocCounit (G := signedComputad) _ _ _, .comp (.assocInv ha hb hc)
        (.assoc ha hb hc), congr_obj₃ (fun a b c : presentation.Free =>
        (SymmetricMonoidalBicategoryData.associator a b c).counit) ha.evalObj_eq hb.evalObj_eq
        hc.evalObj_eq⟩
  | _, _, _, _, .leftUnitorUnit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, k1, e⟩ := hf.form
      cases e
      cases k1 with | tensor k2 ha => ?_
      cases k2 with | unit => ?_
      exact ⟨_, Coherence.leftUnitorUnit (G := signedComputad) _, .comp (.leftUnitor ha)
        (.leftUnitorInv ha), congr_obj₁ (fun a : presentation.Free =>
        (SymmetricMonoidalBicategoryData.leftUnitor a).unit) ha.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.leftUnitorUnit (G := signedComputad) _, .id (.tensor .unit ha),
        congr_obj₁ (fun a : presentation.Free => (SymmetricMonoidalBicategoryData.leftUnitor
        a).unit) ha.evalObj_eq⟩
  | _, _, _, _, .leftUnitorCounit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.leftUnitorCounit (G := signedComputad) _, .id ha, congr_obj₁ (fun a :
        presentation.Free => (SymmetricMonoidalBicategoryData.leftUnitor a).counit) ha.evalObj_eq⟩
    · obtain ⟨_, ha, e⟩ := hg.form
      cases e
      exact ⟨_, Coherence.leftUnitorCounit (G := signedComputad) _, .comp (.leftUnitorInv ha)
        (.leftUnitor ha), congr_obj₁ (fun a : presentation.Free =>
        (SymmetricMonoidalBicategoryData.leftUnitor a).counit) ha.evalObj_eq⟩
  | _, _, _, _, .rightUnitorUnit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, ha, e⟩ := hf.form
      cases e
      exact ⟨_, Coherence.rightUnitorUnit (G := signedComputad) _, .comp (.rightUnitor ha)
        (.rightUnitorInv ha), congr_obj₁ (fun a : presentation.Free =>
        (SymmetricMonoidalBicategoryData.rightUnitor a).unit) ha.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.rightUnitorUnit (G := signedComputad) _, .id ha, congr_obj₁ (fun a :
        presentation.Free => (SymmetricMonoidalBicategoryData.rightUnitor a).unit) ha.evalObj_eq⟩
  | _, _, _, _, .rightUnitorCounit _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.rightUnitorCounit (G := signedComputad) _, .id (.tensor ha .unit),
        congr_obj₁ (fun a : presentation.Free => (SymmetricMonoidalBicategoryData.rightUnitor
        a).counit) ha.evalObj_eq⟩
    · obtain ⟨_, k1, e⟩ := hg.form
      cases e
      cases k1 with | tensor ha k2 => ?_
      cases k2 with | unit => ?_
      exact ⟨_, Coherence.rightUnitorCounit (G := signedComputad) _, .comp (.rightUnitorInv ha)
        (.rightUnitor ha), congr_obj₁ (fun a : presentation.Free =>
        (SymmetricMonoidalBicategoryData.rightUnitor a).counit) ha.evalObj_eq⟩
  | _, _, _, _, .braidingUnit _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, k1, e⟩ := hf.form
      cases e
      cases k1 with | tensor ha hb => ?_
      exact ⟨_, Coherence.braidingUnit (G := signedComputad) _ _, .comp (.braiding ha hb)
        (.braidingInv ha hb), congr_obj₂ (fun a b : presentation.Free =>
        SymmetricMonoidalBicategoryData.syllepsis a b) ha.evalObj_eq hb.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, ha, hb, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.braidingUnit (G := signedComputad) _ _, .id (.tensor ha hb), congr_obj₂
        (fun a b : presentation.Free => SymmetricMonoidalBicategoryData.syllepsis a b)
        ha.evalObj_eq hb.evalObj_eq⟩
  | _, _, _, _, .braidingCounit _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, ha, hb, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.braidingCounit (G := signedComputad) _ _, .id (.tensor hb ha), congr_obj₂
        (fun a b : presentation.Free => (SymmetricMonoidalBicategoryData.syllepsis a b).symm)
        hb.evalObj_eq ha.evalObj_eq⟩
    · obtain ⟨_, k1, e⟩ := hg.form
      cases e
      cases k1 with | tensor hb ha => ?_
      exact ⟨_, Coherence.braidingCounit (G := signedComputad) _ _, .comp (.braidingInv ha hb)
        (.braiding ha hb), congr_obj₂ (fun a b : presentation.Free =>
        (SymmetricMonoidalBicategoryData.syllepsis a b).symm) hb.evalObj_eq ha.evalObj_eq⟩
  | _, _, _, _, .assocNat _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, _, _, _, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, h₁, k3, e⟩ := k2.form
      cases e
      obtain ⟨_, _, _, _, _, _, h₂, h₃, e⟩ := k3.form
      cases e
      refine ⟨_, Coherence.assocNat (G := signedComputad) _ _ _, ?k7, hf.symm_heq ?k7
        (associatorNat_heq h₁.source_eq h₁.target_eq h₂.source_eq h₂.target_eq h₃.source_eq
        h₃.target_eq h₁.evalHom_heq h₂.evalHom_heq h₃.evalHom_heq)⟩
      exact .comp (.tensor (.tensor h₁ h₂) h₃) (.assoc h₁.ends.2 h₂.ends.2 h₃.ends.2)
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, _, _, k3, h₃, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, h₁, h₂, e⟩ := k3.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.assocNat (G := signedComputad) _ _ _, ?k8, Orients.symm_heq ?k8 hg
        (associatorNat_heq h₁.source_eq h₁.target_eq h₂.source_eq h₂.target_eq h₃.source_eq
        h₃.target_eq h₁.evalHom_heq h₂.evalHom_heq h₃.evalHom_heq)⟩
      exact .comp (.assoc h₁.ends.1 h₂.ends.1 h₃.ends.1) (.tensor h₁ (.tensor h₂ h₃))
  | _, _, _, _, .leftUnitorNat _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, h, rfl⟩ := hf.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      refine ⟨_, Coherence.leftUnitorNat (G := signedComputad) _, ?k9, hf.symm_heq ?k9
        (leftUnitorNat_heq h.source_eq h.target_eq h.evalHom_heq)⟩
      exact .comp (.tensor (.id .unit) h) (.leftUnitor h.ends.2)
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, _, _, k3, h, e⟩ := k1.form
      cases e
      obtain ⟨_, k4, e⟩ := k3.form
      cases e
      cases k4 with | unit => ?_
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.leftUnitorNat (G := signedComputad) _, ?k10, Orients.symm_heq ?k10 hg
        (leftUnitorNat_heq h.source_eq h.target_eq h.evalHom_heq)⟩
      exact .comp (.leftUnitor h.ends.1) h
  | _, _, _, _, .rightUnitorNat _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, h, k3, e⟩ := k2.form
      cases e
      obtain ⟨_, _, e⟩ := k3.form
      cases e
      refine ⟨_, Coherence.rightUnitorNat (G := signedComputad) _, ?k11, hf.symm_heq ?k11
        (rightUnitorNat_heq h.source_eq h.target_eq h.evalHom_heq)⟩
      exact .comp h (.rightUnitor h.ends.2)
    · obtain ⟨_, _, _, h, k1, rfl⟩ := hg.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      refine ⟨_, Coherence.rightUnitorNat (G := signedComputad) _, ?k12, Orients.symm_heq ?k12 hg
        (rightUnitorNat_heq h.source_eq h.target_eq h.evalHom_heq)⟩
      exact .comp (.rightUnitor h.ends.1) (.tensor h (.id .unit))
  | _, _, _, _, .braidingNat _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, _, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, _, _, h₂, h₁, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.braidingNat (G := signedComputad) _ _, ?k13, hf.symm_heq ?k13
        (braidingNat_heq h₁.source_eq h₁.target_eq h₂.source_eq h₂.target_eq h₁.evalHom_heq
        h₂.evalHom_heq)⟩
      exact .comp (.tensor h₁ h₂) (.braiding h₁.ends.2 h₂.ends.2)
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, _, _, h₁, h₂, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k2.form
      cases e
      refine ⟨_, Coherence.braidingNat (G := signedComputad) _ _, ?k14, Orients.symm_heq ?k14 hg
        (braidingNat_heq h₁.source_eq h₁.target_eq h₂.source_eq h₂.target_eq h₁.evalHom_heq
        h₂.evalHom_heq)⟩
      exact .comp (.braiding h₁.ends.1 h₂.ends.1) (.tensor h₂ h₁)
  | _, _, _, _, .pentagonator _ _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, _, _, _, k3, k4, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, ha, hb, hc, e⟩ := k3.form
      cases e
      obtain ⟨_, hd, e⟩ := k4.form
      cases e
      obtain ⟨_, _, _, k5, k6, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, _, _, e⟩ := k5.form
      cases e
      obtain ⟨_, _, _, _, _, _, k7, k8, e⟩ := k6.form
      cases e
      obtain ⟨_, _, e⟩ := k7.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k8.form
      cases e
      exact ⟨_, Coherence.pentagonator (G := signedComputad) _ _ _ _, .comp (.assoc (ha.tensor hb)
        hc hd) (.assoc ha hb (hc.tensor hd)), congr_obj₄ (fun a b c d : presentation.Free =>
        SymmetricMonoidalBicategoryData.pentagonator a b c d) ha.evalObj_eq hb.evalObj_eq
        hc.evalObj_eq hd.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, hc, hd, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, ha, hb, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.pentagonator (G := signedComputad) _ _ _ _, .comp (.tensor (.assoc ha hb
        hc) (.id hd)) (.comp (.assoc ha (hb.tensor hc) hd) (.tensor (.id ha) (.assoc hb hc hd))),
        congr_obj₄ (fun a b c d : presentation.Free => SymmetricMonoidalBicategoryData.pentagonator
        a b c d) ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq hd.evalObj_eq⟩
  | _, _, _, _, .middleUnit _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, _, _, _, k3, k4, e⟩ := k1.form
      cases e
      obtain ⟨_, ha, e⟩ := k3.form
      cases e
      obtain ⟨_, hb, e⟩ := k4.form
      cases e
      obtain ⟨_, _, _, k5, k6, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, _, _, e⟩ := k5.form
      cases e
      obtain ⟨_, _, _, _, _, _, k7, k8, e⟩ := k6.form
      cases e
      obtain ⟨_, _, e⟩ := k7.form
      cases e
      obtain ⟨_, _, e⟩ := k8.form
      cases e
      exact ⟨_, Coherence.middleUnit (G := signedComputad) _ _, .id (.tensor ha hb), congr_obj₂
        (fun a b : presentation.Free => SymmetricMonoidalBicategoryData.middleUnit a b)
        ha.evalObj_eq hb.evalObj_eq⟩
    · obtain ⟨_, k1, e⟩ := hg.form
      cases e
      cases k1 with | tensor ha hb => ?_
      exact ⟨_, Coherence.middleUnit (G := signedComputad) _ _, .comp (.tensor (.rightUnitor ha)
        (.id hb)) (.comp (.assoc ha .unit hb) (.tensor (.id ha) (.leftUnitor hb))), congr_obj₂ (fun
        a b : presentation.Free => SymmetricMonoidalBicategoryData.middleUnit a b) ha.evalObj_eq
        hb.evalObj_eq⟩
  | _, _, _, _, .leftUnit _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, _, _, _, k1, k2, e⟩ := hf.form
      cases e
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, hb, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.leftUnit (G := signedComputad) _ _, .comp (.assoc .unit ha hb)
        (.leftUnitor (ha.tensor hb)), congr_obj₂ (fun a b : presentation.Free =>
        SymmetricMonoidalBicategoryData.leftUnit a b) ha.evalObj_eq hb.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, ha, hb, e⟩ := k1.form
      cases e
      obtain ⟨_, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.leftUnit (G := signedComputad) _ _, .tensor (.leftUnitor ha) (.id hb),
        congr_obj₂ (fun a b : presentation.Free => SymmetricMonoidalBicategoryData.leftUnit a b)
        ha.evalObj_eq hb.evalObj_eq⟩
  | _, _, _, _, .rightUnit _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, _, _, _, k1, k2, e⟩ := hf.form
      cases e
      obtain ⟨_, ha, e⟩ := k1.form
      cases e
      obtain ⟨_, hb, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.rightUnit (G := signedComputad) _ _, .comp (.rightUnitor (ha.tensor hb))
        (.assoc ha hb .unit), congr_obj₂ (fun a b : presentation.Free =>
        SymmetricMonoidalBicategoryData.rightUnit a b) ha.evalObj_eq hb.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, ha, hb, k3, e⟩ := k2.form
      cases e
      cases k3 with | unit => ?_
      exact ⟨_, Coherence.rightUnit (G := signedComputad) _ _, .tensor (.id ha) (.rightUnitor hb),
        congr_obj₂ (fun a b : presentation.Free => SymmetricMonoidalBicategoryData.rightUnit a b)
        ha.evalObj_eq hb.evalObj_eq⟩
  | _, _, _, _, .hexagonatorForward _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, ha, hb, hc, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, k3, k4, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, e⟩ := k3.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k4.form
      cases e
      exact ⟨_, Coherence.hexagonatorForward (G := signedComputad) _ _ _, .comp (.tensor (.braiding
        ha hb) (.id hc)) (.comp (.assoc hb ha hc) (.tensor (.id hb) (.braiding ha hc))), congr_obj₃
        (fun a b c : presentation.Free => SymmetricMonoidalBicategoryData.hexagonatorForward a b c)
        ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, _, _, k3, k4, e⟩ := k1.form
      cases e
      obtain ⟨_, _, ha, hb, e⟩ := k3.form
      cases e
      obtain ⟨_, hc, e⟩ := k4.form
      cases e
      obtain ⟨_, _, _, k5, k6, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, _, _, e⟩ := k5.form
      cases e
      obtain ⟨_, _, _, _, _, _, k7, k8, e⟩ := k6.form
      cases e
      obtain ⟨_, _, e⟩ := k7.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k8.form
      cases e
      exact ⟨_, Coherence.hexagonatorForward (G := signedComputad) _ _ _, .comp (.assoc ha hb hc)
        (.comp (.braiding ha (hb.tensor hc)) (.assoc hb hc ha)), congr_obj₃ (fun a b c :
        presentation.Free => SymmetricMonoidalBicategoryData.hexagonatorForward a b c)
        ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq⟩
  | _, _, _, _, .hexagonatorReverse _ _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hf.form
      obtain ⟨_, _, _, ha, hb, hc, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, k3, k4, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, e⟩ := k3.form
      cases e
      obtain ⟨_, _, _, _, _, _, e⟩ := k4.form
      cases e
      exact ⟨_, Coherence.hexagonatorReverse (G := signedComputad) _ _ _, .comp (.tensor (.id ha)
        (.braiding hb hc)) (.comp (.assocInv ha hc hb) (.tensor (.braiding ha hc) (.id hb))),
        congr_obj₃ (fun a b c : presentation.Free =>
        SymmetricMonoidalBicategoryData.hexagonatorReverse a b c) ha.evalObj_eq hb.evalObj_eq
        hc.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, _, _, _, _, k3, k4, e⟩ := k1.form
      cases e
      obtain ⟨_, ha, e⟩ := k3.form
      cases e
      obtain ⟨_, _, hb, hc, e⟩ := k4.form
      cases e
      obtain ⟨_, _, _, k5, k6, rfl⟩ := k2.form
      obtain ⟨_, _, _, _, _, _, e⟩ := k5.form
      cases e
      obtain ⟨_, _, _, _, _, _, k7, k8, e⟩ := k6.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k7.form
      cases e
      obtain ⟨_, _, e⟩ := k8.form
      cases e
      exact ⟨_, Coherence.hexagonatorReverse (G := signedComputad) _ _ _, .comp (.assocInv ha hb
        hc) (.comp (.braiding (ha.tensor hb) hc) (.assocInv hc ha hb)), congr_obj₃ (fun a b c :
        presentation.Free => SymmetricMonoidalBicategoryData.hexagonatorReverse a b c)
        ha.evalObj_eq hb.evalObj_eq hc.evalObj_eq⟩
  | _, _, _, _, .syllepsis _ _, _, _ => by
    refine ⟨fun hf => ?_, fun hg => ?_⟩
    · obtain ⟨_, k1, e⟩ := hf.form
      cases e
      cases k1 with | tensor ha hb => ?_
      exact ⟨_, Coherence.syllepsis (G := signedComputad) _ _, .comp (.braiding ha hb) (.braiding
        hb ha), congr_obj₂ (fun a b : presentation.Free =>
        SymmetricMonoidalBicategoryData.syllepsis a b) ha.evalObj_eq hb.evalObj_eq⟩
    · obtain ⟨_, _, _, k1, k2, rfl⟩ := hg.form
      obtain ⟨_, _, ha, hb, e⟩ := k1.form
      cases e
      obtain ⟨_, _, _, _, e⟩ := k2.form
      cases e
      exact ⟨_, Coherence.syllepsis (G := signedComputad) _ _, .id (.tensor ha hb), congr_obj₂ (fun
        a b : presentation.Free => SymmetricMonoidalBicategoryData.syllepsis a b) ha.evalObj_eq
        hb.evalObj_eq⟩

/-- A generator between normalised sentences is its own value in the universal model. -/
theorem hom₂_heq {v w : Word Unit} {f g : Sentence Elbow v w} (η : Cell f g)
    (hf : normalise (P := presentation) f = f) (hg : normalise (P := presentation) g = g) :
    HEq ((Free.universalModel (P := presentation)).hom₂ η)
      (Free.ofHom₂ (P := presentation) (a := Free.mk v) (b := Free.mk w) (f := f) (g := g) η) :=
  Free.eval₂_universalModel_heq
    (Paragraph.of (G := presentation.toSymmetricMonoidalComputad) η) hf hg

/-- An orientation of the source of a cusp or symmetry cell extends to the cell. -/
theorem exists_orients_generator {v w : Word Unit} {f g : Sentence Elbow v w} {η : Cell f g}
    (hη : IsCuspOrTwist η) {x y : Word Point} {f' : Sentence SignedElbow x y}
    (hf : Orients f f') :
    ∃ (g' : Sentence SignedElbow x y) (η' : SignedCell f' g'), Orients g g' ∧
      HEq ((Free.universalModel (P := presentation)).hom₂ η) (forgetSigns.hom₂ η') := by
  cases hη with
  | cuspDeath =>
    obtain ⟨_, _, _, h₀, r₁, rfl⟩ := hf.form
    obtain ⟨_, _, _, h₁, r₂, rfl⟩ := r₁.form
    obtain ⟨_, _, _, h₂, r₃, rfl⟩ := r₂.form
    obtain ⟨_, _, _, h₃, h₄, rfl⟩ := r₃.form
    obtain ⟨_, hp, e⟩ := h₀.form
    cases e
    cases hp with | of p => ?_
    obtain ⟨_, _, _, _, _, _, hid, hc, e⟩ := h₁.form
    cases e
    obtain ⟨_, _, e⟩ := hid.form
    cases e
    cases hc with | @coev q r hqr => ?_
    obtain ⟨_, _, _, _, _, _, e⟩ := h₂.form
    cases e
    obtain ⟨_, _, _, _, _, _, he, hid, e⟩ := h₃.form
    cases e
    cases he with | ev hpq => ?_
    obtain ⟨_, _, e⟩ := hid.form
    cases e
    obtain ⟨_, _, e⟩ := h₄.form
    cases e
    obtain rfl : r = p := by
      cases p <;> cases q <;> cases r <;> first | rfl | exact absurd rfl hpq | exact absurd rfl hqr
    exact ⟨_, .cuspDeath hpq, .id (.of _), hom₂_heq _ rfl rfl⟩
  | cuspBirth =>
    obtain ⟨_, hp, e⟩ := hf.form
    cases e
    cases hp with | of p => ?_
    obtain ⟨q, hpq⟩ : ∃ q : Point, p ≠ q := by
      cases p
      · exact ⟨.minus, nofun⟩
      · exact ⟨.plus, nofun⟩
    exact ⟨_, .cuspBirth hpq, .comp (.rightUnitor (.of p)) (.comp (.tensor (.id (.of p))
      (.coev hpq.symm)) (.comp (.assocInv (.of p) (.of q) (.of p))
        (.comp (.tensor (.ev hpq) (.id (.of p))) (.leftUnitor (.of p))))), hom₂_heq _ rfl rfl⟩
  | evUntwist =>
    obtain ⟨_, _, _, hb, he, rfl⟩ := hf.form
    obtain ⟨_, _, hp, hq, e⟩ := hb.form
    cases e
    cases hp with | of p => ?_
    cases hq with | of q => ?_
    cases he with | ev h => ?_
    exact ⟨_, .evUntwist h.symm, .ev h.symm, hom₂_heq _ rfl rfl⟩
  | evTwist =>
    cases hf with | ev h => ?_
    exact ⟨_, .evTwist h, .comp (.braiding (.of _) (.of _)) (.ev h.symm), hom₂_heq _ rfl rfl⟩
  | coevUntwist =>
    obtain ⟨_, _, _, he, hb, rfl⟩ := hf.form
    cases he with | coev h => ?_
    obtain ⟨_, _, hp, hq, e⟩ := hb.form
    cases e
    exact ⟨_, .coevUntwist h.symm, .coev h.symm, hom₂_heq _ rfl rfl⟩
  | coevTwist =>
    cases hf with | coev h => ?_
    exact ⟨_, .coevTwist h, .comp (.coev h.symm) (.braiding (.of _) (.of _)), hom₂_heq _ rfl rfl⟩

/-- An orientation of the source of a pasting of cusps and symmetry cells extends to an oriented
pasting with the same value. -/
theorem exists_orients_paragraph : ∀ {v w : Word Unit} {f g : Sentence Elbow v w}
    (P : (restrictComputad twists).Paragraph f g) {x y : Word Point}
    {f' : Sentence SignedElbow x y}, Orients f f' →
    ∃ (g' : Sentence SignedElbow x y) (P' : signedComputad.Paragraph f' g'), Orients g g' ∧
      HEq (twistsReading.eval₂ P) (forgetSigns.eval₂ P')
  | _, _, _, _, .of η, _, _, _, hf => by
    obtain ⟨g', η', hg, h⟩ := exists_orients_generator η.2 hf
    exact ⟨g', .of η', hg, h⟩
  | _, _, _, _, .id _, _, _, f', hf =>
    ⟨f', Paragraph.id (G := signedComputad) f', hf,
      id₂_heq hf.source_eq hf.target_eq hf.evalHom_heq⟩
  | _, _, _, _, .coh c, _, _, _, hf => by
    obtain ⟨g', c', hg, h⟩ := (exists_orients_coherence c).1 hf
    exact ⟨g', .coh c', hg, hom_heq hf.source_eq hf.target_eq hf.evalHom_heq hg.evalHom_heq h⟩
  | _, _, _, _, .cohInv c, _, _, _, hg => by
    obtain ⟨f', c', hf, h⟩ := (exists_orients_coherence c).2 hg
    exact ⟨f', .cohInv c', hf, inv_heq hf.source_eq hf.target_eq hf.evalHom_heq hg.evalHom_heq h⟩
  | _, _, _, _, .comp η θ, _, _, _, hf => by
    obtain ⟨g', η', hg, hη⟩ := exists_orients_paragraph η hf
    obtain ⟨k', θ', hk, hθ⟩ := exists_orients_paragraph θ hg
    exact ⟨k', .comp η' θ', hk, comp₂_heq hf.source_eq hf.target_eq hf.evalHom_heq
      hg.evalHom_heq hk.evalHom_heq hη hθ⟩
  | _, _, _, _, .whiskerLeft _ η, _, _, _, h => by
    obtain ⟨_, e', g', he, hg, rfl⟩ := h.form
    obtain ⟨k', η', hk, hη⟩ := exists_orients_paragraph η hg
    exact ⟨_, Paragraph.whiskerLeft (G := signedComputad) e' η', .comp he hk,
      whiskerLeft_heq he.source_eq he.target_eq hg.target_eq he.evalHom_heq hg.evalHom_heq
        hk.evalHom_heq hη⟩
  | _, _, _, _, .whiskerRight η _, _, _, _, h => by
    obtain ⟨_, f', e', hf, he, rfl⟩ := h.form
    obtain ⟨g', η', hg, hη⟩ := exists_orients_paragraph η hf
    exact ⟨_, Paragraph.whiskerRight (G := signedComputad) η' e', .comp hg he,
      whiskerRight_heq hf.source_eq hf.target_eq he.target_eq hf.evalHom_heq hg.evalHom_heq
        he.evalHom_heq hη⟩
  | _, _, _, _, .tensor η θ, _, _, _, h => by
    obtain ⟨_, _, _, _, f', k', hf, hk, e⟩ := h.form
    cases e
    obtain ⟨g', η', hg, hη⟩ := exists_orients_paragraph η hf
    obtain ⟨l', θ', hl, hθ⟩ := exists_orients_paragraph θ hk
    exact ⟨_, Paragraph.tensor (G := signedComputad) η' θ', .tensor hg hl,
      tensorHom₂_heq hf.source_eq hf.target_eq hk.source_eq hk.target_eq hf.evalHom_heq
        hg.evalHom_heq hk.evalHom_heq hl.evalHom_heq hη hθ⟩

end Canon.Bord2.Unoriented
