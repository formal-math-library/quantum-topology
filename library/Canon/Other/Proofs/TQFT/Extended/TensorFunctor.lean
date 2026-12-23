import Canon.Other.Proofs.TQFT.Extended.Sum
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Disjoint union as a pseudofunctor

The conditions on 2-bordisms do not mention lengths, so two Moore bordisms with the same underlying
curve are isomorphic by the cylinder on that curve. Composition commutes strictly with disjoint
union once the summands are given equal lengths, and these isomorphisms make disjoint union a
pseudofunctor in two variables.

## Main definitions

* `MooreBordism.withLength`: a bordism with a larger length.
* `TwoCell.shapeIso`: the isomorphism of bordisms with the same curve.
* `BordismPoints.compDisjUnionIso`: disjoint union commutes with composition.
* `BordismPoints.tensorFunctor`: disjoint union as a pseudofunctor.
-/

open Set Filter Topology CategoryTheory

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z Z' W W' : BordismPoints ε}

/-- A bordism with a larger length and the same curve. -/
def MooreBordism.withLength (M : MooreBordism X Y) (L : ℝ) (hL : M.length ≤ L) :
    MooreBordism X Y where
  length := L
  toSubmanifold := M.toSubmanifold
  length_nonneg := M.length_nonneg.trans hL
  isCompact_slab := M.isCompact_inter 0 L
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    exact ⟨δ, hδ, hX,
      hY.mono fun q hq => ⟨show M.length - δ < q.1 by linarith [mem_Ioi.1 hq.1], trivial⟩⟩

namespace TwoBordism

variable {M M' N N' : MooreBordism X Y}

/-- A 2-bordism read between bordisms with the same curves as its ends. -/
def reshape (S : TwoBordism M N) (hM : M.toSubmanifold = M'.toSubmanifold)
    (hN : N.toSubmanifold = N'.toSubmanifold) : TwoBordism M' N' where
  toSubmanifold := S.toSubmanifold
  isCompact_inter := S.isCompact_inter
  exists_bottom := hM ▸ S.exists_bottom
  exists_top := hN ▸ S.exists_top
  exists_left := S.exists_left
  exists_right := S.exists_right

/-- A cylinder between bordisms with the same curve is a left unit for vertical composition. -/
theorem isVertComp_reshape_left (S : TwoBordism M N) (h : M'.toSubmanifold = M.toSubmanifold) :
    IsVertComp ((TwoBordism.id M').reshape rfl h) S (S.reshape h.symm rfl) := by
  obtain ⟨a, ha⟩ := S.exists_below
  refine ⟨0, a - 1, a, sub_one_lt a, ?_, ?_, ?_, ?_⟩
  · show AgreeOn _ M'.toSubmanifold.cylinder _
    rw [h]
    exact .refl _ _
  · rwa [SignedSubmanifold.translate_zero]
  · show AgreeOn _ S.toSubmanifold M'.toSubmanifold.cylinder
    rwa [h]
  · rw [SignedSubmanifold.translate_zero]
    exact .refl _ _

end TwoBordism

namespace TwoCell

variable {M N P : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- The cylinder on a curve as a 2-morphism between two bordisms which have that curve. -/
def ofShapeEq (h : M.toSubmanifold = N.toSubmanifold) : M ⟶ N :=
  TwoCell.mk ((TwoBordism.id M).reshape rfl h)

/-- An identification of bordisms is the cylinder on their curve. -/
theorem eqToHom_eq_ofShapeEq (h : M = N) :
    eqToHom h = ofShapeEq (congrArg MooreBordism.toSubmanifold h) := by
  subst h
  rfl

/-- Cylinders between bordisms with the same curve compose. -/
theorem ofShapeEq_trans (h : M.toSubmanifold = N.toSubmanifold)
    (h' : N.toSubmanifold = P.toSubmanifold) :
    ofShapeEq h ≫ ofShapeEq h' = ofShapeEq (h.trans h') :=
  (TwoCell.vcomp_mk (TwoBordism.isVertComp_reshape_left ((TwoBordism.id N).reshape rfl h') h)).trans
    (congrArg TwoCell.mk (TwoBordism.ext (congrArg SignedSubmanifold.cylinder h).symm))

/-- Two bordisms with the same curve are isomorphic by the cylinder on it. -/
def shapeIso (h : M.toSubmanifold = N.toSubmanifold) : M ≅ N where
  hom := ofShapeEq h
  inv := ofShapeEq h.symm
  hom_inv_id := (ofShapeEq_trans _ _).trans (eqToHom_eq_ofShapeEq (Eq.refl M)).symm
  inv_hom_id := (ofShapeEq_trans _ _).trans (eqToHom_eq_ofShapeEq (Eq.refl N)).symm

/-- The disjoint union of invertible 2-morphisms. -/
def disjUnionIso (e : M ≅ N) (e' : M' ≅ N') : M.disjUnion M' ≅ N.disjUnion N' where
  hom := TwoCell.disjUnion e.hom e'.hom
  inv := TwoCell.disjUnion e.inv e'.inv
  hom_inv_id := (disjUnion_comp _ _ _ _).symm.trans
    (by rw [e.hom_inv_id, e'.hom_inv_id, id_disjUnion_id])
  inv_hom_id := (disjUnion_comp _ _ _ _).symm.trans
    (by rw [e.inv_hom_id, e'.inv_hom_id, id_disjUnion_id])

/-- The disjoint union of two identifications of bordisms is an identification. -/
theorem disjUnion_eqToHom (h : M = N) (h' : M' = N') :
    (TwoCell.disjUnion (eqToHom h) (eqToHom h') : M.disjUnion M' ⟶ N.disjUnion N') =
      eqToHom (congr_arg₂ MooreBordism.disjUnion h h') := by
  subst h h'
  exact id_disjUnion_id _ _

end TwoCell

/-- Horizontal composition of two isomorphisms, the first acting first. -/
private def hIso {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (p : f ≅ f')
    (q : g ≅ g') : f ≫ g ≅ f' ≫ g' :=
  Bicategory.whiskerRightIso p g ≪≫ Bicategory.whiskerLeftIso f' q

namespace BordismPoints

open Bicategory

/-- The disjoint union of two 1-morphisms of the bordism bicategory. -/
abbrev sumHom (f : X ⟶ Y) (f' : X' ⟶ Y') : X.disjUnion X' ⟶ Y.disjUnion Y' :=
  MooreBordism.disjUnion f f'

/-- The disjoint union of two 2-morphisms of the bordism bicategory. -/
abbrev sumHom₂ {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} (a : f ⟶ f₁) (a' : f' ⟶ f₁') :
    (sumHom f f') ⟶ (sumHom f₁ f₁') :=
  TwoCell.disjUnion a a'

/-- The disjoint union of two invertible 2-morphisms of the bordism bicategory. -/
abbrev sumIso {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} (a : f ≅ f₁) (a' : f' ≅ f₁') :
    (sumHom f f') ≅ (sumHom f₁ f₁') :=
  TwoCell.disjUnionIso a a'

/-- Disjoint union respects vertical composition. -/
theorem sumHom₂_comp {f f₁ f₂ : X ⟶ Y} {f' f₁' f₂' : X' ⟶ Y'} (a : f ⟶ f₁) (b : f₁ ⟶ f₂)
    (a' : f' ⟶ f₁') (b' : f₁' ⟶ f₂') :
    sumHom₂ (a ≫ b) (a' ≫ b') = sumHom₂ a a' ≫ sumHom₂ b b' :=
  TwoCell.disjUnion_comp a b a' b'

/-- Disjoint union respects identities of 1-morphisms. -/
theorem sumHom₂_id (f : X ⟶ Y) (f' : X' ⟶ Y') : sumHom₂ (𝟙 f) (𝟙 f') = 𝟙 (sumHom f f') :=
  TwoCell.id_disjUnion_id f f'

/-- Composition distributes over disjoint union where the first summands have equal lengths. -/
theorem disjUnion_comp_eq (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    (h : MooreBordism.length f = MooreBordism.length f') :
    (sumHom f f') ≫ (sumHom g g') = (sumHom (f ≫ g) (f' ≫ g')) :=
  MooreBordism.disjUnion_comp f f' g g' h

variable {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} {g g₁ : Y ⟶ Z} {g' g₁' : Y' ⟶ Z'}

/-- The disjoint union of two identity bordisms, whiskered on the right with equal lengths. -/
theorem disjUnion_whiskerRight (a : f ⟶ f₁) (a' : f' ⟶ f₁')
    (h : MooreBordism.length f = MooreBordism.length f')
    (h₁ : MooreBordism.length f₁ = MooreBordism.length f₁') :
    (sumHom₂ a a') ▷ (sumHom g g') =
      eqToHom (disjUnion_comp_eq f f' g g' h) ≫ sumHom₂ (a ▷ g) (a' ▷ g') ≫
        eqToHom (disjUnion_comp_eq f₁ f₁' g g' h₁).symm :=
  (congrArg (TwoCell.hcomp (TwoCell.disjUnion a a')) (sumHom₂_id g g').symm).trans
    (TwoCell.hcomp_disjUnion a (𝟙 g) a' (𝟙 g') h h₁)

/-- The disjoint union of 2-morphisms, whiskered on the left by bordisms of equal lengths. -/
theorem disjUnion_whiskerLeft (b : g ⟶ g₁) (b' : g' ⟶ g₁')
    (h : MooreBordism.length f = MooreBordism.length f') :
    (sumHom f f') ◁ (sumHom₂ b b') =
      eqToHom (disjUnion_comp_eq f f' g g' h) ≫ sumHom₂ (f ◁ b) (f' ◁ b') ≫
        eqToHom (disjUnion_comp_eq f f' g₁ g₁' h).symm :=
  (congrArg (fun x => TwoCell.hcomp x (TwoCell.disjUnion b b'))
    (sumHom₂_id f f').symm).trans
      (TwoCell.hcomp_disjUnion (𝟙 f) b (𝟙 f') b' h h)

/-- A bordism lengthened to the larger of its length and that of another. -/
def padFst (f : X ⟶ Y) (f' : X' ⟶ Y') : X ⟶ Y :=
  MooreBordism.withLength f (max (MooreBordism.length f) (MooreBordism.length f')) (le_max_left _ _)

/-- The second of two bordisms lengthened to the larger of their lengths. -/
def padSnd (f : X ⟶ Y) (f' : X' ⟶ Y') : X' ⟶ Y' :=
  MooreBordism.withLength f' (max (MooreBordism.length f) (MooreBordism.length f'))
    (le_max_right _ _)

/-- A bordism is isomorphic to its lengthening. -/
def padFstIso (f : X ⟶ Y) (f' : X' ⟶ Y') : f ≅ padFst f f' := TwoCell.shapeIso rfl

/-- The second of two bordisms is isomorphic to its lengthening. -/
def padSndIso (f : X ⟶ Y) (f' : X' ⟶ Y') : f' ≅ padSnd f f' := TwoCell.shapeIso rfl

/-- The two lengthened bordisms have equal lengths. -/
theorem length_pad (f : X ⟶ Y) (f' : X' ⟶ Y') :
    MooreBordism.length (padFst f f') = MooreBordism.length (padSnd f f') :=
  rfl

/-- Disjoint union commutes with composition at bordisms isomorphic to ones of which the first
two have equal lengths. -/
def lengthenedIso {f f₁ : X ⟶ Y} {f' f₁' : X' ⟶ Y'} {g g₁ : Y ⟶ Z} {g' g₁' : Y' ⟶ Z'} (p : f ≅ f₁)
    (p' : f' ≅ f₁') (q : g ≅ g₁) (q' : g' ≅ g₁')
    (h : MooreBordism.length f₁ = MooreBordism.length f₁') :
    (sumHom (f ≫ g) (f' ≫ g')) ≅ (sumHom f f') ≫ (sumHom g g') :=
  sumIso (hIso p q) (hIso p' q') ≪≫ eqToIso (disjUnion_comp_eq _ _ _ _ h).symm ≪≫
    (hIso (sumIso p p') (sumIso q q')).symm

/-- Disjoint union commutes with composition: lengthen the summands to equal lengths, where it
does so strictly, and shorten again. -/
def compDisjUnionIso (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    (sumHom (f ≫ g) (f' ≫ g')) ≅ (sumHom f f') ≫ (sumHom g g') :=
  lengthenedIso (padFstIso f f') (padSndIso f f') (padFstIso g g') (padSndIso g g')
      (length_pad f f')

private theorem whiskerRight_hIso {B : Type*} [Bicategory B] {a b c : B} {u u' ū ū' : a ⟶ b}
    {v v' : b ⟶ c} (p : u ≅ ū) (p' : u' ≅ ū') (q : v ≅ v') (m : ū ⟶ ū') :
    (p.hom ≫ m ≫ p'.inv) ▷ v ≫ (hIso p' q).hom = (hIso p q).hom ≫ m ▷ v' := by
  simp [hIso, whisker_exchange]

private theorem whiskerLeft_hIso {B : Type*} [Bicategory B] {a b c : B} {u ū : a ⟶ b}
    {v v' w w' : b ⟶ c} (p : u ≅ ū) (q : v ≅ w) (q' : v' ≅ w') (m : w ⟶ w') :
    u ◁ (q.hom ≫ m ≫ q'.inv) ≫ (hIso p q').hom = (hIso p q).hom ≫ ū ◁ m := by
  simp only [hIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp]
  simp

/-- Naturality of `lengthenedIso` in the first pair of bordisms. -/
theorem lengthenedIso_naturality_left {u ū : X ⟶ Y} {u' ū' : X' ⟶ Y'} {v v₁ : Y ⟶ Z}
    {v' v₁' : Y' ⟶ Z'} (p : f ≅ u) (p' : f' ≅ u') (r : f₁ ≅ ū) (r' : f₁' ≅ ū') (q : v ≅ v₁)
    (q' : v' ≅ v₁') (h : MooreBordism.length u = MooreBordism.length u')
    (h₁ : MooreBordism.length ū = MooreBordism.length ū') (a : f ⟶ f₁) (a' : f' ⟶ f₁') :
    sumHom₂ (a ▷ v) (a' ▷ v') ≫ (lengthenedIso r r' q q' h₁).hom =
      (lengthenedIso p p' q q' h).hom ≫ (sumHom₂ a a') ▷ (sumHom v v') := by
  obtain ⟨m, rfl⟩ : ∃ m, a = p.hom ≫ m ≫ r.inv := ⟨p.inv ≫ a ≫ r.hom, by simp⟩
  obtain ⟨m', rfl⟩ : ∃ m', a' = p'.hom ≫ m' ≫ r'.inv := ⟨p'.inv ≫ a' ≫ r'.hom, by simp⟩
  have e₁ : sumHom₂ ((p.hom ≫ m ≫ r.inv) ▷ v) ((p'.hom ≫ m' ≫ r'.inv) ▷ v') ≫
      (sumIso (hIso r q) (hIso r' q')).hom =
      (sumIso (hIso p q) (hIso p' q')).hom ≫ sumHom₂ (m ▷ v₁) (m' ▷ v₁') := by
    simp only [sumIso, TwoCell.disjUnionIso]
    rw [← sumHom₂_comp, ← sumHom₂_comp, whiskerRight_hIso, whiskerRight_hIso]
  have e₂ : (sumHom₂ (p.hom ≫ m ≫ r.inv) (p'.hom ≫ m' ≫ r'.inv)) ▷ (sumHom v v') ≫
      (hIso (sumIso r r') (sumIso q q')).hom =
      (hIso (sumIso p p') (sumIso q q')).hom ≫ (sumHom₂ m m') ▷ (sumHom v₁ v₁') := by
    rw [sumHom₂_comp, sumHom₂_comp]
    exact whiskerRight_hIso (sumIso p p') (sumIso r r') (sumIso q q') (sumHom₂ m m')
  rw [disjUnion_whiskerRight m m' h h₁] at e₂
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% e₁, ← cancel_mono (hIso (sumIso r r') (sumIso q q')).hom]
  simp [e₂]

/-- Naturality of `lengthenedIso` in the second pair of bordisms. -/
theorem lengthenedIso_naturality_right {u : X ⟶ Y} {u' : X' ⟶ Y'} {v v₁ : Y ⟶ Z}
    {v' v₁' : Y' ⟶ Z'} (p : f ≅ u) (p' : f' ≅ u') (q : g ≅ v) (q' : g' ≅ v') (r : g₁ ≅ v₁)
    (r' : g₁' ≅ v₁') (h : MooreBordism.length u = MooreBordism.length u') (b : g ⟶ g₁)
    (b' : g' ⟶ g₁') :
    sumHom₂ (f ◁ b) (f' ◁ b') ≫ (lengthenedIso p p' r r' h).hom =
      (lengthenedIso p p' q q' h).hom ≫ (sumHom f f') ◁ (sumHom₂ b b') := by
  obtain ⟨m, rfl⟩ : ∃ m, b = q.hom ≫ m ≫ r.inv := ⟨q.inv ≫ b ≫ r.hom, by simp⟩
  obtain ⟨m', rfl⟩ : ∃ m', b' = q'.hom ≫ m' ≫ r'.inv := ⟨q'.inv ≫ b' ≫ r'.hom, by simp⟩
  have e₁ : sumHom₂ (f ◁ (q.hom ≫ m ≫ r.inv)) (f' ◁ (q'.hom ≫ m' ≫ r'.inv)) ≫
      (sumIso (hIso p r) (hIso p' r')).hom =
      (sumIso (hIso p q) (hIso p' q')).hom ≫ sumHom₂ (u ◁ m) (u' ◁ m') := by
    simp only [sumIso, TwoCell.disjUnionIso]
    rw [← sumHom₂_comp, ← sumHom₂_comp, whiskerLeft_hIso, whiskerLeft_hIso]
  have e₂ : (sumHom f f') ◁ (sumHom₂ (q.hom ≫ m ≫ r.inv) (q'.hom ≫ m' ≫ r'.inv)) ≫
      (hIso (sumIso p p') (sumIso r r')).hom =
      (hIso (sumIso p p') (sumIso q q')).hom ≫ (sumHom u u') ◁ (sumHom₂ m m') := by
    rw [sumHom₂_comp, sumHom₂_comp]
    exact whiskerLeft_hIso (sumIso p p') (sumIso q q') (sumIso r r') (sumHom₂ m m')
  rw [disjUnion_whiskerLeft m m' h] at e₂
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% e₁, ← cancel_mono (hIso (sumIso p p') (sumIso r r')).hom]
  simp [e₂]

/-- Naturality of `compDisjUnionIso` in the first pair of bordisms. -/
theorem compDisjUnionIso_naturality_left (a : f ⟶ f₁) (a' : f' ⟶ f₁') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    sumHom₂ (a ▷ g) (a' ▷ g') ≫ (compDisjUnionIso f₁ f₁' g g').hom =
      (compDisjUnionIso f f' g g').hom ≫
        (sumHom₂ a a') ▷ (sumHom g g') :=
  lengthenedIso_naturality_left _ _ _ _ _ _ _ _ a a'

/-- Naturality of `compDisjUnionIso` in the second pair of bordisms. -/
theorem compDisjUnionIso_naturality_right (f : X ⟶ Y) (f' : X' ⟶ Y') (b : g ⟶ g₁) (b' : g' ⟶ g₁') :
    sumHom₂ (f ◁ b) (f' ◁ b') ≫ (compDisjUnionIso f f' g₁ g₁').hom =
      (compDisjUnionIso f f' g g').hom ≫
        (sumHom f f') ◁ (sumHom₂ b b') :=
  lengthenedIso_naturality_right _ _ _ _ _ _ _ b b'

instance {a : f ⟶ f₁} {a' : f' ⟶ f₁'} [IsIso a] [IsIso a'] : IsIso (sumHom₂ a a') :=
  (sumIso (asIso a) (asIso a')).isIso_hom

/-- The disjoint union of two identifications of 1-morphisms is an identification. -/
theorem sumHom₂_eqToHom (h : f = f₁) (h' : f' = f₁') :
    sumHom₂ (eqToHom h) (eqToHom h') = eqToHom (congr_arg₂ sumHom h h') := by
  subst h h'
  exact sumHom₂_id _ _

/-- Where the first two bordisms have equal lengths `lengthenedIso` is an identification. -/
theorem lengthenedIso_hom_of_length_eq {u : X ⟶ Y} {u' : X' ⟶ Y'} {v : Y ⟶ Z} {v' : Y' ⟶ Z'}
    (p : f ≅ u) (p' : f' ≅ u') (q : g ≅ v) (q' : g' ≅ v')
    (h₁ : MooreBordism.length u = MooreBordism.length u')
    (h : MooreBordism.length f = MooreBordism.length f') :
    (lengthenedIso p p' q q' h₁).hom = eqToHom (disjUnion_comp_eq f f' g g' h).symm := by
  rw [← cancel_mono (hIso (sumIso p p') (sumIso q q')).hom]
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  simp only [hIso, sumIso, TwoCell.disjUnionIso, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  erw [disjUnion_whiskerRight p.hom p'.hom h h₁, disjUnion_whiskerLeft q.hom q'.hom h₁]
  simp
  rw [← Category.assoc (sumHom₂ _ _), ← sumHom₂_comp]

/-- Where the summands have equal lengths `compDisjUnionIso` is an identification. -/
theorem compDisjUnionIso_hom_of_length_eq (h : MooreBordism.length f = MooreBordism.length f')
    (_ : MooreBordism.length g = MooreBordism.length g') :
    (compDisjUnionIso f f' g g').hom = eqToHom (disjUnion_comp_eq f f' g g' h).symm :=
  lengthenedIso_hom_of_length_eq _ _ _ _ _ h

variable {h : Z ⟶ W} {h' : Z' ⟶ W'}

/-- The associativity of `compDisjUnionIso` at six bordisms. -/
def IsAssocAt (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') (h : Z ⟶ W) (h' : Z' ⟶ W') :
    Prop :=
  sumHom₂ (α_ f g h).hom (α_ f' g' h').hom ≫ (compDisjUnionIso f f' (g ≫ h) (g' ≫ h')).hom ≫
      (sumHom f f') ◁ (compDisjUnionIso g g' h h').hom =
    (compDisjUnionIso (f ≫ g) (f' ≫ g') h h').hom ≫
      (compDisjUnionIso f f' g g').hom ▷ (sumHom h h') ≫ (α_ _ _ _).hom

/-- Associativity passes along isomorphisms of the first pair. -/
theorem isAssocAt_congr_first (p : f ≅ f₁) (p' : f' ≅ f₁')
    (H : IsAssocAt f₁ f₁' g g' h h') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom₂ p.hom p'.hom) ▷ ((sumHom g g') ≫ (sumHom h h')))]
  simp only [Category.assoc]
  rw [whisker_exchange]
  have n₁ := compDisjUnionIso_naturality_left p.hom p'.hom (g ≫ h) (g' ≫ h')
  have n₂ := compDisjUnionIso_naturality_left (p.hom ▷ g) (p'.hom ▷ g') h h'
  have n₃ := compDisjUnionIso_naturality_left p.hom p'.hom g g'
  have n₄ := congrArg (fun x => x ▷ (sumHom h h')) n₃
  simp only [comp_whiskerRight] at n₄
  rw [← reassoc_of% n₁, reassoc_of% (sumHom₂_comp (α_ f g h).hom (p.hom ▷ (g ≫ h))
    (α_ f' g' h').hom (p'.hom ▷ (g' ≫ h'))).symm, ← associator_naturality_left,
    ← associator_naturality_left, sumHom₂_comp, Category.assoc (sumHom₂ _ _), H, reassoc_of% n₂,
    reassoc_of% n₄, associator_naturality_left]

/-- Associativity passes along isomorphisms of the middle pair. -/
theorem isAssocAt_congr_middle (q : g ≅ g₁) (q' : g' ≅ g₁')
    (H : IsAssocAt f f' g₁ g₁' h h') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom f f') ◁ ((sumHom₂ q.hom q'.hom) ▷ (sumHom h h')))]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp, ← compDisjUnionIso_naturality_left q.hom q'.hom h h', whiskerLeft_comp,
    ← reassoc_of% (compDisjUnionIso_naturality_right f f' (q.hom ▷ h) (q'.hom ▷ h')),
    reassoc_of% (sumHom₂_comp (α_ f g h).hom (f ◁ q.hom ▷ h) (α_ f' g' h').hom
      (f' ◁ q'.hom ▷ h')).symm,
    ← associator_naturality_middle, ← associator_naturality_middle, sumHom₂_comp,
    Category.assoc (sumHom₂ _ _),
    H, reassoc_of% (compDisjUnionIso_naturality_left (f ◁ q.hom) (f' ◁ q'.hom) h h'),
    ← associator_naturality_middle]
  have n := congrArg (fun x => x ▷ (sumHom h h'))
    (compDisjUnionIso_naturality_right f f' q.hom q'.hom)
  simp only [comp_whiskerRight] at n
  rw [reassoc_of% n]

/-- Associativity passes along isomorphisms of the last pair. -/
theorem isAssocAt_congr_last {h₁ : Z ⟶ W} {h₁' : Z' ⟶ W'} (r : h ≅ h₁) (r' : h' ≅ h₁')
    (H : IsAssocAt f f' g g' h₁ h₁') : IsAssocAt f f' g g' h h' := by
  unfold IsAssocAt at H ⊢
  rw [← cancel_mono ((sumHom f f') ◁ (sumHom g g') ◁ (sumHom₂ r.hom r'.hom))]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp, ← compDisjUnionIso_naturality_right g g' r.hom r'.hom, whiskerLeft_comp,
    ← reassoc_of% (compDisjUnionIso_naturality_right f f' (g ◁ r.hom) (g' ◁ r'.hom)),
    reassoc_of% (sumHom₂_comp (α_ f g h).hom (f ◁ g ◁ r.hom) (α_ f' g' h').hom
      (f' ◁ g' ◁ r'.hom)).symm,
    ← associator_naturality_right, ← associator_naturality_right, sumHom₂_comp,
    Category.assoc (sumHom₂ _ _),
    H, reassoc_of% (compDisjUnionIso_naturality_right (f ≫ g) (f' ≫ g') r.hom r'.hom),
    ← associator_naturality_right, whisker_exchange_assoc]

/-- `compDisjUnionIso` is associative. -/
theorem compDisjUnionIso_assoc (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') (h : Z ⟶ W)
    (h' : Z' ⟶ W') : IsAssocAt f f' g g' h h' := by
  refine isAssocAt_congr_first (padFstIso f f') (padSndIso f f') ?_
  refine isAssocAt_congr_middle (padFstIso g g') (padSndIso g g') ?_
  refine isAssocAt_congr_last (padFstIso h h') (padSndIso h h') ?_
  have e : ∀ {a b c : BordismPoints ε} {a' b' c' : BordismPoints ε} (u : a ⟶ b) (u' : a' ⟶ b')
      (v : b ⟶ c) (v' : b' ⟶ c'), MooreBordism.length u = MooreBordism.length u' →
        MooreBordism.length v = MooreBordism.length v' →
          MooreBordism.length (u ≫ v) = MooreBordism.length (u' ≫ v') :=
    fun u u' v v' hu hv => congr_arg₂ (· + ·) hu hv
  unfold IsAssocAt
  rw [compDisjUnionIso_hom_of_length_eq (length_pad g g') (length_pad h h'),
    compDisjUnionIso_hom_of_length_eq (length_pad f f')
      (e _ _ _ _ (length_pad g g') (length_pad h h')),
    compDisjUnionIso_hom_of_length_eq (length_pad f f') (length_pad g g'),
    compDisjUnionIso_hom_of_length_eq (e _ _ _ _ (length_pad f f') (length_pad g g'))
      (length_pad h h')]
  simp [Strict.associator_eqToIso, sumHom₂_eqToHom, eqToHom_whiskerRight, whiskerLeft_eqToHom]

/-- `compDisjUnionIso` with an identity on the left is a left unitor. -/
theorem compDisjUnionIso_id_left (f : X ⟶ Y) (f' : X' ⟶ Y') :
    sumHom₂ (λ_ f).hom (λ_ f').hom = (compDisjUnionIso (𝟙 X) (𝟙 X') f f').hom ≫
      eqToHom (MooreBordism.id_disjUnion_id X X') ▷ (sumHom f f') ≫ (λ_ (sumHom f f')).hom := by
  have e : MooreBordism.length (𝟙 X) = MooreBordism.length (𝟙 X') := rfl
  rw [← cancel_mono (sumHom₂ (padFstIso f f').hom (padSndIso f f').hom), Category.assoc,
    Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
  rw [← reassoc_of% (compDisjUnionIso_naturality_right (𝟙 X) (𝟙 X') (padFstIso f f').hom
    (padSndIso f f').hom), compDisjUnionIso_hom_of_length_eq e (length_pad f f'),
    ← sumHom₂_comp, ← leftUnitor_naturality, ← leftUnitor_naturality,
    sumHom₂_comp]
  simp [Strict.leftUnitor_eqToIso, sumHom₂_eqToHom, eqToHom_whiskerRight]

/-- `compDisjUnionIso` with an identity on the right is a right unitor. -/
theorem compDisjUnionIso_id_right (f : X ⟶ Y) (f' : X' ⟶ Y') :
    sumHom₂ (ρ_ f).hom (ρ_ f').hom = (compDisjUnionIso f f' (𝟙 Y) (𝟙 Y')).hom ≫
      (sumHom f f') ◁ eqToHom (MooreBordism.id_disjUnion_id Y Y') ≫ (ρ_ (sumHom f f')).hom := by
  have e : MooreBordism.length (𝟙 Y) = MooreBordism.length (𝟙 Y') := rfl
  rw [← cancel_mono (sumHom₂ (padFstIso f f').hom (padSndIso f f').hom), Category.assoc,
    Category.assoc, ← rightUnitor_naturality]
  erw [whisker_exchange_assoc]
  rw [
    ← reassoc_of% (compDisjUnionIso_naturality_left (padFstIso f f').hom (padSndIso f f').hom
      (𝟙 Y) (𝟙 Y')), compDisjUnionIso_hom_of_length_eq (length_pad f f') e,
    ← sumHom₂_comp, ← rightUnitor_naturality, ← rightUnitor_naturality, sumHom₂_comp]
  simp [Strict.rightUnitor_eqToIso, sumHom₂_eqToHom, whiskerLeft_eqToHom]

/-- Disjoint union as a pseudofunctor of two variables: the tensor product of the bordism
bicategory. It preserves identities strictly, and composition by `compDisjUnionIso`.

-/
def tensorFunctor : Pseudofunctor (BordismPoints ε × BordismPoints ε) (BordismPoints ε) where
  obj X := X.1.disjUnion X.2
  map f := sumHom f.1 f.2
  map₂ η := sumHom₂ η.1 η.2
  map₂_id f := sumHom₂_id f.1 f.2
  map₂_comp η θ := sumHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := eqToIso (MooreBordism.id_disjUnion_id X.1 X.2)
  mapComp f g := compDisjUnionIso f.1 f.2 g.1 g.2
  map₂_whisker_left f g h η := by
    show sumHom₂ (f.1 ◁ η.1) (f.2 ◁ η.2) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact compDisjUnionIso_naturality_right f.1 f.2 η.1 η.2
  map₂_whisker_right η h := by
    show sumHom₂ (η.1 ▷ h.1) (η.2 ▷ h.2) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact compDisjUnionIso_naturality_left η.1 η.2 h.1 h.2
  map₂_associator f g h := by
    have H := compDisjUnionIso_assoc f.1 f.2 g.1 g.2 h.1 h.2
    unfold IsAssocAt at H
    show sumHom₂ (α_ f.1 g.1 h.1).hom (α_ f.2 g.2 h.2).hom =
      (compDisjUnionIso (f.1 ≫ g.1) (f.2 ≫ g.2) h.1 h.2).hom ≫
        (compDisjUnionIso f.1 f.2 g.1 g.2).hom ▷ (sumHom h.1 h.2) ≫
        (α_ _ _ _).hom ≫ (sumHom f.1 f.2) ◁ (compDisjUnionIso g.1 g.2 h.1 h.2).inv ≫
        (compDisjUnionIso f.1 f.2 (g.1 ≫ h.1) (g.2 ≫ h.2)).inv
    rw [← reassoc_of% H]
    simp
  map₂_left_unitor f := compDisjUnionIso_id_left f.1 f.2
  map₂_right_unitor f := compDisjUnionIso_id_right f.1 f.2

end BordismPoints

end Canon
