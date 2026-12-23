/-
Pointed 1-morphisms given by labels between frames.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointAdjunctions
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Laws

/-!
# Pointed 1-morphisms given by labels

Let `q` and `r` be points with frames. A pointing `σ : r ⟶ q ≫ g` is labelled by a 1-morphism `G`
of `R` between the objects of the frames when `G` is `g` in the frames and `σ` is a class with a
right generator from the point to the point followed by `G`. Composing a pointing `π : q ⟶ t` in
the frame of `q` with a labelled one gives a pointing of `t ≫ g`, and composites of good
2-morphisms with labelled ones on either side are good.

* `BraidedDualizability.RigidField.LabelledPointing`: pointed 1-morphisms given by labels.
* `BraidedDualizability.RigidField.LabelledPointing.compose`: composite pointings.
* `BraidedDualizability.RigidField.isGood_whiskerRight_of_witness`,
  `isGood_whiskerLeft_of_witness`: composites of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x y : B}
  {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {r : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r} {g g' : x ⟶ y}

/-- A 1-morphism followed by a labelled 1-morphism in the frame of the target, identified with the
composite of what the two are in the frames. -/
def composeIso {D : vectObj P C₀ ⟶ b.obj} (e : labelHom P C₀ D ≫ b.equiv.hom ≅ t)
    {G : b.obj ⟶ b'.obj} (ψ : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g) :
    labelHom P C₀ (D ≫ G) ≫ b'.equiv.hom ≅ t ≫ g :=
  whiskerRightIso (((oneLabels P).transportData C₀).mapComp D G) b'.equiv.hom ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ψ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e g

/-- The identification is natural in the first 1-morphism. -/
theorem composeIso_naturality_left {D D' : vectObj P C₀ ⟶ b.obj}
    (e : labelHom P C₀ D ≫ b.equiv.hom ≅ t) (e' : labelHom P C₀ D' ≫ b.equiv.hom ≅ t')
    {G : b.obj ⟶ b'.obj} (ψ : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g) (φ : D ⟶ D')
    (μ : t ⟶ t') (h : e.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ e'.hom) :
    (composeIso e ψ).hom ≫ μ ▷ g =
      labelCell P C₀ (φ ▷ G) ▷ b'.equiv.hom ≫ (composeIso e' ψ).hom := by
  have h' := congrArg (· ▷ g) h
  simp only [comp_whiskerRight] at h'
  simp only [composeIso, labelCell, TransportData.map_whiskerRight, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc, h',
    inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- The identification is natural in the labelled 1-morphism. -/
theorem composeIso_naturality_right {D : vectObj P C₀ ⟶ b.obj}
    (e : labelHom P C₀ D ≫ b.equiv.hom ≅ t) {G G' : b.obj ⟶ b'.obj}
    (ψ : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g)
    (ψ' : labelHom P C₀ G' ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g') (θ : G ⟶ G') (M : g ⟶ g')
    (h : ψ.hom ≫ b.equiv.hom ◁ M = labelCell P C₀ θ ▷ b'.equiv.hom ≫ ψ'.hom) :
    (composeIso e ψ).hom ≫ t ◁ M =
      labelCell P C₀ (D ◁ θ) ▷ b'.equiv.hom ≫ (composeIso e ψ').hom := by
  have h' := congrArg (labelHom P C₀ D ◁ ·) h
  simp only [Bicategory.whiskerLeft_comp] at h'
  simp only [composeIso, labelCell, TransportData.map_whiskerLeft, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  rw [associator_naturality_middle_assoc, ← reassoc_of% h', associator_inv_naturality_right_assoc,
    ← whisker_exchange]

variable (b b') in
/-- A pointing `σ : r ⟶ q ≫ g` given by a labelled 1-morphism between the frames. -/
structure LabelledPointing (σ : r ⟶ q ≫ g) where
  /-- The 1-morphism. -/
  one : b.obj ⟶ b'.obj
  mem : IsOneIn P C₀ R one
  /-- The class from the point. -/
  gen : pointLabel P C₀ b'.obj ⟶ pointLabel P C₀ b.obj ≫ one
  hasRightGenerator : HasRightGenerator P gen
  /-- Its identification with `g` in the frames. -/
  iso : labelHom P C₀ one ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g
  eq : b'.iso.inv ≫ labelCell P C₀ gen ▷ b'.equiv.hom ≫ (composeIso b.iso iso).hom = σ

/-- The composite of two 1-morphisms of `R` is one. -/
theorem IsOneIn.comp {i j l : (oneLabels P).Bicat C₀} {f : i ⟶ j} {f' : j ⟶ l}
    (hf : IsOneIn P C₀ R f) (hf' : IsOneIn P C₀ R f') : IsOneIn P C₀ R (f ≫ f') :=
  R.one_composite
    (oneComposite (⊤ : SubBrTens k) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f')).2
    hf hf'

variable {π : q ⟶ t} {π' : q ⟶ t'} {σ : r ⟶ q ≫ g} {σ' : r ⟶ q ≫ g'}

/-- The composite of a pointing with a labelled one. -/
def LabelledPointing.compose (c : LabelledPointing b b' σ) (a : Pointing b π) :
    Pointing b' (σ ≫ π ▷ g) where
  one := a.one ≫ c.one
  mem := a.mem.comp c.mem
  gen := c.gen ≫ a.gen ▷ c.one
  hasRightGenerator :=
    c.hasRightGenerator.comp (hasRightGenerator_whiskerRight a.hasRightGenerator c.one)
  iso := composeIso a.iso c.iso
  eq := by
    have h : b.iso.hom ≫ π = labelCell P C₀ a.gen ▷ b.equiv.hom ≫ a.iso.hom :=
      ((Iso.inv_comp_eq b.iso).1 a.eq).symm
    refine Eq.trans ?_ (congrArg (· ≫ π ▷ g) c.eq)
    simp only [labelCell, CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc]
    rw [composeIso_naturality_left b.iso a.iso c.iso a.gen π h]

/-- Good 2-morphisms composed on the right with a labelled pointing are good. -/
theorem isGood_whiskerRight_of_witness (c : LabelledPointing b b' σ) {a : Pointing b π}
    {a' : Pointing b π'} {μ : t ⟶ t'} {φ : a.one ⟶ a'.one} (hφ : IsTwoIn P C₀ R φ)
    (h : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom) :
    IsGood P C₀ R (σ ≫ π ▷ g) (σ ≫ π' ▷ g) (μ ▷ g) :=
  ⟨b', c.compose a, c.compose a', φ ▷ c.one, hφ.whiskerRight c.mem,
    composeIso_naturality_left a.iso a'.iso c.iso φ μ h⟩

/-- A pointing composed on the left with a 2-morphism of `R` between labelled pointings is
good. -/
theorem isGood_whiskerLeft_of_witness (c : LabelledPointing b b' σ)
    (c' : LabelledPointing b b' σ') (a : Pointing b π) {M : g ⟶ g'} {θ : c.one ⟶ c'.one}
    (hθ : IsTwoIn P C₀ R θ)
    (h : c.iso.hom ≫ b.equiv.hom ◁ M = labelCell P C₀ θ ▷ b'.equiv.hom ≫ c'.iso.hom) :
    IsGood P C₀ R (σ ≫ π ▷ g) (σ' ≫ π ▷ g') (t ◁ M) :=
  ⟨b', c.compose a, c'.compose a, a.one ◁ θ, hθ.whiskerLeft a.mem,
    composeIso_naturality_right a.iso c.iso c'.iso θ M h⟩

end BraidedDualizability.RigidField

end
