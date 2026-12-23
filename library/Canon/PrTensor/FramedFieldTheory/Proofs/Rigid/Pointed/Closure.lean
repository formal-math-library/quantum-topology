/-
The closure laws of valid pointings and good 2-morphisms.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Reframe
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Values

/-!
# The closure laws

Suppose that over a sub-4-category `R` the points of objects are 1-morphisms, labels are
2-morphisms when they are so after whiskering by the point, every valid pointing of a 1-morphism
between points is labelled in all frames, and goodness does not depend on the identifications.
Then valid pointings are valid in every frame and compose, and good 2-morphisms compose vertically
and with valid pointings on either side, and are in all frames the classes of labels of `R`.

* `BraidedDualizability.RigidField.Closed`: the properties.
* `BraidedDualizability.RigidField.Closed.isValid_comp`: composite pointings.
* `BraidedDualizability.RigidField.Closed.isGood_comp`, `isGood_whiskerRight`,
  `isGood_whiskerLeft`: composites of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

variable (P C₀ R) in
/-- Points are in `R`, whiskering by them detects its 2-morphisms, valid pointings are labelled in
all frames and goodness does not depend on identifications. -/
structure Closed : Prop where
  point (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    IsOneIn P C₀ R (pointLabel P C₀ i)
  detect {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j} (hi : R.obj i.val.1)
    (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) {θ : f ⟶ g}
    (hθ : IsTwoIn P C₀ R (pointLabel P C₀ i ◁ θ)) : IsTwoIn P C₀ R θ
  labelled {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
    {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {g : x ⟶ y} {σ : r ⟶ q ≫ g}
    (hσ : IsValid P C₀ R σ) (b : PointFrame P C₀ R q) (b' : PointFrame P C₀ R r) :
    Nonempty (LabelledPointing b b' σ)
  isTwoIn {x : B} {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {π : q ⟶ t} {π' : q ⟶ t'}
    {μ : t ⟶ t'} (hμ : IsGood P C₀ R π π' μ) {b : PointFrame P C₀ R q} (a : Pointing b π)
    (a' : Pointing b π') {φ : a.one ⟶ a'.one}
    (h : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom) : IsTwoIn P C₀ R φ

variable {x y : B} {q t t' t'' : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {π : q ⟶ t} {π' : q ⟶ t'} {π'' : q ⟶ t''}
  {g g' : x ⟶ y} {σ : r ⟶ q ≫ g} {σ' : r ⟶ q ≫ g'}

/-- A 2-morphism is in every identification given by a label. -/
theorem exists_witness {b : PointFrame P C₀ R q} (a : Pointing b π) (a' : Pointing b π')
    (μ : t ⟶ t') : ∃ φ : a.one ⟶ a'.one,
      a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom := by
  let ψ : labelHom P C₀ a.one ≫ b.equiv.hom ⟶ labelHom P C₀ a'.one ≫ b.equiv.hom :=
    a.iso.hom ≫ μ ≫ a'.iso.inv
  obtain ⟨φ₀, h₀⟩ :=
    (b.equiv.postcompEquivalence (labelObj P C₀ (vectObj P C₀))).functor.map_surjective ψ
  have : (((oneLabels P).transportData C₀).map (vectObj P C₀) b.obj).Full :=
    ((oneLabels P).transportData C₀).full _ _
  obtain ⟨φ, hφ⟩ := (((oneLabels P).transportData C₀).map (vectObj P C₀) b.obj).map_surjective φ₀
  refine ⟨φ, ?_⟩
  change φ₀ ▷ b.equiv.hom = ψ at h₀
  rw [labelCell, hφ, h₀]
  simp [ψ]

namespace Closed

variable (hC : Closed P C₀ R)

include hC

/-- The identity of a point, read through the right unitor, is valid. -/
theorem isValid_rightUnitor (hq : IsPoint P C₀ R q) : IsValid P C₀ R (ρ_ q).inv := by
  have h := (hq.isValid_id hC.point).comp_iso (ρ_ q).symm
  rwa [Category.id_comp] at h

/-- A valid pointing is valid in every frame of its point. -/
theorem nonempty_pointing (hπ : IsValid P C₀ R π) (b : PointFrame P C₀ R q) :
    Nonempty (Pointing b π) := by
  obtain ⟨b₀, ⟨a⟩⟩ := hπ
  obtain ⟨c⟩ := hC.labelled (hC.isValid_rightUnitor ⟨b⟩) b₀ b
  exact ⟨a.reframe c⟩

/-- Valid pointings compose. -/
theorem isValid_comp (hσ : IsValid P C₀ R σ) (hπ : IsValid P C₀ R π) :
    IsValid P C₀ R (σ ≫ π ▷ g) := by
  obtain ⟨b, ⟨a⟩⟩ := hπ
  obtain ⟨b'⟩ := hσ.isPoint
  obtain ⟨c⟩ := hC.labelled hσ b b'
  exact ⟨b', ⟨c.compose a⟩⟩

/-- Good 2-morphisms compose. -/
theorem isGood_comp {μ : t ⟶ t'} {ν : t' ⟶ t''} (hμ : IsGood P C₀ R π π' μ)
    (hν : IsGood P C₀ R π' π'' ν) : IsGood P C₀ R π π'' (μ ≫ ν) := by
  obtain ⟨b, a, a', φ, hφ, h⟩ := hμ
  obtain ⟨a''⟩ := hC.nonempty_pointing hν.target b
  obtain ⟨ψ, h'⟩ := exists_witness a' a'' ν
  exact isGood_comp_of_witness hφ (hC.isTwoIn hν a' a'' h') h h'

/-- A good 2-morphism followed by a valid pointing is good. -/
theorem isGood_whiskerRight {μ : t ⟶ t'} (hμ : IsGood P C₀ R π π' μ)
    (hσ : IsValid P C₀ R σ) : IsGood P C₀ R (σ ≫ π ▷ g) (σ ≫ π' ▷ g) (μ ▷ g) := by
  obtain ⟨b, a, a', φ, hφ, h⟩ := hμ
  obtain ⟨b'⟩ := hσ.isPoint
  obtain ⟨c⟩ := hC.labelled hσ b b'
  exact isGood_whiskerRight_of_witness c hφ h

/-- In frames, a good 2-morphism between pointed 1-morphisms is given by a label of `R`. -/
theorem exists_isTwoIn_label {M : g ⟶ g'} (hM : IsGood P C₀ R σ σ' (q ◁ M))
    {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r} (c : LabelledPointing b b' σ)
    (c' : LabelledPointing b b' σ') : ∃ θ : c.one ⟶ c'.one, IsTwoIn P C₀ R θ ∧
      c.iso.hom ≫ b.equiv.hom ◁ M = labelCell P C₀ θ ▷ b'.equiv.hom ≫ c'.iso.hom := by
  have hb := hC.point b.obj b.mem
  obtain ⟨θ, h⟩ := exists_labelCell c c' M
  exact ⟨θ, hC.detect b.mem c.mem c'.mem
    (hC.isTwoIn hM (c.toPointing hb) (c'.toPointing hb)
      (composeIso_naturality_right b.iso c.iso c'.iso θ M h)), h⟩

/-- A valid pointing followed by a good 2-morphism is good. -/
theorem isGood_whiskerLeft (hπ : IsValid P C₀ R π) {M : g ⟶ g'}
    (hM : IsGood P C₀ R σ σ' (q ◁ M)) :
    IsGood P C₀ R (σ ≫ π ▷ g) (σ' ≫ π ▷ g') (t ◁ M) := by
  obtain ⟨b, ⟨a⟩⟩ := hπ
  obtain ⟨b'⟩ := hM.source.isPoint
  obtain ⟨c⟩ := hC.labelled hM.source b b'
  obtain ⟨c'⟩ := hC.labelled hM.target b b'
  obtain ⟨θ, hθ, h⟩ := hC.exists_isTwoIn_label hM c c'
  exact isGood_whiskerLeft_of_witness c c' a hθ h

end Closed

end BraidedDualizability.RigidField

end
