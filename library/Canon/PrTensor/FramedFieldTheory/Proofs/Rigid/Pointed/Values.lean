/-
Good 2-morphisms between labelled pointed 1-morphisms.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.LabelledPointing
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.PointWhisker

/-!
# Good 2-morphisms between labelled pointed 1-morphisms

A labelled pointing is a pointing as soon as the point is a 1-morphism of `R`. Over `RigidBrTens`
a labelled 2-morphism between labelled pointed 1-morphisms is rigid when and only when it is so
after whiskering by the point, so these are the values of good 2-morphisms.

* `BraidedDualizability.RigidField.LabelledPointing.toPointing`: the pointing.
* `BraidedDualizability.RigidField.isTwoIn_pointWhisker_iff`: rigidity after whiskering.
* `BraidedDualizability.RigidField.isGood_of_isTwoIn`: labels of `R` are good.
* `BraidedDualizability.RigidField.exists_labelCell`: every 2-morphism is given by a label.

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

/-- A 1-morphism of a rigid sub-4-category between two of its objects. -/
theorem point_isOneIn (hR : R.IsRigidBrTens) (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    IsOneIn P C₀ R (pointLabel P C₀ i) :=
  (hR.2.1 (X := ⟨_, R.obj_vect⟩) (Y := ⟨_, hi⟩) _).2 ((hR.1 _).1 hi)

/-- Over `RigidBrTens` a labelled 2-morphism between 1-morphisms of it is rigid when and only
when it is so whiskered by the point of the source. -/
theorem isTwoIn_pointWhisker_iff (hR : R.IsRigidBrTens) {i j : (oneLabels P).Bicat C₀}
    {f g : i ⟶ j} (hi : R.obj i.val.1) (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g)
    (θ : f ⟶ g) :
    IsTwoIn P C₀ R (pointLabel P C₀ i ◁ θ) ↔ IsTwoIn P C₀ R θ := by
  have hp := point_isOneIn hR i hi
  refine ⟨fun ⟨Q, hQ, hQR⟩ => ?_, fun h => h.whiskerLeft hp⟩
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P θ
  have hj : R.obj j.val.1 := R.obj_target hf
  refine ⟨M, rfl, (hR.2.2.1 (X := ⟨_, hi⟩) (Y := ⟨_, hj⟩) (C := ⟨_, hf⟩) (D := ⟨_, hg⟩) M.1).2
    ((isTwo_iff_pointWhisker P M Q hQ.symm).2 ?_)⟩
  exact (hR.2.2.1 (X := ⟨_, R.obj_vect⟩) (Y := ⟨_, hj⟩) (C := ⟨_, hp.comp hf⟩)
    (D := ⟨_, hp.comp hg⟩) Q.1).1 hQR

variable {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r}
  {g g' : x ⟶ y} {σ : r ⟶ q ≫ g} {σ' : r ⟶ q ≫ g'}

/-- A labelled pointing as a pointing. -/
def LabelledPointing.toPointing (c : LabelledPointing b b' σ)
    (hb : IsOneIn P C₀ R (pointLabel P C₀ b.obj)) : Pointing b' σ where
  one := pointLabel P C₀ b.obj ≫ c.one
  mem := hb.comp c.mem
  gen := c.gen
  hasRightGenerator := c.hasRightGenerator
  iso := composeIso b.iso c.iso
  eq := c.eq

/-- A labelled pointing is valid. -/
theorem LabelledPointing.isValid (c : LabelledPointing b b' σ)
    (hb : IsOneIn P C₀ R (pointLabel P C₀ b.obj)) : IsValid P C₀ R σ :=
  ⟨b', ⟨c.toPointing hb⟩⟩

/-- A label of `R` between labelled pointed 1-morphisms is good. -/
theorem isGood_of_isTwoIn (c : LabelledPointing b b' σ) (c' : LabelledPointing b b' σ')
    (hb : IsOneIn P C₀ R (pointLabel P C₀ b.obj)) {M : g ⟶ g'} {θ : c.one ⟶ c'.one}
    (hθ : IsTwoIn P C₀ R θ)
    (h : c.iso.hom ≫ b.equiv.hom ◁ M = labelCell P C₀ θ ▷ b'.equiv.hom ≫ c'.iso.hom) :
    IsGood P C₀ R σ σ' (q ◁ M) :=
  ⟨b', c.toPointing hb, c'.toPointing hb, pointLabel P C₀ b.obj ◁ θ, hθ.whiskerLeft hb,
    composeIso_naturality_right b.iso c.iso c'.iso θ M h⟩

/-- A 2-morphism between labelled pointed 1-morphisms is in the frames given by a label. -/
theorem exists_labelCell (c : LabelledPointing b b' σ) (c' : LabelledPointing b b' σ')
    (M : g ⟶ g') : ∃ θ : c.one ⟶ c'.one,
      c.iso.hom ≫ b.equiv.hom ◁ M = labelCell P C₀ θ ▷ b'.equiv.hom ≫ c'.iso.hom := by
  let φ : labelHom P C₀ c.one ≫ b'.equiv.hom ⟶ labelHom P C₀ c'.one ≫ b'.equiv.hom :=
    c.iso.hom ≫ b.equiv.hom ◁ M ≫ c'.iso.inv
  obtain ⟨θ₀, hθ₀⟩ := (b'.equiv.postcompEquivalence (labelObj P C₀ b.obj)).functor.map_surjective φ
  obtain ⟨θ, hθ⟩ := (((oneLabels P).transportData C₀).map b.obj b'.obj).map_surjective θ₀
  refine ⟨θ, ?_⟩
  change θ₀ ▷ b'.equiv.hom = φ at hθ₀
  rw [labelCell, hθ, hθ₀]
  simp [φ]

end BraidedDualizability.RigidField

end
