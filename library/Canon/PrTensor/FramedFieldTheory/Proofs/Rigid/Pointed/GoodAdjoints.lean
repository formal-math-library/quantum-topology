/-
Adjoints of good 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Corrector
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Values
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.LoopDetection

/-!
# Adjoints of good 2-morphisms

In a space presented as `BrTens` the label of a good 2-morphism between labelled pointed
1-morphisms has both adjoints among labels of `RigidBrTens`, and these give good 2-morphisms in
the other direction.

* `BraidedDualizability.RigidField.exists_adjoint_label`: adjoints of labels.
* `BraidedDualizability.RigidField.exists_isGood_adjoints`: they give good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- A label of `RigidBrTens` between two of its 1-morphisms has both adjoints among such
labels. -/
theorem exists_adjoint_label (hR : R.IsRigidBrTens) {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}
    (hi : R.obj i.val.1) (hj : R.obj j.val.1)
    (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g)) (hM : R.two M.1) :
    (∃ N : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g)
        ((oneLabels P).label C₀ f),
      R.two N.1 ∧ Nonempty (Bicategory.Adjunction (twoHom M) (twoHom N))) ∧
    ∃ N : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g)
        ((oneLabels P).label C₀ f),
      R.two N.1 ∧ Nonempty (Bicategory.Adjunction (twoHom N) (twoHom M)) :=
  exists_adjunctions_two P (twoComparison P i.val j.val) (fun _ => trivial) hR
    (fun _ _ => trivial) hi hj (twoHom M) hM

variable {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r}
  {g g' : x ⟶ y} {σ : r ⟶ q ≫ g} {σ' : r ⟶ q ≫ g'}

/-- The adjoints of a label of `RigidBrTens` between labelled pointed 1-morphisms are classes of
good 2-morphisms. -/
theorem exists_isGood_adjoints (hR : R.IsRigidBrTens) (c : LabelledPointing b b' σ)
    (c' : LabelledPointing b b' σ')
    (M : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c.one) ((oneLabels P).label C₀ c'.one)) (hM : R.two M.1) :
    (∃ (N : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
        ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one)) (ν : g' ⟶ g),
        Nonempty (Bicategory.Adjunction (twoHom M) (twoHom N)) ∧
        c'.iso.hom ≫ b.equiv.hom ◁ ν =
          labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom ∧
        IsGood P C₀ R σ' σ (q ◁ ν)) ∧
      ∃ (N : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
        ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one)) (ν : g' ⟶ g),
        Nonempty (Bicategory.Adjunction (twoHom N) (twoHom M)) ∧
        c'.iso.hom ≫ b.equiv.hom ◁ ν =
          labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom ∧
        IsGood P C₀ R σ' σ (q ◁ ν) := by
  have hb := point_isOneIn hR b.obj b.mem
  have key : ∀ N : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one), R.two N.1 →
      ∃ ν : g' ⟶ g, c'.iso.hom ≫ b.equiv.hom ◁ ν =
          labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom ∧
        IsGood P C₀ R σ' σ (q ◁ ν) := fun N hN => by
    obtain ⟨ν, hν⟩ := (b.equiv.precompEquivalence y).functor.map_surjective
      (c'.iso.inv ≫ labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom)
    have h : c'.iso.hom ≫ b.equiv.hom ◁ ν =
        labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom :=
      (congrArg (c'.iso.hom ≫ ·) hν).trans (Iso.hom_inv_id_assoc _ _)
    exact ⟨ν, h, isGood_of_isTwoIn c' c hb ⟨N, rfl, hN⟩ h⟩
  obtain ⟨⟨N, hN, a⟩, N', hN', a'⟩ := exists_adjoint_label hR b.mem b'.mem M hM
  obtain ⟨ν, h⟩ := key N hN
  obtain ⟨ν', h'⟩ := key N' hN'
  exact ⟨⟨N, ν, a, h⟩, N', ν', a', h'⟩

end BraidedDualizability.RigidField

end
