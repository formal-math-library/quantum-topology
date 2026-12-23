/-
Adjoint classes of good 2-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ImagePairs
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closure
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.GoodAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PointedValues

/-!
# Adjoint classes of good 2-morphisms

A class of arrows between arrows whose image is good between valid pointings has a left and a
right adjoint class, both good in the other direction: in frames of the points its image is a
label of `RigidBrTens` whiskered by the two equivalences, and the adjoints of the label give
adjoint classes after the same whiskerings.

* `BraidedDualizability.RigidField.isAdjointPair_twoClass`: adjoint labels give adjoint classes.
* `BraidedDualizability.RigidField.Closed.exists_isGood_isAdjointPair`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- Adjoint labels of 2-morphisms have adjoint classes. -/
theorem isAdjointPair_twoClass {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}
    {M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g)}
    {N : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g)
      ((oneLabels P).label C₀ f)}
    (adj : Bicategory.Adjunction (twoHom M) (twoHom N)) :
    IsAdjointPair (isComplete_oneHom P i.val j.val) (twoClass P M) (twoClass P N) :=
  ⟨P.two M, P.two N, rfl, rfl,
    ⟨((twoLabels P i.val j.val).transportData (twoComparison P i.val j.val)).mapAdjunction adj⟩⟩

variable [∀ x y, (C₀.hom x y).EssSurj] {x y : (A.obj (1 : ℕ)).Obj}
  {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x} {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}
  {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r}
  {g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {σ : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g)} {σ' : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g')}

/-- Adjoint labels in frames give adjoint classes. -/
theorem isAdjointPair_of_frames (c : LabelledPointing b b' σ) (c' : LabelledPointing b b' σ')
    {M : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c.one) ((oneLabels P).label C₀ c'.one)}
    {N : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one)}
    (adj : Bicategory.Adjunction (twoHom M) (twoHom N)) {φ : hoCat.mk g ⟶ hoCat.mk g'}
    {ψ : hoCat.mk g' ⟶ hoCat.mk g}
    (hφ : c.iso.hom ≫ b.equiv.hom ◁ (C₀.hom x y).map φ =
      labelCell P C₀ (twoMor P C₀ M) ▷ b'.equiv.hom ≫ c'.iso.hom)
    (hψ : c'.iso.hom ≫ b.equiv.hom ◁ (C₀.hom x y).map ψ =
      labelCell P C₀ (twoMor P C₀ N) ▷ b'.equiv.hom ≫ c.iso.hom) :
    IsAdjointPair (isCompleteNFoldSegal_homSpace P.complete x y) φ ψ := by
  have h₀ : IsImagePair C₀ (x := P.obj b.obj.val) (y := P.obj b'.obj.val)
      (labelCell P C₀ (twoMor P C₀ M)) (labelCell P C₀ (twoMor P C₀ N)) :=
    isImagePair_map (C := C₀) (isAdjointPair_twoClass adj)
  have h₁ := (isImagePair_id (C := C₀) (x := x) (y := P.obj b.obj.val) b.equiv.inv).hcomp
    (h₀.hcomp (isImagePair_id (C := C₀) (x := P.obj b'.obj.val) (y := y) b'.equiv.hom))
  refine IsImagePair.isAdjointPair (C := C₀) (h₁.conj (frameIso b.equiv c.iso)
    (frameIso b.equiv c'.iso) ?_ ?_)
  · exact (frameIso_naturality b.equiv c.iso c'.iso _ _ hφ).trans
      (congrArg (fun t => _ ≫ t ≫ _) (id_hcomp_id b.equiv.inv _ b'.equiv.hom).symm)
  · exact (frameIso_naturality b.equiv c'.iso c.iso _ _ hψ).trans
      (congrArg (fun t => _ ≫ t ≫ _) (id_hcomp_id b.equiv.inv _ b'.equiv.hom).symm)

/-- **Adjoint classes of good classes.** A good class has both adjoint classes, and they are
good. -/
theorem Closed.exists_isGood_isAdjointPair (hC : Closed P C₀ R) (hR : R.IsRigidBrTens)
    (hq : IsPoint P C₀ R q) {φ : hoCat.mk g ⟶ hoCat.mk g'}
    (h : IsGood P C₀ R σ σ' (q ◁ (C₀.hom x y).map φ)) :
    (∃ ψ, IsGood P C₀ R σ' σ (q ◁ (C₀.hom x y).map ψ) ∧
      IsAdjointPair (isCompleteNFoldSegal_homSpace P.complete x y) φ ψ) ∧
    ∃ ψ, IsGood P C₀ R σ' σ (q ◁ (C₀.hom x y).map ψ) ∧
      IsAdjointPair (isCompleteNFoldSegal_homSpace P.complete x y) ψ φ := by
  obtain ⟨b⟩ := hq
  obtain ⟨b'⟩ := h.source.isPoint
  obtain ⟨c⟩ := hC.labelled h.source b b'
  obtain ⟨c'⟩ := hC.labelled h.target b b'
  obtain ⟨θ, ⟨M, hM, hMR⟩, e⟩ := hC.exists_isTwoIn_label h c c'
  subst hM
  have := C₀.full x y
  obtain ⟨⟨N, ν, ⟨a⟩, hν, hg⟩, N', ν', ⟨a'⟩, hν', hg'⟩ := exists_isGood_adjoints hR c c' M hMR
  obtain ⟨ψ, rfl⟩ := (C₀.hom x y).map_surjective ν
  obtain ⟨ψ', rfl⟩ := (C₀.hom x y).map_surjective ν'
  exact ⟨⟨ψ, hg, isAdjointPair_of_frames c c' a e hν⟩,
    ψ', hg', isAdjointPair_of_frames c' c a' hν' e⟩

end BraidedDualizability.RigidField

end
