/-
Goodness does not depend on the identifications.
-/
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closure

/-!
# Independence of identifications

Two identifications of one pointing in one frame differ by a 2-morphism with a right generator,
so by one of `RigidBrTens`, whose category is that of its target. Goodness is thus independent of
identifications as soon as valid pointings are labelled in all frames.

* `BraidedDualizability.RigidField.isTwoIn_of_hasRightGenerator`: classes with a right generator.
* `BraidedDualizability.RigidField.Pointing.exists_change`: the change of identification.
* `BraidedDualizability.RigidField.isTwoIn_of_labelled`: independence.
* `BraidedDualizability.RigidField.closed_of_labelled`: the closure hypothesis.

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

/-- A 2-morphism with a right generator between 1-morphisms of `RigidBrTens` belongs to it. -/
theorem isTwoIn_of_hasRightGenerator (hR : R.IsRigidBrTens) {i j : (oneLabels P).Bicat C₀}
    {f g : i ⟶ j} (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) {φ : f ⟶ g}
    (hφ : HasRightGenerator P φ) : IsTwoIn P C₀ R φ := by
  obtain ⟨M, hM, m, hm⟩ := hφ
  have hi : R.obj i.val.1 := R.obj_source hf
  have hj : R.obj j.val.1 := R.obj_target hf
  refine ⟨M, hM, (hR.2.2.1 (X := ⟨_, hi⟩) (Y := ⟨_, hj⟩) (C := ⟨_, hf⟩) (D := ⟨_, hg⟩) M.1).2 ?_⟩
  let F := (MonoidalCategory.MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
    M.1.carrier).flip.obj m
  have hF : IsCocontinuousLinear k F := M.1.toBimodCatB.rightAction_bilinear.2 m
  have := hF.1
  have := hF.2.1
  exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k F
    ((hR.2.1 (X := ⟨_, hi⟩) (Y := ⟨_, hj⟩) _).1 hg).hasEnoughCompactProjectives

variable {x : B} {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {π : q ⟶ t} {π' : q ⟶ t'}
  {b : PointFrame P C₀ R q}

/-- Two identifications of a pointing in one frame differ by an invertible 2-morphism with a
right generator. -/
theorem Pointing.exists_change (a a' : Pointing b π) :
    ∃ u : a.one ≅ a'.one, HasRightGenerator P u.hom ∧ HasRightGenerator P u.inv ∧
      a.iso.hom = labelCell P C₀ u.hom ▷ b.equiv.hom ≫ a'.iso.hom := by
  let T := ((oneLabels P).transportData C₀).map (vectObj P C₀) b.obj
  have : T.Full := ((oneLabels P).transportData C₀).full _ _
  have : T.Faithful := ((oneLabels P).transportData C₀).faithful _ _
  let E := (b.equiv.postcompEquivalence (labelObj P C₀ (vectObj P C₀))).functor
  let G := T ⋙ E
  have : G.Full := inferInstanceAs (T ⋙ E).Full
  have : G.Faithful := inferInstanceAs (T ⋙ E).Faithful
  let u : a.one ≅ a'.one := G.preimageIso (a.iso ≪≫ a'.iso.symm)
  have hu : labelCell P C₀ u.hom ▷ b.equiv.hom = a.iso.hom ≫ a'.iso.inv :=
    G.map_preimage _
  have h : a.gen ≫ u.hom = a'.gen := G.map_injective (by
    change labelCell P C₀ (a.gen ≫ u.hom) ▷ b.equiv.hom = labelCell P C₀ a'.gen ▷ b.equiv.hom
    rw [← cancel_epi b.iso.inv, ← cancel_mono a'.iso.hom, Category.assoc, Category.assoc, a'.eq,
      labelCell, CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc]
    change b.iso.inv ≫ _ ≫ labelCell P C₀ u.hom ▷ b.equiv.hom ≫ a'.iso.hom = π
    rw [hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact a.eq)
  have hg := a.hasRightGenerator.of_comp (ψ := u.hom) (h.symm ▸ a'.hasRightGenerator)
  refine ⟨u, hg, a'.hasRightGenerator.of_comp ?_, by rw [hu]; simp⟩
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact a.hasRightGenerator

/-- A witness of goodness in one identification gives one in any other of the same frame, when
classes with a right generator between 1-morphisms of `R` are in `R`. -/
theorem isTwoIn_change
    (hgen : ∀ {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}, IsOneIn P C₀ R f →
      IsOneIn P C₀ R g → ∀ {θ : f ⟶ g}, HasRightGenerator P θ → IsTwoIn P C₀ R θ)
    {a a₁ : Pointing b π} {a' a₁' : Pointing b π'}
    {μ : t ⟶ t'} {φ : a.one ⟶ a'.one} (hφ : IsTwoIn P C₀ R φ)
    (h : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom) {φ₁ : a₁.one ⟶ a₁'.one}
    (h₁ : a₁.iso.hom ≫ μ = labelCell P C₀ φ₁ ▷ b.equiv.hom ≫ a₁'.iso.hom) :
    IsTwoIn P C₀ R φ₁ := by
  obtain ⟨u, -, hu, eu⟩ := a.exists_change a₁
  obtain ⟨u', hu', -, eu'⟩ := a'.exists_change a₁'
  let T := ((oneLabels P).transportData C₀).map (vectObj P C₀) b.obj
  have : T.Faithful := ((oneLabels P).transportData C₀).faithful _ _
  let E := (b.equiv.postcompEquivalence (labelObj P C₀ (vectObj P C₀))).functor
  have e : u.hom ≫ φ₁ = φ ≫ u'.hom := (T ⋙ E).map_injective (by
    change labelCell P C₀ (u.hom ≫ φ₁) ▷ b.equiv.hom = labelCell P C₀ (φ ≫ u'.hom) ▷ b.equiv.hom
    rw [← cancel_mono a₁'.iso.hom, labelCell, labelCell, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      Category.assoc]
    change labelCell P C₀ u.hom ▷ b.equiv.hom ≫ labelCell P C₀ φ₁ ▷ b.equiv.hom ≫ a₁'.iso.hom =
      labelCell P C₀ φ ▷ b.equiv.hom ≫ labelCell P C₀ u'.hom ▷ b.equiv.hom ≫ a₁'.iso.hom
    rw [← h₁, ← eu', ← h, eu, Category.assoc])
  rw [show φ₁ = u.inv ≫ φ ≫ u'.hom by rw [← e, Iso.inv_hom_id_assoc]]
  exact (hgen a₁.mem a.mem hu).comp (hφ.comp (hgen a'.mem a₁'.mem hu'))

/-- Goodness does not depend on identifications, when classes with a right generator between
1-morphisms of `R` are in `R` and valid pointings are labelled in all frames. -/
theorem isTwoIn_of_labelled
    (hgen : ∀ {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}, IsOneIn P C₀ R f →
      IsOneIn P C₀ R g → ∀ {θ : f ⟶ g}, HasRightGenerator P θ → IsTwoIn P C₀ R θ)
    (hpoint : ∀ i : (oneLabels P).Bicat C₀, R.obj i.val.1 → IsOneIn P C₀ R (pointLabel P C₀ i))
    (hL : ∀ {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
      {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {g : x ⟶ y} {σ : r ⟶ q ≫ g},
      IsValid P C₀ R σ → ∀ (b : PointFrame P C₀ R q) (b' : PointFrame P C₀ R r),
        Nonempty (LabelledPointing b b' σ))
    {μ : t ⟶ t'} (hμ : IsGood P C₀ R π π' μ) (a : Pointing b π) (a' : Pointing b π')
    {φ : a.one ⟶ a'.one}
    (h : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom) : IsTwoIn P C₀ R φ := by
  obtain ⟨b₀, a₀, a₀', φ₀, hφ₀, h₀⟩ := hμ
  have hq := (IsPoint.isValid_id ⟨b⟩ hpoint).comp_iso (ρ_ q).symm
  rw [Category.id_comp] at hq
  obtain ⟨c⟩ := hL hq b₀ b
  obtain ⟨ψ, hψ, e⟩ := exists_witness_reframe c hφ₀ h₀
  exact isTwoIn_change hgen hψ e h

/-- Over `RigidBrTens` the closure hypothesis holds as soon as valid pointings are labelled in
all frames. -/
theorem closed_of_labelled (hR : R.IsRigidBrTens)
    (hL : ∀ {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
      {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {g : x ⟶ y} {σ : r ⟶ q ≫ g},
      IsValid P C₀ R σ → ∀ (b : PointFrame P C₀ R q) (b' : PointFrame P C₀ R r),
        Nonempty (LabelledPointing b b' σ)) : Closed P C₀ R where
  point := point_isOneIn hR
  detect h hf hg _ hθ := (isTwoIn_pointWhisker_iff hR h hf hg _).1 hθ
  labelled := hL
  isTwoIn {_ _ _ _ _ _ _} hμ {_} a a' {_} h :=
    isTwoIn_of_labelled (fun {_ _ _ _} hf hg {_} hθ => isTwoIn_of_hasRightGenerator hR hf hg hθ)
      (point_isOneIn hR) hL hμ a a' h

end BraidedDualizability.RigidField

end
