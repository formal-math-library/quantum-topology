/-
Adjoints of pointed 1-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsReach
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FramedAdjoint

/-!
# Adjoints of pointed 1-morphisms

Let `π : q ⟶ p ≫ f` be labelled in frames of the points `p` and `q` over a sub-4-category closed
under carriers. An adjoint `g` of `f` has a labelled pointing `σ : p ⟶ q ≫ g` between the same
frames, and the unit and counit of the adjunction are good for the composite pointings.

* `BraidedDualizability.RigidField.isGood_unit_of_label`, `isGood_counit_of_label`: goodness
  from labels.
* `BraidedDualizability.RigidField.exists_pointed_rightAdjoint`: right adjoints.
* `BraidedDualizability.RigidField.exists_pointed_leftAdjoint`: left adjoints.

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
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x y : B}
  {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {q : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {b : PointFrame P C₀ R p} {b₂ : PointFrame P C₀ R q} {f : x ⟶ y} {g : y ⟶ x}
  {π : q ⟶ p ≫ f} {π' : p ⟶ q ≫ g}

/-- A label of a unit in the frames makes the unit good for the composite pointing. -/
theorem isGood_unit_of_label (c : LabelledPointing b b₂ π) (c' : LabelledPointing b₂ b π')
    (hb : IsOneIn P C₀ R (pointLabel P C₀ b.obj)) {η : 𝟙 x ⟶ f ≫ g}
    {u : 𝟙 b.obj ⟶ c.one ≫ c'.one}
    (hu : (((((oneLabels P).transportData C₀).mapId b.obj).inv ≫ labelCell P C₀ u ≫
          (((oneLabels P).transportData C₀).mapComp c.one c'.one).hom) ▷ b.equiv.hom ⊗≫
        labelHom P C₀ c.one ◁ c'.iso.hom ⊗≫ c.iso.hom ▷ g) =
      𝟙 _ ⊗≫ b.equiv.hom ◁ η ⊗≫ 𝟙 _)
    (hφ : IsTwoIn P C₀ R ((ρ_ (pointLabel P C₀ b.obj)).inv ≫ pointLabel P C₀ b.obj ◁ u ≫
      (α_ (pointLabel P C₀ b.obj) c.one c'.one).inv)) :
    IsGood P C₀ R (ρ_ p).inv (π' ≫ π ▷ g ≫ (α_ p f g).hom) (p ◁ η) := by
  let a₀ := c'.compose (c.toPointing hb)
  refine ⟨b,
    { one := pointLabel P C₀ b.obj, mem := hb, gen := 𝟙 _,
      hasRightGenerator := hasRightGenerator_id P _, iso := b.iso ≪≫ (ρ_ p).symm, eq := by simp },
    { a₀ with
      iso := a₀.iso ≪≫ α_ p f g
      eq := by simpa only [Iso.trans_hom, Category.assoc] using
        congrArg (· ≫ (α_ p f g).hom) a₀.eq }, _, hφ, ?_⟩
  have h := FramedAdjoint.unit_whisker b.iso c.iso c'.iso hu
  refine Eq.trans h ?_
  simp [a₀, LabelledPointing.compose, LabelledPointing.toPointing, composeIso, labelCell,
    TransportData.map_rightUnitor_inv, TransportData.map_whiskerLeft,
    TransportData.map_associator_inv]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id,
    Bicategory.id_whiskerRight, Category.id_comp]
  simp

/-- A label of a counit in the frames makes the counit good for the composite pointing. -/
theorem isGood_counit_of_label (c : LabelledPointing b b₂ π) (c' : LabelledPointing b₂ b π')
    (hb₂ : IsOneIn P C₀ R (pointLabel P C₀ b₂.obj)) {ε : g ≫ f ⟶ 𝟙 y}
    {v : c'.one ≫ c.one ⟶ 𝟙 b₂.obj}
    (hv : (labelHom P C₀ c'.one ◁ c.iso.hom ⊗≫ c'.iso.hom ▷ f ⊗≫ b₂.equiv.hom ◁ ε) =
      𝟙 _ ⊗≫ ((((oneLabels P).transportData C₀).mapComp c'.one c.one).inv ≫
        labelCell P C₀ v ≫ (((oneLabels P).transportData C₀).mapId b₂.obj).hom) ▷
          b₂.equiv.hom ⊗≫ 𝟙 _)
    (hψ : IsTwoIn P C₀ R ((α_ (pointLabel P C₀ b₂.obj) c'.one c.one).hom ≫
      pointLabel P C₀ b₂.obj ◁ v ≫ (ρ_ (pointLabel P C₀ b₂.obj)).hom)) :
    IsGood P C₀ R (π ≫ π' ▷ f ≫ (α_ q g f).hom) (ρ_ q).inv (q ◁ ε) := by
  let a₀ := c.compose (c'.toPointing hb₂)
  refine ⟨b₂,
    { a₀ with
      iso := a₀.iso ≪≫ α_ q g f
      eq := by simpa only [Iso.trans_hom, Category.assoc] using
        congrArg (· ≫ (α_ q g f).hom) a₀.eq },
    { one := pointLabel P C₀ b₂.obj, mem := hb₂, gen := 𝟙 _,
      hasRightGenerator := hasRightGenerator_id P _, iso := b₂.iso ≪≫ (ρ_ q).symm,
      eq := by simp }, _, hψ, ?_⟩
  have h := FramedAdjoint.counit_whisker b₂.iso c.iso c'.iso hv
  change (a₀.iso ≪≫ α_ q g f).hom ≫ q ◁ ε = labelCell P C₀
    ((α_ (pointLabel P C₀ b₂.obj) c'.one c.one).hom ≫ pointLabel P C₀ b₂.obj ◁ v ≫
      (ρ_ (pointLabel P C₀ b₂.obj)).hom) ▷ b₂.equiv.hom ≫ (b₂.iso ≪≫ (ρ_ q).symm).hom
  have h' := congrArg
    (((((oneLabels P).transportData C₀).mapComp (pointLabel P C₀ b₂.obj ≫ c'.one) c.one).hom ≫
      (((oneLabels P).transportData C₀).mapComp (pointLabel P C₀ b₂.obj) c'.one).hom ▷
        labelHom P C₀ c.one) ▷ b₂.equiv.hom ≫ ·) h
  refine Eq.trans ?_ (h'.trans ?_) <;>
    simp [a₀, LabelledPointing.compose, LabelledPointing.toPointing, composeIso, labelCell,
      TransportData.map_rightUnitor_hom, TransportData.map_whiskerLeft,
      TransportData.map_associator_hom]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]
  simp

/-- A 1-morphism between pointed objects is in frames the image of a label. -/
theorem exists_frameLabel (hC₀ : ∀ x y, (C₀.hom x y).EssSurj) (b : PointFrame P C₀ R p)
    (b₂ : PointFrame P C₀ R q) (g : y ⟶ x) : ∃ G : b₂.obj ⟶ b.obj,
      Nonempty (labelHom P C₀ G ≫ b.equiv.hom ≅ b₂.equiv.hom ≫ g) := by
  obtain ⟨G, ⟨e⟩⟩ := (oneLabels P).exists_iso_map C₀ hC₀ (exists_iso_oneLabel P)
    (i := b₂.obj.val) (j := b.obj.val) (b₂.equiv.hom ≫ g ≫ b.equiv.inv)
  exact ⟨G, ⟨whiskerRightIso e b.equiv.hom ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso b₂.equiv.hom
    (α_ _ _ _ ≪≫ whiskerLeftIso g b.equiv.counit ≪≫ ρ_ g)⟩⟩

variable (hC₀ : ∀ x y, (C₀.hom x y).EssSurj) (hA : FreeAdjoints P C₀)
  (hR : CarrierClosed P C₀ R) (c : LabelledPointing b b₂ π)

include hC₀ hA hR c

/-- **Right adjoints of pointed 1-morphisms.** A right adjoint of a labelled pointed 1-morphism
has a labelled pointing for which the unit and the counit are good. -/
theorem exists_pointed_rightAdjoint (adj : f ⊣ g) :
    ∃ σ : p ⟶ q ≫ g, Nonempty (LabelledPointing b₂ b σ) ∧
      IsGood P C₀ R (ρ_ p).inv (σ ≫ π ▷ g ≫ (α_ p f g).hom) (p ◁ adj.unit) ∧
      IsGood P C₀ R (π ≫ σ ▷ f ≫ (α_ q g f).hom) (ρ_ q).inv (q ◁ adj.counit) := by
  let T := (oneLabels P).transportData C₀
  obtain ⟨G, ⟨ψ₀⟩⟩ := exists_frameLabel hC₀ b b₂ g
  obtain ⟨adjB, hu, hv⟩ := FramedAdjoint.exists_adjunction b.equiv b₂.equiv c.iso ψ₀ adj
  obtain ⟨G', θ, hG, ⟨s, hs⟩, hφ, hψ⟩ := exists_rightAdjointLabel hA hR b.mem c.mem
    (T.liftAdjunction (a := b.obj) (b := b₂.obj) (f := c.one) (g := G) adjB)
  let ψ : labelHom P C₀ G' ≫ b.equiv.hom ≅ b₂.equiv.hom ≫ g :=
    whiskerRightIso ((T.map _ _).mapIso θ.symm) b.equiv.hom ≪≫ ψ₀
  let c' : LabelledPointing b₂ b
      (b.iso.inv ≫ labelCell P C₀ s ▷ b.equiv.hom ≫ (composeIso b₂.iso ψ).hom) :=
    ⟨G', hG, s, hs, ψ, rfl⟩
  refine ⟨_, ⟨c'⟩, isGood_unit_of_label c c' (hR.point _ b.mem) ?_ hφ,
    isGood_counit_of_label c c' (hR.point _ b₂.mem) ?_ hψ⟩
  · refine Eq.trans ?_ hu
    simp [c', ψ, T, labelCell, bicategoricalComp, TransportData.liftAdjunction,
      TransportData.map_whiskerLeft]
  · refine Eq.trans ?_ (Eq.trans (congrArg
      (((T.map _ _).map θ.inv) ▷ (labelHom P C₀ c.one ≫ b₂.equiv.hom) ≫ ·) hv) ?_)
    · simp [c', ψ, T, labelCell, bicategoricalComp]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
    · simp [c', ψ, T, labelCell, bicategoricalComp, TransportData.liftAdjunction,
        TransportData.map_whiskerRight]

/-- **Left adjoints of pointed 1-morphisms.** A left adjoint of a labelled pointed 1-morphism has
a labelled pointing for which the unit and the counit are good. -/
theorem exists_pointed_leftAdjoint (adj : g ⊣ f) :
    ∃ σ : p ⟶ q ≫ g, Nonempty (LabelledPointing b₂ b σ) ∧
      IsGood P C₀ R (ρ_ q).inv (π ≫ σ ▷ f ≫ (α_ q g f).hom) (q ◁ adj.unit) ∧
      IsGood P C₀ R (σ ≫ π ▷ g ≫ (α_ p f g).hom) (ρ_ p).inv (p ◁ adj.counit) := by
  let T := (oneLabels P).transportData C₀
  obtain ⟨G, ⟨ψ₀⟩⟩ := exists_frameLabel hC₀ b b₂ g
  obtain ⟨adjB, hu, hv⟩ := FramedAdjoint.exists_adjunction b₂.equiv b.equiv ψ₀ c.iso adj
  obtain ⟨G', θ, hG, ⟨s, hs⟩, hφ, hψ⟩ := exists_leftAdjointLabel hA hR b.mem c.mem
    (T.liftAdjunction (a := b₂.obj) (b := b.obj) (f := G) (g := c.one) adjB)
  let ψ : labelHom P C₀ G' ≫ b.equiv.hom ≅ b₂.equiv.hom ≫ g :=
    whiskerRightIso ((T.map _ _).mapIso θ.symm) b.equiv.hom ≪≫ ψ₀
  let c' : LabelledPointing b₂ b
      (b.iso.inv ≫ labelCell P C₀ s ▷ b.equiv.hom ≫ (composeIso b₂.iso ψ).hom) :=
    ⟨G', hG, s, hs, ψ, rfl⟩
  refine ⟨_, ⟨c'⟩, isGood_unit_of_label c' c (hR.point _ b₂.mem) ?_ hφ,
    isGood_counit_of_label c' c (hR.point _ b.mem) ?_ hψ⟩
  · refine Eq.trans ?_ hu
    simp [c', ψ, T, labelCell, bicategoricalComp, TransportData.liftAdjunction,
      TransportData.map_whiskerRight]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
    simp [← comp_whiskerRight_assoc]
  · refine Eq.trans ?_ (Eq.trans (congrArg
      (labelHom P C₀ c.one ◁ (((T.map _ _).map θ.inv) ▷ b.equiv.hom) ≫ ·) hv) ?_)
    · simp [c', ψ, T, labelCell, bicategoricalComp]
    · simp [c', ψ, T, labelCell, bicategoricalComp, TransportData.liftAdjunction,
        TransportData.map_whiskerLeft]

end BraidedDualizability.RigidField

end
