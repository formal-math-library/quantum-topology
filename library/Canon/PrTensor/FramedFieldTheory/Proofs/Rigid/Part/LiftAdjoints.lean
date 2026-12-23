/-
Adjoints of marked 1-morphisms lifted along a map of bicategories.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointOne
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Products
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FreeAdjoints

/-!
# Adjoints of marked 1-morphisms

A bicategory over the one read by a comparison has markings when its objects have points, its
1-morphisms have pointings of their images as markings, those of identities and composites are
the identity and composite pointings, every valid pointing is a marking after an isomorphism, and
every good 2-morphism for markings is an image. A marked 1-morphism whose image has adjoints then
has adjunctions of images with units and counits that are images.

* `BraidedDualizability.RigidField.MarkingLaws`: the laws.
* `BraidedDualizability.RigidField.MarkingLaws.exists_liftsAdjunction_right`,
  `exists_liftsAdjunction_left`: the lifted adjunctions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u w w' u' w₂ w₂' u₂

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {M : Type u₂} [Bicategory.{w₂, w₂'} M]

variable (P C₀ R) in
/-- Points of the images of objects and markings of 1-morphisms by pointings of their images:
points are points, markings are valid, identities and composites have the identity and composite
pointings, valid pointings are markings after isomorphisms and good 2-morphisms between markings
are images. -/
structure MarkingLaws (G : Pseudofunctor M B)
    (pt : ∀ a : M, labelObj P C₀ (vectObj P C₀) ⟶ G.obj a)
    (Marked : ∀ {a b : M} (f : a ⟶ b), (pt b ⟶ pt a ≫ G.map f) → Prop) : Prop where
  isPoint (a : M) : IsPoint P C₀ R (pt a)
  valid {a b : M} {f : a ⟶ b} {π : pt b ⟶ pt a ≫ G.map f} (h : Marked f π) : IsValid P C₀ R π
  marked_id (a : M) : Marked (𝟙 a) ((ρ_ (pt a)).inv ≫ pt a ◁ (G.mapId a).inv)
  marked_comp {a b c : M} {f : a ⟶ b} {g : b ⟶ c} {π : pt b ⟶ pt a ≫ G.map f}
    {σ : pt c ⟶ pt b ≫ G.map g} (hπ : Marked f π) (hσ : Marked g σ) :
    Marked (f ≫ g)
      (σ ≫ π ▷ G.map g ≫ (α_ (pt a) (G.map f) (G.map g)).hom ≫ pt a ◁ (G.mapComp f g).inv)
  lift {a b : M} (g : G.obj a ⟶ G.obj b) {σ : pt b ⟶ pt a ≫ g} (h : IsValid P C₀ R σ) :
    ∃ (g' : a ⟶ b) (i : G.map g' ≅ g), Marked g' (σ ≫ pt a ◁ i.inv)
  full {a b : M} {f g : a ⟶ b} {π : pt b ⟶ pt a ≫ G.map f} {σ : pt b ⟶ pt a ≫ G.map g}
    {θ : G.map f ⟶ G.map g} (hπ : Marked f π) (hσ : Marked g σ)
    (hθ : IsGood P C₀ R π σ (pt a ◁ θ)) : ∃ η : f ⟶ g, G.map₂ η = θ

namespace MarkingLaws

variable {G : Pseudofunctor M B} {pt : ∀ a : M, labelObj P C₀ (vectObj P C₀) ⟶ G.obj a}
  {Marked : ∀ {a b : M} (f : a ⟶ b), (pt b ⟶ pt a ≫ G.map f) → Prop}
  (L : MarkingLaws P C₀ R G pt Marked) {a b : M}

include L

/-- A good unit of marked 1-morphisms, up to isomorphisms, is an image. -/
theorem exists_map₂_eq_unit {f : a ⟶ b} {g : b ⟶ a} {f₀ : G.obj a ⟶ G.obj b}
    {g₀ : G.obj b ⟶ G.obj a} {π : pt b ⟶ pt a ≫ f₀} {σ : pt a ⟶ pt b ≫ g₀}
    (i : G.map f ≅ f₀) (j : G.map g ≅ g₀) (hπ : Marked f (π ≫ pt a ◁ i.inv))
    (hσ : Marked g (σ ≫ pt b ◁ j.inv)) {η₀ : 𝟙 (G.obj a) ⟶ f₀ ≫ g₀}
    (h : IsGood P C₀ R (ρ_ (pt a)).inv (σ ≫ π ▷ g₀ ≫ (α_ (pt a) f₀ g₀).hom) (pt a ◁ η₀)) :
    ∃ η : 𝟙 a ⟶ f ≫ g,
      (G.mapId a).inv ≫ G.map₂ η ≫ (G.mapComp f g).hom = η₀ ≫ f₀ ◁ j.inv ≫ i.inv ▷ G.map g := by
  let θ : G.map (𝟙 a) ⟶ G.map (f ≫ g) :=
    (G.mapId a).hom ≫ η₀ ≫ f₀ ◁ j.inv ≫ i.inv ▷ G.map g ≫ (G.mapComp f g).inv
  obtain ⟨η, hη⟩ := L.full (θ := θ) (L.marked_id a) (L.marked_comp hπ hσ) (by
    have h' := h.congrIso (Iso.refl (pt a)) (whiskerLeftIso (pt a) (G.mapId a).symm)
      (whiskerLeftIso (pt a) (whiskerLeftIso f₀ j.symm ≪≫ whiskerRightIso i.symm (G.map g) ≪≫
        (G.mapComp f g).symm))
    have e : pt a ◁ f₀ ◁ j.inv ≫ pt a ◁ i.inv ▷ G.map g =
        pt a ◁ i.inv ▷ g₀ ≫ pt a ◁ G.map f ◁ j.inv := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
    simpa [θ, whisker_exchange_assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, reassoc_of% e] using h')
  exact ⟨η, by simp [hη, θ]⟩

/-- A good counit of marked 1-morphisms, up to isomorphisms, is an image. -/
theorem exists_map₂_eq_counit {f : a ⟶ b} {g : b ⟶ a} {f₀ : G.obj a ⟶ G.obj b}
    {g₀ : G.obj b ⟶ G.obj a} {π : pt b ⟶ pt a ≫ f₀} {σ : pt a ⟶ pt b ≫ g₀}
    (i : G.map f ≅ f₀) (j : G.map g ≅ g₀) (hπ : Marked f (π ≫ pt a ◁ i.inv))
    (hσ : Marked g (σ ≫ pt b ◁ j.inv)) {ε₀ : g₀ ≫ f₀ ⟶ 𝟙 (G.obj b)}
    (h : IsGood P C₀ R (π ≫ σ ▷ f₀ ≫ (α_ (pt b) g₀ f₀).hom) (ρ_ (pt b)).inv (pt b ◁ ε₀)) :
    ∃ ε : g ≫ f ⟶ 𝟙 b,
      (G.mapComp g f).inv ≫ G.map₂ ε ≫ (G.mapId b).hom = j.hom ▷ G.map f ≫ g₀ ◁ i.hom ≫ ε₀ := by
  let θ : G.map (g ≫ f) ⟶ G.map (𝟙 b) :=
    (G.mapComp g f).hom ≫ j.hom ▷ G.map f ≫ g₀ ◁ i.hom ≫ ε₀ ≫ (G.mapId b).inv
  obtain ⟨ε, hε⟩ := L.full (θ := θ) (L.marked_comp hσ hπ) (L.marked_id b) (by
    have h' := h.congrIso (Iso.refl (pt b))
      (whiskerLeftIso (pt b) (whiskerLeftIso g₀ i.symm ≪≫ whiskerRightIso j.symm (G.map f) ≪≫
        (G.mapComp g f).symm))
      (whiskerLeftIso (pt b) (G.mapId b).symm)
    have e : pt b ◁ g₀ ◁ i.inv ≫ pt b ◁ j.inv ▷ G.map f =
        pt b ◁ j.inv ▷ f₀ ≫ pt b ◁ G.map g ◁ i.inv := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
    simpa [θ, whisker_exchange_assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, reassoc_of% e] using h')
  exact ⟨ε, by simp [hε, θ]⟩

variable (hC₀ : ∀ x y, (C₀.hom x y).EssSurj) (hR : CarrierClosed P C₀ R)
  (hC : RigidField.Closed P C₀ R)

include hC₀ hR hC

/-- **Right adjoints of marked 1-morphisms lift.** -/
theorem exists_liftsAdjunction_right {f : a ⟶ b} {π : pt b ⟶ pt a ≫ G.map f} (hπ : Marked f π)
    (hadj : ∃ g₀, Nonempty (G.map f ⊣ g₀)) : ∃ g, LiftsAdjunction G f g := by
  obtain ⟨g₀, ⟨adj⟩⟩ := hadj
  obtain ⟨c⟩ := hC.labelled (L.valid hπ) (L.isPoint a).some (L.isPoint b).some
  obtain ⟨σ, ⟨c'⟩, hu, hv⟩ := exists_pointed_rightAdjoint hC₀ (freeAdjoints P C₀) hR c adj
  obtain ⟨g, i, hσ⟩ := L.lift g₀ (σ := σ)
    ⟨_, ⟨c'.toPointing (hR.point _ (L.isPoint b).some.mem)⟩⟩
  obtain ⟨η, hη⟩ := L.exists_map₂_eq_unit (Iso.refl _) i (by simpa using hπ) hσ hu
  obtain ⟨ε, hε⟩ := L.exists_map₂_eq_counit (Iso.refl _) i (by simpa using hπ) hσ hv
  exact ⟨g, Bicategory.Adjunction.ofIsoRight adj i.symm, η, ε,
    hη.trans (by simp [Bicategory.Adjunction.ofIsoRight]),
    hε.trans (by simp [Bicategory.Adjunction.ofIsoRight])⟩

/-- **Left adjoints of marked 1-morphisms lift.** -/
theorem exists_liftsAdjunction_left {f : a ⟶ b} {π : pt b ⟶ pt a ≫ G.map f} (hπ : Marked f π)
    (hadj : ∃ g₀, Nonempty (g₀ ⊣ G.map f)) : ∃ g, LiftsAdjunction G g f := by
  obtain ⟨g₀, ⟨adj⟩⟩ := hadj
  obtain ⟨c⟩ := hC.labelled (L.valid hπ) (L.isPoint a).some (L.isPoint b).some
  obtain ⟨σ, ⟨c'⟩, hu, hv⟩ := exists_pointed_leftAdjoint hC₀ (freeAdjoints P C₀) hR c adj
  obtain ⟨g, i, hσ⟩ := L.lift g₀ (σ := σ)
    ⟨_, ⟨c'.toPointing (hR.point _ (L.isPoint b).some.mem)⟩⟩
  obtain ⟨η, hη⟩ := L.exists_map₂_eq_unit i (Iso.refl _) hσ (by simpa using hπ) hu
  obtain ⟨ε, hε⟩ := L.exists_map₂_eq_counit i (Iso.refl _) hσ (by simpa using hπ) hv
  exact ⟨g, Bicategory.Adjunction.ofIsoLeft adj i.symm, η, ε,
    hη.trans (by simp [Bicategory.Adjunction.ofIsoLeft]),
    hε.trans (by simp [Bicategory.Adjunction.ofIsoLeft])⟩

end MarkingLaws

end BraidedDualizability.RigidField

end
