/-
Two readings of pointings which agree on the image of an equivalence.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Transport

/-!
# Readings which agree on an image

Let `G` be a pseudofunctor which reaches every object up to equivalence and every 1-morphism
between images up to isomorphism and is full on 2-morphisms. Two pseudofunctors read the same
pointings as valid, and the same 2-morphisms as good, as soon as they do so on images under `G`.

* `BraidedDualizability.RigidField.isValidFrom_iff_of_image`, `isGoodFrom_iff_of_image`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u' w₁ w₁' u₁ w₂ w₂' u₂

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne

section Iso

variable {M : Type u₂} [Bicategory.{w₂, w₂'} M] {x x' y y' : M}
  (w : Bicategory.Equivalence x x') (wy : y ⟶ y') {f g : x ⟶ y} {f' g' : x' ⟶ y'}

/-- A 1-morphism moved along an equivalence of its source. -/
def movedIso (f : x ⟶ y) (e : f' ≅ w.inv ≫ f ≫ wy) : f ≫ wy ≅ w.hom ≫ f' :=
  (λ_ _).symm ≪≫ whiskerRightIso w.unit _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso w.hom e.symm

/-- Moving 1-morphisms is natural. -/
theorem movedIso_naturality (e : f' ≅ w.inv ≫ f ≫ wy) (e' : g' ≅ w.inv ≫ g ≫ wy) (μ : f ⟶ g) :
    μ ▷ wy ≫ (movedIso w wy g e').hom =
      (movedIso w wy f e).hom ≫ w.hom ◁ (e.hom ≫ w.inv ◁ (μ ▷ wy) ≫ e'.inv) := by
  simp only [movedIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, Bicategory.whiskerLeft_comp]

end Iso

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}
  {M₀ : Type u₁} [Bicategory.{w₁, w₁'} M₀] {M : Type u₂} [Bicategory.{w₂, w₂'} M]
  (G : Pseudofunctor M₀ M) (F F' : Pseudofunctor M B) {b₀ : M₀}
  (hb : labelObj P C₀ (vectObj P C₀) = F.obj (G.obj b₀))
  (hb' : labelObj P C₀ (vectObj P C₀) = F'.obj (G.obj b₀))

variable (hobj : ∀ x : M, ∃ x₀, Nonempty (Bicategory.Equivalence x (G.obj x₀)))
  [∀ a b, (G.mapFunctor a b).EssSurj] [∀ a b, (G.mapFunctor a b).Full]

omit [∀ a b, (G.mapFunctor a b).EssSurj] in
/-- A pointing between images is the image of a pointing. -/
theorem exists_imagePointing_eq {x₀ y₀ : M₀} {p₀ : b₀ ⟶ x₀} {q₀ : b₀ ⟶ y₀} {f₀ : x₀ ⟶ y₀}
    (π : G.map q₀ ⟶ G.map p₀ ≫ G.map f₀) :
    ∃ ρ₀ : q₀ ⟶ p₀ ≫ f₀, imagePointing G ρ₀ = π := by
  obtain ⟨ρ₀, h⟩ := (G.mapFunctor b₀ y₀).map_surjective (π ≫ (G.mapComp p₀ f₀).inv)
  refine ⟨ρ₀, ?_⟩
  change G.map₂ ρ₀ ≫ _ = π
  rw [show G.map₂ ρ₀ = π ≫ (G.mapComp p₀ f₀).inv from h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

include hobj in
/-- **Two readings which find the same images valid find the same pointings valid.** -/
theorem isValidFrom_iff_of_image
    (h : ∀ {x₀ y₀ : M₀} (p₀ : b₀ ⟶ x₀) (q₀ : b₀ ⟶ y₀) (f₀ : x₀ ⟶ y₀) (π : q₀ ⟶ p₀ ≫ f₀),
      IsValidFrom P C₀ R hb (imagePointing F (imagePointing G π)) ↔
        IsValidFrom P C₀ R hb' (imagePointing F' (imagePointing G π)))
    {x y : M} {p : G.obj b₀ ⟶ x} {q : G.obj b₀ ⟶ y} {f : x ⟶ y} (π : q ⟶ p ≫ f) :
    IsValidFrom P C₀ R hb (imagePointing F π) ↔
      IsValidFrom P C₀ R hb' (imagePointing F' π) := by
  obtain ⟨x₀, ⟨wx⟩⟩ := hobj x
  obtain ⟨y₀, ⟨wy⟩⟩ := hobj y
  have hwy : IsInvertible wy.hom := ⟨wy.inv, ⟨wy.unit⟩, ⟨wy.counit⟩⟩
  let ip := ((G.mapFunctor b₀ x₀).objObjPreimageIso (p ≫ wx.hom)).symm
  let iq := ((G.mapFunctor b₀ y₀).objObjPreimageIso (q ≫ wy.hom)).symm
  let θ := movedIso wx wy.hom f
    ((G.mapFunctor x₀ y₀).objObjPreimageIso (wx.inv ≫ f ≫ wy.hom))
  obtain ⟨ρ₀, hπ⟩ := exists_imagePointing_eq G (transportPointing ip iq θ π)
  refine (isValidFrom_transport F hb hwy ip iq θ π).symm.trans
    (Iff.trans ?_ (isValidFrom_transport F' hb' hwy ip iq θ π))
  exact Eq.subst (motive := fun t => IsValidFrom P C₀ R hb (imagePointing F t) ↔
    IsValidFrom P C₀ R hb' (imagePointing F' t)) hπ (h _ _ _ ρ₀)

include hobj in
/-- **Two readings which find the same images good find the same 2-morphisms good.** -/
theorem isGoodFrom_iff_of_image
    (h : ∀ {x₀ y₀ : M₀} (p₀ : b₀ ⟶ x₀) (q₀ : b₀ ⟶ y₀) (f₀ g₀ : x₀ ⟶ y₀) (π : q₀ ⟶ p₀ ≫ f₀)
      (σ : q₀ ⟶ p₀ ≫ g₀) (μ : f₀ ⟶ g₀),
      IsGoodFrom P C₀ R hb (imagePointing F (imagePointing G π))
          (imagePointing F (imagePointing G σ)) (F.map (G.map p₀) ◁ F.map₂ (G.map₂ μ)) ↔
        IsGoodFrom P C₀ R hb' (imagePointing F' (imagePointing G π))
          (imagePointing F' (imagePointing G σ)) (F'.map (G.map p₀) ◁ F'.map₂ (G.map₂ μ)))
    {x y : M} {p : G.obj b₀ ⟶ x} {q : G.obj b₀ ⟶ y} {f g : x ⟶ y} (π : q ⟶ p ≫ f)
    (σ : q ⟶ p ≫ g) (μ : f ⟶ g) :
    IsGoodFrom P C₀ R hb (imagePointing F π) (imagePointing F σ) (F.map p ◁ F.map₂ μ) ↔
      IsGoodFrom P C₀ R hb' (imagePointing F' π) (imagePointing F' σ)
        (F'.map p ◁ F'.map₂ μ) := by
  obtain ⟨x₀, ⟨wx⟩⟩ := hobj x
  obtain ⟨y₀, ⟨wy⟩⟩ := hobj y
  have hwy : IsInvertible wy.hom := ⟨wy.inv, ⟨wy.unit⟩, ⟨wy.counit⟩⟩
  let ip := ((G.mapFunctor b₀ x₀).objObjPreimageIso (p ≫ wx.hom)).symm
  let iq := ((G.mapFunctor b₀ y₀).objObjPreimageIso (q ≫ wy.hom)).symm
  let kf := (G.mapFunctor x₀ y₀).objObjPreimageIso (wx.inv ≫ f ≫ wy.hom)
  let kg := (G.mapFunctor x₀ y₀).objObjPreimageIso (wx.inv ≫ g ≫ wy.hom)
  let θ := movedIso wx wy.hom f kf
  let θ' := movedIso wx wy.hom g kg
  obtain ⟨ρ₀, hπ⟩ := exists_imagePointing_eq G (transportPointing ip iq θ π)
  obtain ⟨σ₀, hσ⟩ := exists_imagePointing_eq G (transportPointing ip iq θ' σ)
  obtain ⟨μ₀, hμ⟩ := (G.mapFunctor x₀ y₀).map_surjective
    (kf.hom ≫ wx.inv ◁ (μ ▷ wy.hom) ≫ kg.inv)
  have hnat : μ ▷ wy.hom ≫ θ'.hom = θ.hom ≫ wx.hom ◁ G.map₂ μ₀ :=
    (movedIso_naturality wx wy.hom kf kg μ).trans (congrArg (θ.hom ≫ wx.hom ◁ ·) hμ.symm)
  refine (isGoodFrom_transport F hb hwy ip iq θ θ' π σ hnat).symm.trans
    (Iff.trans ?_ (isGoodFrom_transport F' hb' hwy ip iq θ θ' π σ hnat))
  have e₁ := h _ _ _ _ ρ₀ σ₀ μ₀
  rw [hπ, hσ] at e₁
  exact e₁

end BraidedDualizability.RigidField

end
