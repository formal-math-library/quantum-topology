/-
Valid pointings and good 2-morphisms are tested at the Segal maps.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Transport
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Laws

/-!
# Pointed cells at `⟨m⟩` and the Segal maps

In a presented space strict at the unit let `π` be a 2-morphism out of a 1-morphism from the unit
of `A⟨m⟩`, whose source is a point at every image at `⟨1⟩`. A map to `⟨1⟩` is the null map, a
Segal map or the fold of two smaller ones. The images along the null map are invertible, hence
valid, and folds of valid pointings are valid. So `π` is valid at every image when it is at the
Segal images; the same holds for good 2-morphisms.

* `BraidedDualizability.RigidField.IsValidAlong`, `IsGoodAlong`: the images.
* `BraidedDualizability.RigidField.isValid_iff_isValidAlong`, `isGood_iff_isGoodAlong`: pointings
  at `⟨1⟩` with the arrows of images of pointings.
* `BraidedDualizability.RigidField.isValidAlong_of_segal`, `isGoodAlong_of_segal`: the test on
  Segal maps.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} {a b c : MarkedBicat h} {a' b' c' : MarkedBicat h'}

/-- The image of a pointing is the image of its 2-morphism moved along the comparisons of the
composites, naturally in the pointed 1-morphism. -/
theorem exists_mapPointing_iso (F : MarkMap h h') (ha : F.obj a = a') (hb : F.obj b = b')
    (hc : F.obj c = c') (p : a ⟶ b) (q : a ⟶ c) :
    ∃ N : ∀ f : b ⟶ c, (imageHom F ha hc).obj (p ≫ f) ≅
        (imageHom F ha hb).obj p ≫ (imageHom F hb hc).obj f,
      (∀ {f g : b ⟶ c} (α : f ⟶ g), (imageHom F ha hc).map (p ◁ α) ≫ (N g).hom =
        (N f).hom ≫ (imageHom F ha hb).obj p ◁ (imageHom F hb hc).map α) ∧
      ∀ {f : b ⟶ c} (π : q ⟶ p ≫ f) (π' : (imageHom F ha hc).obj q ⟶
        (imageHom F ha hb).obj p ≫ (imageHom F hb hc).obj f),
        HoPoint.arrow π' = HoPoint.arrow (FFT.mapPointing F π) →
          π' = (imageHom F ha hc).map π ≫ (N f).hom := by
  subst ha hb hc
  refine ⟨fun f => F.pseudofunctor.mapComp p f, fun {f g} α => ?_,
    fun π π' e => HoPoint.arrow_injective e⟩
  have e := F.pseudofunctor.map₂_whisker_left p α
  exact (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A}

section Congr

variable {B : Type*} [Bicategory B] {C₀ : Comparison P.complete B} {R : SubBrTens k} {x : B}
  {q q' t t' s s' : labelObj P C₀ (vectObj P C₀) ⟶ x}

/-- A valid pointing stays valid between isomorphic 1-morphisms. -/
theorem IsValid.congrIso {π : q ⟶ t} (h : IsValid P C₀ R π) (i : q ≅ q') (e : t ≅ t') :
    IsValid P C₀ R (i.inv ≫ π ≫ e.hom) := by
  obtain ⟨b, ⟨a⟩⟩ := h
  exact ⟨{ b with iso := b.iso ≪≫ i },
    ⟨{ one := a.one, mem := a.mem, gen := a.gen, hasRightGenerator := a.hasRightGenerator
       iso := a.iso ≪≫ e, eq := by simp [← a.eq] }⟩⟩

/-- A good 2-morphism stays good between isomorphic 1-morphisms. -/
theorem IsGood.congrIso {π : q ⟶ t} {σ : q ⟶ s} {μ : t ⟶ s} (h : IsGood P C₀ R π σ μ) (i : q ≅ q')
    (e : t ≅ t') (e' : s ≅ s') :
    IsGood P C₀ R (i.inv ≫ π ≫ e.hom) (i.inv ≫ σ ≫ e'.hom) (e.inv ≫ μ ≫ e'.hom) := by
  obtain ⟨b, a, a', φ, hφ, he⟩ := h
  exact ⟨{ b with iso := b.iso ≪≫ i },
    { one := a.one, mem := a.mem, gen := a.gen, hasRightGenerator := a.hasRightGenerator
      iso := a.iso ≪≫ e, eq := by simp [← a.eq] },
    { one := a'.one, mem := a'.mem, gen := a'.gen, hasRightGenerator := a'.hasRightGenerator
      iso := a'.iso ≪≫ e', eq := by simp [← a'.eq] }, φ, hφ, by simp [reassoc_of% he]⟩

/-- Good 2-morphisms stay good after invertible 2-morphisms carrying both pointings. -/
theorem isGood_of_iso {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'} {ν : s ⟶ s'}
    (h : IsGood P C₀ R π σ μ) (i : t ≅ s) (i' : t' ≅ s') (n : i.hom ≫ ν = μ ≫ i'.hom) :
    IsGood P C₀ R (π ≫ i.hom) (σ ≫ i'.hom) ν := by
  obtain rfl : ν = i.inv ≫ μ ≫ i'.hom := (Iso.eq_inv_comp i).2 n
  exact (h.comp_iso i').iso_comp i.symm

variable {D : Type*} [Category D] {G H : D ⥤ (labelObj P C₀ (vectObj P C₀) ⟶ x)}

/-- Validity of images is invariant under natural isomorphisms. -/
theorem IsValid.of_natIso (N : G ≅ H) {a b : D} {π : a ⟶ b} (h : IsValid P C₀ R (G.map π)) :
    IsValid P C₀ R (H.map π) := by
  simpa using h.congrIso (N.app a) (N.app b)

/-- Goodness of images is invariant under natural isomorphisms. -/
theorem IsGood.of_natIso (N : G ≅ H) {a b c : D} {π : a ⟶ b} {σ : a ⟶ c} {μ : b ⟶ c}
    (h : IsGood P C₀ R (G.map π) (G.map σ) (G.map μ)) :
    IsGood P C₀ R (H.map π) (H.map σ) (H.map μ) := by
  simpa using h.congrIso (N.app a) (N.app b) (N.app c)

end Congr

variable (P) {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)

variable {m : ℕ} {y : gammaBicat P.symmetricMonoidal (m : SegalGamma)}

variable (R : SubBrTens k) {q t t' : baseObj P e (m : SegalGamma) ⟶ y}

/-- The image along a map to `⟨1⟩` of a pointing is valid. -/
def IsValidAlong (π : q ⟶ t) (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : Prop :=
  ∀ {y'} (hb : (gammaMarkMap P.symmetricMonoidal φ).obj y = y'),
    IsValid P (markedComparison P.complete) R ((baseImage P hP φ hb).map π)

/-- The image along a map to `⟨1⟩` of a 2-morphism of pointed 1-morphisms is good. -/
def IsGoodAlong (π : q ⟶ t) (σ : q ⟶ t') (μ : t ⟶ t')
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : Prop :=
  ∀ {y'} (hb : (gammaMarkMap P.symmetricMonoidal φ).obj y = y'),
    IsGood P (markedComparison P.complete) R ((baseImage P hP φ hb).map π)
      ((baseImage P hP φ hb).map σ) ((baseImage P hP φ hb).map μ)

variable {P hP R}

theorem isValidAlong_iff {π : q ⟶ t} {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {y'}
    (hb : (gammaMarkMap P.symmetricMonoidal φ).obj y = y') :
    IsValidAlong P hP R π φ ↔
      IsValid P (markedComparison P.complete) R ((baseImage P hP φ hb).map π) := by
  refine ⟨fun h => h hb, fun h y'' hb' => ?_⟩
  obtain rfl := hb.symm.trans hb'
  exact h

/-- Images along a composite are the images of the images. -/
theorem nonempty_baseImage_comp_iso {j : ℕ} (ψ : @Quiver.Hom SegalGamma _ m j)
    (χ : @Quiver.Hom SegalGamma _ j (1 : ℕ)) {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (e' : ψ ≫ χ = φ) {y₁ : gammaBicat P.symmetricMonoidal (j : SegalGamma)}
    (h₁ : (gammaMarkMap P.symmetricMonoidal ψ).obj y = y₁) {y'}
    (h₂ : (gammaMarkMap P.symmetricMonoidal χ).obj y₁ = y')
    (h : (gammaMarkMap P.symmetricMonoidal φ).obj y = y') :
    Nonempty (imageHom (gammaMarkMap P.symmetricMonoidal ψ) (obj_baseObj P ψ) h₁ ⋙
      baseImage P hP χ h₂ ≅ baseImage P hP φ h) := by
  subst e'
  exact nonempty_imageHom_comp_iso (gammaMarkMap_comp P.symmetricMonoidal ψ χ) _ _ _ _ _ _

theorem obj_comp_eq {j : ℕ} (ψ : @Quiver.Hom SegalGamma _ m j)
    (χ : @Quiver.Hom SegalGamma _ j (1 : ℕ)) {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (e' : ψ ≫ χ = φ) :
    (gammaMarkMap P.symmetricMonoidal φ).obj y = (gammaMarkMap P.symmetricMonoidal χ).obj
      ((gammaMarkMap P.symmetricMonoidal ψ).obj y) := by
  subst e'
  rw [gammaMarkMap_comp]
  rfl

/-- Images along the null map are invertible. -/
theorem isIso_baseImage_zero (π : q ⟶ t) {y'}
    (hb : (gammaMarkMap P.symmetricMonoidal (gammaToZero m ≫ gammaFromZero)).obj y = y') :
    IsIso ((baseImage P hP (gammaToZero m ≫ gammaFromZero) hb).map π) := by
  obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) (gammaToZero m) gammaFromZero rfl rfl
    (((obj_comp_eq (P := P) _ _ rfl).symm).trans hb) hb
  let π' := (imageHom (gammaMarkMap P.symmetricMonoidal (gammaToZero m))
    (obj_baseObj P (e := e) (gammaToZero m))
    (rfl : (gammaMarkMap P.symmetricMonoidal (gammaToZero m)).obj y = _)).map π
  have : IsIso π' := by
    obtain ⟨⟨i⟩, hu⟩ := exists_unique_cell_zero P.symmetricMonoidal
      ((imageHom (gammaMarkMap P.symmetricMonoidal (gammaToZero m))
        (obj_baseObj P (e := e) (gammaToZero m)) rfl).obj q)
      ((imageHom (gammaMarkMap P.symmetricMonoidal (gammaToZero m))
        (obj_baseObj P (e := e) (gammaToZero m)) rfl).obj t)
    rw [hu π' i.hom]
    infer_instance
  refine (NatIso.isIso_map_iff N π).1 ?_
  rw [Functor.comp_map]
  exact Functor.map_isIso _ π'

variable (hC : Closed P (markedComparison P.complete) R)
  (hq : ∀ (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) {y'}
    (hb : (gammaMarkMap P.symmetricMonoidal φ).obj y = y'),
    IsPoint P (markedComparison P.complete) R ((baseImage P hP φ hb).obj q))
include hC hq

/-- **Valid pointings are tested at the Segal maps.** -/
theorem isValidAlong_of_segal {π : q ⟶ t}
    (h : ∀ β, IsValidAlong P hP R π (SegalGamma.segalMorphism m β))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : IsValidAlong P hP R π φ := by
  refine TensBridge.LabelData.forall_of_projections (Φ := IsValidAlong P hP R π)
    (fun hb => ?_) h (fun {a b c} s ha hb' y' hc => ?_) φ
  · have := isIso_baseImage_zero (hP := hP) π hb
    simpa using ((hq _ hb).isValid_id fun i hi => hC.point i hi).comp_iso
      (asIso ((baseImage P hP _ hb).map π))
  · have ho := obj_insertion P hP
    have hf : s.map ≫ TensorCat.foldMorphism = c := by
      rw [← gammaFold_eq_foldMorphism]
      exact s.fold_eq
    let y₂ := (gammaMarkMap P.symmetricMonoidal s.map).obj y
    let π₂ := (imageHom (gammaMarkMap P.symmetricMonoidal s.map) (obj_baseObj P (e := e) s.map)
      (rfl : _ = y₂)).map π
    have key : ∀ {φ'} (χ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (e' : s.map ≫ χ = φ'),
        IsValidAlong P hP R π φ' →
          IsValid P (markedComparison P.complete) R ((baseImage P hP χ (a := y₂) rfl).map π₂) := by
      intro φ' χ e' hv
      obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) s.map χ e' rfl rfl
        (obj_comp_eq (P := P) _ _ e')
      exact IsValid.of_natIso N.symm (hv (obj_comp_eq (P := P) _ _ e'))
    have hv : IsValid P (markedComparison P.complete) R ((foldHom P ho y₂).map π₂) :=
      isValid_fold hC (key _ s.fst_eq ha) (key _ s.snd_eq hb')
    obtain rfl := (obj_comp_eq (P := P) (y := y) s.map _ hf).symm.trans hc
    obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) s.map TensorCat.foldMorphism hf rfl rfl
      (obj_comp_eq (P := P) _ _ hf)
    exact IsValid.of_natIso N hv

/-- **Good 2-morphisms are tested at the Segal maps.** -/
theorem isGoodAlong_of_segal {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'}
    (h : ∀ β, IsGoodAlong P hP R π σ μ (SegalGamma.segalMorphism m β))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : IsGoodAlong P hP R π σ μ φ := by
  refine TensBridge.LabelData.forall_of_projections (Φ := IsGoodAlong P hP R π σ μ)
    (fun hb => ?_) h (fun {a b c} s ha hb' y' hc => ?_) φ
  · have := isIso_baseImage_zero (hP := hP) π hb
    have := isIso_baseImage_zero (hP := hP) σ hb
    have := isIso_baseImage_zero (hP := hP) μ hb
    obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) (gammaToZero m) gammaFromZero rfl rfl
      (((obj_comp_eq (P := P) _ _ rfl).symm).trans hb) hb
    have e₀ : (baseImage P hP _ hb).map π ≫ (baseImage P hP _ hb).map μ =
        (baseImage P hP _ hb).map σ := by
      rw [← Functor.map_comp]
      refine (cancel_epi (N.hom.app q)).1 ?_
      rw [← N.hom.naturality, ← N.hom.naturality]
      refine congrArg (· ≫ N.hom.app t') ?_
      simp only [Functor.comp_map]
      exact congrArg (baseImage P hP gammaFromZero _).map
        ((exists_unique_cell_zero P.symmetricMonoidal _ _).2 _ _)
    have hid := ((hq _ hb).isValid_id fun i hi => hC.point i hi).isGood_id
    have := hid.congrIso (Iso.refl _) (asIso ((baseImage P hP _ hb).map π))
      (asIso ((baseImage P hP _ hb).map σ))
    simpa [← e₀] using this
  · have ho := obj_insertion P hP
    have hf : s.map ≫ TensorCat.foldMorphism = c := by
      rw [← gammaFold_eq_foldMorphism]
      exact s.fold_eq
    let y₂ := (gammaMarkMap P.symmetricMonoidal s.map).obj y
    let F₂ := imageHom (gammaMarkMap P.symmetricMonoidal s.map) (obj_baseObj P (e := e) s.map)
      (rfl : _ = y₂)
    have key : ∀ {φ'} (χ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (e' : s.map ≫ χ = φ'),
        IsGoodAlong P hP R π σ μ φ' →
          IsGood P (markedComparison P.complete) R ((baseImage P hP χ (a := y₂) rfl).map (F₂.map π))
            ((baseImage P hP χ (a := y₂) rfl).map (F₂.map σ))
            ((baseImage P hP χ (a := y₂) rfl).map (F₂.map μ)) := by
      intro φ' χ e' hv
      obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) s.map χ e' rfl rfl
        (obj_comp_eq (P := P) _ _ e')
      exact IsGood.of_natIso N.symm (hv (obj_comp_eq (P := P) _ _ e'))
    have hv : IsGood P (markedComparison P.complete) R ((foldHom P ho y₂).map (F₂.map π))
        ((foldHom P ho y₂).map (F₂.map σ)) ((foldHom P ho y₂).map (F₂.map μ)) :=
      isGood_fold hC (key _ s.fst_eq ha) (key _ s.snd_eq hb')
    obtain rfl := (obj_comp_eq (P := P) (y := y) s.map _ hf).symm.trans hc
    obtain ⟨N⟩ := nonempty_baseImage_comp_iso (hP := hP) s.map TensorCat.foldMorphism hf rfl rfl
      (obj_comp_eq (P := P) _ _ hf)
    exact IsGood.of_natIso N hv

omit hC hq

/-- A pointing at `⟨1⟩` with the arrow of the image of a pointing is valid exactly when that
image is. -/
theorem isValid_iff_isValidAlong {x : gammaBicat P.symmetricMonoidal (m : SegalGamma)}
    {p : baseObj P e (m : SegalGamma) ⟶ x} {f : x ⟶ y}
    {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {x' y'}
    (hx : (gammaMarkMap P.symmetricMonoidal φ).obj x = x')
    (hy : (gammaMarkMap P.symmetricMonoidal φ).obj y = y') (π : q ⟶ p ≫ f)
    {p' : unitObject P ⟶ x'} {q' : unitObject P ⟶ y'} {f' : x' ⟶ y'} (π' : q' ⟶ p' ≫ f')
    (hp : (baseImage P hP φ hx).obj p = p') (hq' : (baseImage P hP φ hy).obj q = q')
    (hf : (imageHom (gammaMarkMap P.symmetricMonoidal φ) hx hy).obj f = f')
    (hπ : HoPoint.arrow π' =
      HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π)) :
    IsValid P (markedComparison P.complete) R π' ↔ IsValidAlong P hP R π φ := by
  subst hp hq' hf
  obtain ⟨N, -, hN⟩ := exists_mapPointing_iso (gammaMarkMap P.symmetricMonoidal φ)
    (obj_baseObj_one P hP φ) hx hy p q
  rw [isValidAlong_iff hy, hN π π' hπ]
  exact ⟨fun h => by simpa using h.comp_iso (N f).symm, fun h => h.comp_iso (N f)⟩

/-- A 2-morphism at `⟨1⟩` with the arrows of the images of one between pointed 1-morphisms is
good exactly when that image is. -/
theorem isGood_iff_isGoodAlong {x : gammaBicat P.symmetricMonoidal (m : SegalGamma)}
    {p : baseObj P e (m : SegalGamma) ⟶ x} {f g : x ⟶ y}
    {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {x' y'}
    (hx : (gammaMarkMap P.symmetricMonoidal φ).obj x = x')
    (hy : (gammaMarkMap P.symmetricMonoidal φ).obj y = y') (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g)
    (μ : f ⟶ g) {p' : unitObject P ⟶ x'} {q' : unitObject P ⟶ y'} {f' g' : x' ⟶ y'}
    (π' : q' ⟶ p' ≫ f') (σ' : q' ⟶ p' ≫ g') (μ' : f' ⟶ g')
    (hp : (baseImage P hP φ hx).obj p = p') (hq' : (baseImage P hP φ hy).obj q = q')
    (hf : (imageHom (gammaMarkMap P.symmetricMonoidal φ) hx hy).obj f = f')
    (hg : (imageHom (gammaMarkMap P.symmetricMonoidal φ) hx hy).obj g = g')
    (hπ : HoPoint.arrow π' =
      HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π))
    (hσ : HoPoint.arrow σ' =
      HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) σ))
    (hμ : HoPoint.arrow μ' =
      HoPoint.arrow ((gammaMarkMap P.symmetricMonoidal φ).cell μ)) :
    IsGood P (markedComparison P.complete) R π' σ' (p' ◁ μ') ↔
      IsGoodAlong P hP R π σ (p ◁ μ) φ := by
  subst hp hq' hf hg
  obtain ⟨N, n, hN⟩ := exists_mapPointing_iso (gammaMarkMap P.symmetricMonoidal φ)
    (obj_baseObj_one P hP φ) hx hy p q
  obtain rfl : μ' = (imageHom (gammaMarkMap P.symmetricMonoidal φ) hx hy).map μ :=
    HoPoint.arrow_injective hμ
  rw [hN π π' hπ, hN σ σ' hσ]
  refine ⟨fun h y'' hy'' => ?_, fun h => isGood_of_iso (h hy) (N f) (N g) (n μ).symm⟩
  obtain rfl := hy.symm.trans hy''
  have w : (N f).inv ≫ (baseImage P hP φ hy).map (p ◁ μ) = _ ≫ (N g).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 (n μ) |>.trans (Category.assoc _ _ _))
  simpa using isGood_of_iso h (N f).symm (N g).symm w

/-- An edge out of the unit with the edge of a point is a point at every image. -/
theorem isPoint_baseImage_of_edge {z : ((pointFibre A e).obj (m : SegalGamma)) _⦋0⦌}
    (hz : IsPointAt P hP R z) (hqz : q.edge = pointEdge z)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) {y'}
    (hb : (gammaMarkMap P.symmetricMonoidal φ).obj y = y') :
    IsPoint P (markedComparison P.complete) R ((baseImage P hP φ hb).obj q) := by
  obtain rfl : y = ⟨pointEnd z⟩ := congrArg MarkedBicat.mk (q.end_eq.symm.trans
    ((congrArg (fun t => markOf (pinnedMark _) (endOf t)) hqz).trans (markOf_endOf_pointEdge z)))
  obtain rfl : q = pointArr (P.symmetricMonoidal.1 (m : SegalGamma)).1 z :=
    FFT.markedArr_ext hqz
  refine (isPoint_baseImage_iff φ (obj_pointEnd (P := P) φ z) hb _).1 ?_
  rw [baseImage_pointArr]
  exact hz φ

end BraidedDualizability.RigidField

end
