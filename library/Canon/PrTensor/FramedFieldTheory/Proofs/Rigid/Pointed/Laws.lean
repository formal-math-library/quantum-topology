/-
Closure of good 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# Closure of good 2-morphisms

The 2-morphisms of a sub-4-category contain the identities and are closed under composites and
whiskering by its 1-morphisms, and so are good 2-morphisms with common identifications.

* `BraidedDualizability.RigidField.IsTwoIn.comp`, `IsTwoIn.whiskerRight`, `IsTwoIn.whiskerLeft`:
  the closure of labelled 2-morphisms.
* `BraidedDualizability.RigidField.IsValid.isGood_id`, `IsGood.comp_iso`, `IsGood.iso_comp`:
  identities and invariance.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {i j l : (oneLabels P).Bicat C₀}
  {f g h : i ⟶ j}

/-- The identity of a 1-morphism of `R` is a 2-morphism of `R`. -/
theorem isTwoIn_id (hf : IsOneIn P C₀ R f) : IsTwoIn P C₀ R (𝟙 f) :=
  ⟨regularTwo P C₀ f, twoMor_regular P, R.two_regular hf⟩

/-- The 2-morphisms of `R` are closed under composition. -/
theorem IsTwoIn.comp {φ : f ⟶ g} {ψ : g ⟶ h} (hφ : IsTwoIn P C₀ R φ) (hψ : IsTwoIn P C₀ R ψ) :
    IsTwoIn P C₀ R (φ ≫ ψ) := by
  obtain ⟨M, rfl, hM⟩ := hφ
  obtain ⟨N, rfl, hN⟩ := hψ
  exact ⟨(twoComposite M N).1.2.2, (twoMor_comp P (twoComposite M N).2).symm,
    R.two_composite (twoComposite M N).2 hM hN⟩

/-- The 2-morphisms of `R` are closed under whiskering on the right by its 1-morphisms. -/
theorem IsTwoIn.whiskerRight {φ : f ⟶ g} (hφ : IsTwoIn P C₀ R φ) {d : j ⟶ l}
    (hd : IsOneIn P C₀ R d) : IsTwoIn P C₀ R (φ ▷ d) := by
  obtain ⟨M, rfl, hM⟩ := hφ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerRight P C₀ M d
  exact ⟨Q, hQ.symm, R.two_hcomposite c hM (R.two_regular hd)⟩

/-- The 2-morphisms of `R` are closed under whiskering on the left by its 1-morphisms. -/
theorem IsTwoIn.whiskerLeft {φ : f ⟶ g} (hφ : IsTwoIn P C₀ R φ) {d : l ⟶ i}
    (hd : IsOneIn P C₀ R d) : IsTwoIn P C₀ R (d ◁ φ) := by
  obtain ⟨M, rfl, hM⟩ := hφ
  obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ d M
  exact ⟨Q, hQ.symm, R.two_hcomposite c (R.two_regular hd) hM⟩

variable {x : B} {q t t' t'' : labelObj P C₀ (vectObj P C₀) ⟶ x}

/-- The identity is good at a valid pointing. -/
theorem IsValid.isGood_id {π : q ⟶ t} (hπ : IsValid P C₀ R π) : IsGood P C₀ R π π (𝟙 t) := by
  obtain ⟨b, ⟨a⟩⟩ := hπ
  exact ⟨b, a, a, 𝟙 _, isTwoIn_id a.mem, by
    rw [labelCell, CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp,
      Category.comp_id]⟩

/-- Good 2-morphisms stay good after an invertible 2-morphism carrying the second pointing. -/
theorem IsGood.comp_iso {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'} (hμ : IsGood P C₀ R π σ μ)
    (e : t' ≅ t'') : IsGood P C₀ R π (σ ≫ e.hom) (μ ≫ e.hom) := by
  obtain ⟨b, a, a', φ, hφ, h⟩ := hμ
  exact ⟨b, a, { a' with iso := a'.iso ≪≫ e, eq := by simp [← a'.eq] }, φ, hφ, by
    simp [reassoc_of% h]⟩

/-- Good 2-morphisms stay good before an invertible 2-morphism carrying the first pointing. -/
theorem IsGood.iso_comp {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'} (hμ : IsGood P C₀ R π σ μ)
    (e : t'' ≅ t) : IsGood P C₀ R (π ≫ e.inv) σ (e.hom ≫ μ) := by
  obtain ⟨b, a, a', φ, hφ, h⟩ := hμ
  exact ⟨b, { a with iso := a.iso ≪≫ e.symm, eq := by simp [← a.eq] }, a', φ, hφ, by simp [h]⟩

/-- Good 2-morphisms whose identifications agree in the middle compose. -/
theorem isGood_comp_of_witness {π : q ⟶ t} {σ : q ⟶ t'} {τ : q ⟶ t''} {b : PointFrame P C₀ R q}
    {a : Pointing b π} {a' : Pointing b σ} {a'' : Pointing b τ} {μ : t ⟶ t'} {ν : t' ⟶ t''}
    {φ : a.one ⟶ a'.one} {ψ : a'.one ⟶ a''.one} (hφ : IsTwoIn P C₀ R φ) (hψ : IsTwoIn P C₀ R ψ)
    (h₁ : a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom)
    (h₂ : a'.iso.hom ≫ ν = labelCell P C₀ ψ ▷ b.equiv.hom ≫ a''.iso.hom) :
    IsGood P C₀ R π τ (μ ≫ ν) :=
  ⟨b, a, a'', φ ≫ ψ, hφ.comp hψ, by
    simp only [reassoc_of% h₁, h₂, labelCell, CategoryTheory.Functor.map_comp, comp_whiskerRight,
      Category.assoc]⟩

end BraidedDualizability.RigidField

end
