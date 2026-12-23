/-
Composite pointings moved along cells of composition.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closure

/-!
# Composite pointings

If `π` points `f` and `σ` points `g`, then their composite, moved along an identification of
`f ≫ g` with a 1-morphism, points it. A horizontal composite of good 2-morphisms is good for these
pointings, whatever the identifications.

* `BraidedDualizability.RigidField.Closed.isValid_composite`: composites of pointings.
* `BraidedDualizability.RigidField.Closed.isGood_composite`: composites of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x y z : B}
  {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {q : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ z} {f f' : x ⟶ y} {g g' : y ⟶ z} {f₁ f₂ : x ⟶ z}
  {π : q ⟶ p ≫ f} {π' : q ⟶ p ≫ f'} {σ : r ⟶ q ≫ g} {σ' : r ⟶ q ≫ g'}

/-- The composite of two valid pointings, moved along an identification of the composite, is
valid. -/
theorem Closed.isValid_composite (hC : Closed P C₀ R) (hπ : IsValid P C₀ R π)
    (hσ : IsValid P C₀ R σ) (c : f ≫ g ≅ f₁) :
    IsValid P C₀ R (σ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom) := by
  have h := (hC.isValid_comp hσ hπ).comp_iso (α_ p f g ≪≫ whiskerLeftIso p c)
  simpa using h

/-- A horizontal composite of good 2-morphisms is good for the composite pointings, moved along
identifications of the composites. -/
theorem Closed.isGood_composite (hC : Closed P C₀ R) {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (hφ : IsGood P C₀ R π π' (p ◁ φ)) (hψ : IsGood P C₀ R σ σ' (q ◁ ψ)) (c : f ≫ g ≅ f₁)
    (c' : f' ≫ g' ≅ f₂) {ν : f₁ ⟶ f₂} (h : (φ ▷ g ≫ f' ◁ ψ) ≫ c'.hom = c.hom ≫ ν) :
    IsGood P C₀ R (σ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom)
      (σ' ≫ π' ▷ g' ≫ (α_ p f' g').hom ≫ p ◁ c'.hom) (p ◁ ν) := by
  have h₁ := ((hC.isGood_comp (hC.isGood_whiskerRight (g := g) hφ hψ.source)
    (hC.isGood_whiskerLeft hφ.target hψ)).iso_comp
      (α_ p f g ≪≫ whiskerLeftIso p c).symm).comp_iso (α_ p f' g' ≪≫ whiskerLeftIso p c')
  have hν : ν = c.inv ≫ (φ ▷ g ≫ f' ◁ ψ) ≫ c'.hom := (Iso.eq_inv_comp c).2 h.symm
  have e : ((α_ p f g ≪≫ whiskerLeftIso p c).symm.hom ≫ ((p ◁ φ) ▷ g ≫ (p ≫ f') ◁ ψ)) ≫
      (α_ p f' g' ≪≫ whiskerLeftIso p c').hom = p ◁ ν := by
    simp [hν]
  rw [e] at h₁
  simpa using h₁

end BraidedDualizability.RigidField

end
