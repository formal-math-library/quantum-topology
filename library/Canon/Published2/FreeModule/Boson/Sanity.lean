import Canon.Lemmas.Links2.FreeModule.ToricBoson
import Canon.Published2.FreeModule.Boson
import Canon.TensorCat.RightModule.Local
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for the free module on a boson

* The isomorphism sends the generator `X` into `A` by the inclusion, and `X ⊗ X` onto the unit.
* It applies to every algebra on a direct sum `𝟙 ⊕ X`.
* In the toric code, over the algebra `𝟙 ⊕ e`, the free modules on `e` and on `𝟙` are isomorphic,
  though `e` and `𝟙` are not; the free module on the magnetic line `m` is another one.
-/

namespace Published2.FreeModule.BosonTests

universe v u

open CategoryTheory MonoidalCategory MonObj TensorCat Limits

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X : C} [MonObj A]

/-- The isomorphism is the inclusion of `X` in `A` on the generators of the free module. -/
theorem generator (r : X ⟶ A) [Mono r] (ε : X ⊗ X ≅ 𝟙_ C)
    (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    (ρ_ X).inv ≫ X ◁ η[A] ≫ (bosonIso r ε h).hom.1 ≫ (λ_ A).hom = r := by
  change (ρ_ X).inv ≫ X ◁ η[A] ≫ (r ▷ A ≫ μ[A] ≫ (λ_ A).inv) ≫ (λ_ A).hom = r
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, whisker_exchange_assoc,
    MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- On the copy of `X ⊗ X` in the free module on `X` the isomorphism is `ε`. -/
theorem square (r : X ⟶ A) [Mono r] (ε : X ⊗ X ≅ 𝟙_ C)
    (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    X ◁ r ≫ (bosonIso r ε h).hom.1 ≫ (λ_ A).hom = ε.hom ≫ η[A] := by
  change X ◁ r ≫ (r ▷ A ≫ μ[A] ≫ (λ_ A).inv) ≫ (λ_ A).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h, tensorHom_def',
    Category.assoc]

/-- For an algebra on a direct sum `𝟙 ⊕ X` in which the first summand is the unit and the second
multiplies to the unit by an isomorphism `X ⊗ X ≅ 𝟙`, the free module on `X` is isomorphic to the
free module on `𝟙`. -/
theorem nonempty_iso_of_directSum [Preadditive C] (b : BinaryBicone (𝟙_ C) X) [MonObj b.pt]
    (hη : η[b.pt] = b.inl) (ε : X ⊗ X ≅ 𝟙_ C)
    (h : (b.inr ⊗ₘ b.inr) ≫ μ[b.pt] = ε.hom ≫ b.inl) :
    Nonempty ((free b.pt).obj X ≅ (free b.pt).obj (𝟙_ C)) :=
  ⟨bosonIso b.inr ε (h.trans (congrArg (ε.hom ≫ ·) hη.symm))⟩

end General

section Toric

open ToricRep Toric

/-- In the toric code the isomorphism from the free module on the electric line `e` over the algebra
`𝟙 ⊕ e` is the inclusion of the odd functions on the generator. -/
theorem toric_generator :
    (ρ_ e).inv ≫ e ◁ η[chargeAlg] ≫ (bosonIso odd Toric.square odd_comp_mul).hom.1 ≫
      (λ_ chargeAlg).hom = odd :=
  generator odd Toric.square odd_comp_mul

/-- In the toric code the free modules on the electric line and on the unit object over the algebra
`𝟙 ⊕ e` are isomorphic, while the two objects are not. -/
theorem toric_electric : Nonempty ((free chargeAlg).obj e ≅ (free chargeAlg).obj (𝟙_ ToricRep)) ∧
    IsEmpty (𝟙_ ToricRep ≅ e) :=
  ⟨⟨bosonIso odd Toric.square odd_comp_mul⟩, isEmpty_iso_unit_e⟩

/-- In the toric code the free module on the magnetic line is not isomorphic to that on the unit
object. -/
theorem toric_magnetic : IsEmpty ((free chargeAlg).obj m ≅ (free chargeAlg).obj (𝟙_ ToricRep)) :=
  ⟨fun i => isEmpty_iso_m_tensor.false ((RightMod.forget chargeAlg).mapIso i)⟩

end Toric

end Published2.FreeModule.BosonTests
