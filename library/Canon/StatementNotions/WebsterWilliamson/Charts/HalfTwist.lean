import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Half Tate twists

Fix a square root `r` of the number of elements of the finite field. The half Tate sheaf is the
constant sheaf of rank one on which the geometric Frobenius automorphism acts by `r⁻¹`. The twist
`K(d/2)` of a sheaf `K` is its tensor product with the `d`-th power of the half Tate sheaf.

## Main definitions

* `WebsterWilliamson.Charts.halfTwist S F r d`: the functor `K ↦ K(d/2)` on Weil sheaves.
* `WebsterWilliamson.Charts.twistShift S F r d`: the functor `⟨d⟩ = [d](d/2)` on complexes.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

section Unit

variable (u : Rˣ) (E : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R)

/-- The presheaf with the same sections on which the geometric Frobenius automorphism acts with the
additional factor `u`. -/
def unitTwistPresheaf : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj := E.obj
  map f := u ^ f.unop.power • E.map f
  map_id p := by rw [unop_id, Chart.power_id, zpow_zero, one_smul, E.map_id]
  map_comp f g := by
    rw [E.map_comp, unop_comp, Chart.power_comp, add_comm, zpow_add, mul_smul,
      Linear.units_smul_comp, Linear.comp_units_smul]

variable {E}

theorem isSheaf_unitTwistPresheaf (hE : Presheaf.IsSheaf (etaleTopology S F) E) :
    Presheaf.IsSheaf (etaleTopology S F) (unitTwistPresheaf u E) := by
  intro M p T hT x hx
  let x' {q : Chart S F} (f : q ⟶ p) (hf : T f) : M ⟶ E.obj (.op q) := x f hf
  have hx' {q₁ q₂ s : Chart S F} (g₁ : s ⟶ q₁) (g₂ : s ⟶ q₂) {f₁ : q₁ ⟶ p} {f₂ : q₂ ⟶ p}
      (h₁ : T f₁) (h₂ : T f₂) (h : g₁ ≫ f₁ = g₂ ≫ f₂) :
      x' f₁ h₁ ≫ (u ^ g₁.power • E.map g₁.op) = x' f₂ h₂ ≫ (u ^ g₂.power • E.map g₂.op) :=
    hx g₁ g₂ h₁ h₂ h
  have key {q : Chart S F} (f : q ⟶ p) (hf : T f) (t : M ⟶ E.obj (.op p)) :
      t ≫ (u ^ f.power • E.map f.op) = x' f hf ↔ t ≫ E.map f.op = u ^ (-f.power) • x' f hf := by
    rw [Linear.comp_units_smul, zpow_neg, eq_inv_smul_iff]
  obtain ⟨t, ht, ht'⟩ := hE M T hT (fun q f hf ↦ u ^ (-f.power) • x' f hf)
    fun q₁ q₂ s g₁ g₂ f₁ f₂ h₁ h₂ h ↦ by
      change (u ^ (-f₁.power) • x' f₁ h₁) ≫ E.map g₁.op = (u ^ (-f₂.power) • x' f₂ h₂) ≫ E.map g₂.op
      have h' := congrArg (u ^ (-(g₁ ≫ f₁).power) • ·) (hx' g₁ g₂ h₁ h₂ h)
      have e₁ : -(g₁ ≫ f₁).power + g₁.power = -f₁.power := by rw [Chart.power_comp]; ring
      have e₂ : -(g₁ ≫ f₁).power + g₂.power = -f₂.power := by rw [h, Chart.power_comp]; ring
      simpa only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, ← zpow_add, e₁, e₂]
        using h'
  exact ⟨t, fun q f hf ↦ (key f hf t).2 (ht f hf), fun t' h ↦
    ht' t' fun q f hf ↦ (key f hf t').1 (h f hf)⟩

end Unit

variable (S F)

/-- The tensor product of Weil sheaves with the constant sheaf of rank one on which the geometric
Frobenius automorphism acts by the unit `u`. -/
def unitTwist (u : Rˣ) : WeilSheaf S F R ⥤ WeilSheaf S F R where
  obj E := ⟨unitTwistPresheaf u E.obj, isSheaf_unitTwistPresheaf u E.property⟩
  map φ := ObjectProperty.homMk
    { app := φ.hom.app
      naturality _ _ f := (Linear.units_smul_comp ..).trans
        ((congrArg (u ^ f.unop.power • ·) (φ.hom.naturality f)).trans
          (Linear.comp_units_smul ..).symm) }

instance (u : Rˣ) : (unitTwist S F u).Additive where

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (r : SquareRoot E k) (d : ℤ)

/-- The half Tate twist `K(d/2)` of a Weil sheaf `K`: the tensor product with the `d`-th power of
the half Tate sheaf, on which the geometric Frobenius automorphism acts by the inverse of the fixed
square root `r` of the number of elements of the finite field. -/
def halfTwist : WeilSheaf S F (IntegerRing E) ⥤ WeilSheaf S F (IntegerRing E) :=
  unitTwist S F (r.1 ^ (-d))

instance : (halfTwist S F r d).Additive :=
  inferInstanceAs (unitTwist S F _).Additive

/-- The functor `⟨d⟩ = [d](d/2)` on complexes of Weil sheaves. -/
def twistShift : DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)) ⥤
    DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)) :=
  (halfTwist S F r d).rightDerivedFunctorPlus ⋙ shiftFunctor _ d

end WebsterWilliamson.Charts
