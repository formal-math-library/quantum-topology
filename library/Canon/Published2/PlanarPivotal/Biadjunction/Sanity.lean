/-
Tests for the biadjunction of a 1-morphism and its chosen adjoint.
-/
import Canon.Lemmas.Bicategory.ActionDeloopAdjoint
import Canon.Published2.Biadjunction.DoubleDual
import Canon.Published2.PlanarPivotal.Biadjunction
import Canon.Published2.PlanarPivotal.LeftAdjunction.Sanity

/-!
# Tests for `Published2.PlanarPivotal.biadjunction`

* The two loops made of a unit of one adjunction and a counit of the other are the planar traces of
  the identity.
* Every 2-morphism is its own double dual for these biadjunctions.
* Values: the units of the two adjunctions in the 2-category of lines with the units `χ a`.
-/

namespace Published2.PlanarPivotal.BiadjunctionSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B) {a b : B}

/-- The loop at the source of `f` is the left planar trace of the identity. -/
theorem unit_counit_eq_leftTrace (f : a ⟶ b) :
    (biadjunction P f).rightAdj.unit ≫ (biadjunction P f).leftAdj.counit = P.leftTrace (𝟙 f) := by
  simp [biadjunction, leftAdj, PlanarPivotal.leftTrace]

/-- The loop at the target of `f` is the right planar trace of the identity. -/
theorem unit_counit_eq_rightTrace (f : a ⟶ b) :
    (biadjunction P f).leftAdj.unit ≫ (biadjunction P f).rightAdj.counit = P.rightTrace (𝟙 f) := by
  simp [biadjunction, leftAdj, PlanarPivotal.rightTrace]

/-- Every 2-morphism of a planar pivotal 2-category is cyclic: it is its own double dual. -/
theorem doubleDual_eq_self {f g : a ⟶ b} (α : f ⟶ g) :
    Biadjunction.doubleDual (biadjunction P f) (biadjunction P g) α = α :=
  LeftAdjunctionSanity.conjugateEquiv_leftAdj P α

end General

open ActionDeloop in
/-- In the 2-category of lines over a set, with the unit `χ x a` of the chosen adjunction of `a` at
`x`, the biadjunction of `a` has the units `χ x a` and `χ x (-a)`. -/
theorem unit_elt {Q A K : Type} [AddCommGroup A] [CommMonoid K] (χ : Q → A → Kˣ)
    (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b) {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (biadjunction (planar χ hχ) f).rightAdj.unit = χ x.as (Hom.elt f) ∧
      Hom₂.elt (biadjunction (planar χ hχ) f).leftAdj.unit = χ y.as (-Hom.elt f) :=
  ⟨rfl, (comp_elt _ _).trans (by rw [eqToHom_elt, mul_one]; rfl)⟩

end Published2.PlanarPivotal.BiadjunctionSanity
