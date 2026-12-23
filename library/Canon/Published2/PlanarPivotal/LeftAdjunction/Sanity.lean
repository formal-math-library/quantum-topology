/-
Tests for the left adjunction in a planar pivotal 2-category.
-/
import Canon.Lemmas.Bicategory.ActionDeloopAdjoint
import Canon.Published2.PlanarPivotal.LeftAdjunction

/-!
# Tests for the left adjunction in a planar pivotal 2-category

* The two planar traces are formed with the chosen right and left adjunctions, and forming the mate
  of a 2-morphism for the right and then for the left adjunctions gives the 2-morphism back.
* For the planar pivotal structure with the units `χ a` on the 2-category of a commutative group
  acting on a set of objects, the unit of the left adjunction of `a` is `χ (-a)`.
-/

namespace Published2.PlanarPivotal.LeftAdjunctionSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B) {a b : B}

/-- Link. The left planar trace of a 2-endomorphism `α` of `f` is formed with the unit of `f ⊣ f*`
and the counit of the left adjunction. -/
theorem leftTrace_eq {f : a ⟶ b} (α : f ⟶ f) :
    P.leftTrace α = (P.adj f).unit ≫ α ▷ P.dual f ≫ (leftAdj P f).counit :=
  rfl

/-- Link. The right planar trace of a 2-endomorphism `α` of `f` is formed with the unit of the left
adjunction and the counit of `f ⊣ f*`. -/
theorem rightTrace_eq {f : a ⟶ b} (α : f ⟶ f) :
    P.rightTrace α = (leftAdj P f).unit ≫ P.dual f ◁ α ≫ (P.adj f).counit :=
  (Category.assoc _ _ _).symm

private theorem conjugateEquiv_congr {f f' : b ⟶ a} {g g' h h' : a ⟶ b} (e : g = h) (e' : g' = h')
    {A : f ⊣ g} {A' : f' ⊣ g'} {D : f ⊣ h} {D' : f' ⊣ h'}
    (hD : D.counit = eqToHom (congrArg (· ≫ f) e.symm) ≫ A.counit)
    (hD' : D'.unit = A'.unit ≫ eqToHom (congrArg (f' ≫ ·) e')) (β : f' ⟶ f) :
    conjugateEquiv D D' β = eqToHom e.symm ≫ conjugateEquiv A A' β ≫ eqToHom e' := by
  subst e e'
  simp_all [conjugateEquiv_apply']

/-- Property. The mate of a 2-morphism for the chosen right adjoints has for its mate under the left
adjunctions the given 2-morphism. -/
theorem conjugateEquiv_leftAdj {f g : a ⟶ b} (α : f ⟶ g) :
    conjugateEquiv (leftAdj P f) (leftAdj P g) (conjugateEquiv (P.adj g) (P.adj f) α) = α := by
  rw [conjugateEquiv_congr (P.dual_dual f) (P.dual_dual g) (A := P.adj (P.dual f))
    (A' := P.adj (P.dual g)) rfl rfl, P.mate_eq α, Equiv.apply_symm_apply]
  simp

end General

section Example

open ActionDeloop

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] (χ : Q → A → Kˣ)
  (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)

/-- Example. In the 2-category whose objects are the elements of a set `Q`, whose 1-morphisms are
the elements of a group `A`, all from an object to itself, and whose 2-morphisms are the elements of
`K`, let the unit of the chosen adjunction of `a` at the object `x` be `χ x a`. Then the unit of the
left adjunction of `a` is `χ x (-a)`. -/
theorem leftAdj_unit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (leftAdj (planar χ hχ) f).unit = χ y.as (-Hom.elt f) :=
  (comp_elt _ _).trans (by rw [eqToHom_elt, mul_one]; rfl)

end Example

end Published2.PlanarPivotal.LeftAdjunctionSanity
