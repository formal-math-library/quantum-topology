/-
Tests of linear monoidal categories over a commutative ring.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Canon.Lemmas.TensorCat.TwistedScalar
import Canon.Published3.Category.LinearMonoidalCategory
import Canon.TensorCat.LinearMonoidalCat

/-!
# Tests of linear monoidal categories over a commutative ring

The modules over a commutative ring are a linear monoidal category.  Over a field the linear
monoidal categories are those of `CategoryTheory.LinearMonoidalCat`.  The category
`TensorCat.TwistedCat`, in which scalars act on the endomorphisms of one object through complex
conjugation, is not one.
-/

namespace Published3.LinearMonoidalCategorySanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- The modules over a commutative ring, with their tensor product. -/
abbrev modules (R : Type u) [CommRing R] : LinearMonoidalCategory.{u, u, u + 1} R where
  carrier := ModuleCat.{u} R

/-- In the category of modules the tensor product of morphisms acts on pure tensors factor by
factor, scalars multiply the values of a morphism, and the unit object is the ring. -/
theorem modules_tensorHom_tmul (R : Type u) [CommRing R] {K L M N : modules R} (f : K ⟶ L)
    (g : M ⟶ N) (r : R) (x : K) (y : M) :
    (f ⊗ₘ g).hom (x ⊗ₜ[R] y) = f.hom x ⊗ₜ[R] g.hom y ∧ (r • f).hom x = r • f.hom x ∧
      (𝟙_ (modules R) : ModuleCat.{u} R) = ModuleCat.of R R :=
  ⟨rfl, rfl, rfl⟩

/-- Over a field the linear monoidal categories are those of `CategoryTheory.LinearMonoidalCat`,
with the same objects and the same structure. -/
theorem exists_equiv_linearMonoidalCat (k : Type w) [Field k] :
    ∃ e : LinearMonoidalCategory.{w, v, u} k ≃ LinearMonoidalCat.{w, v, u} k,
      ∀ A, e A = ⟨A.carrier⟩ :=
  ⟨⟨fun A => ⟨A.carrier⟩, fun A => ⟨A.carrier⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

variable {R : Type w} [CommRing R] (A : LinearMonoidalCategory.{w, v, u} R)

/-- Tensoring on the left with an object is linear. -/
theorem whiskerLeft_smul (r : R) (X : A) {Y Z : A} (f : Y ⟶ Z) : X ◁ (r • f) = r • (X ◁ f) :=
  MonoidalLinear.whiskerLeft_smul X r f

/-- Tensoring on the right with an object is linear. -/
theorem smul_whiskerRight (r : R) {Y Z : A} (f : Y ⟶ Z) (X : A) : (r • f) ▷ X = r • (f ▷ X) :=
  MonoidalLinear.smul_whiskerRight r f X

/-- The category `TensorCat.TwistedCat`, with its linear and its monoidal structure, is not linear:
the tensor product of its morphisms is additive in each variable, but does not commute with
scalars. -/
theorem not_monoidalLinear_twistedCat :
    MonoidalPreadditive TwistedCat ∧ ¬MonoidalLinear ℂ TwistedCat :=
  ⟨inferInstance, fun h => TwistedCat.not_whiskerLeft_smul fun r X {_ _} f =>
    h.whiskerLeft_smul X r f⟩

end Published3.LinearMonoidalCategorySanity
