import Canon.TensorCat.CStarPositive
import Canon.TensorCat.Functor
import Canon.TensorCat.UnitaryModule

/-!
# Unitary fusion categories with positive forms and their unitary equivalences

In the theory of subfactors a C*-fusion category is a fusion category whose morphism spaces
are Hilbert spaces: it has a dagger that respects the tensor product and for which every
`f† ∘ f` is positive. These are the categories of `TensorCat.IsUnitaryFusion`; this file states them
with the positivity law of C*-categories, `TensorCat.IsCStarPositive`, and defines the equivalences
of such categories.

## Main definitions

* `TensorCat.IsCStarFusion C`: the fusion category `C` with its dagger is a C*-tensor
  category.
* `TensorCat.IsUnitaryMonoidalEquivalence F`: the monoidal functor `F : D ⥤ C` is a unitary
  monoidal equivalence of `D` with `C`.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

/-- A fusion category `C` over `ℂ` with a dagger is a **C*-fusion category**: a C*-tensor
category in the standard sense that is a fusion category. The dagger satisfies the laws of
`TensorCat.IsUnitaryFusion` (`f† ∘ f = 0` only for `f = 0`, the dagger of a tensor product of
morphisms is the tensor product of the daggers, and the associator and the unitors are unitary)
and the positivity axiom of C*-categories: every `f† ∘ f` is a positive element `g† ∘ g` of the
algebra of endomorphisms of the source of `f`. Equivalently the Hermitian forms
`⟨f, g⟩ 𝟙 = g† ∘ f` on the morphisms out of the simple objects are positive definite.

See more: chen-standard-lambda-lattices p.33
Original citation: Neshveyev, Tuset, Compact quantum groups and their representation categories.
See more: Reutter, Uniqueness of unitary structure for unitarizable fusion categories, arXiv:1906.09710,
Section 1.2; Bärenz, Barrett, Dichromatic state sum models for four-manifolds from pivotal functors,
arXiv:1601.03580
Convention: a C*-tensor category whose tensor category is fusion, so rigid and Cauchy complete. The morphism spaces are finite-dimensional, so properness and positivity of every `f† ∘ f` make each endomorphism algebra a C*-algebra for the dagger; the norms are then unique and are no data. -/
class IsCStarFusion (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop
    extends IsUnitaryFusion C where
  cstarPositive : IsCStarPositive C

/-- A monoidal functor `F : D ⥤ C` between `ℂ`-linear monoidal categories with daggers is a
**unitary monoidal equivalence** when

* `F` is `ℂ`-linear;
* `F` is full and faithful;
* `F` is a unitary monoidal functor: it commutes with the daggers, and its structure
  isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` and `𝟙 ≅ F 𝟙` are unitary;
* every object of `C` is unitarily isomorphic to `F X` for an object `X` of `D`, by an
  isomorphism `u` with `u† = u⁻¹`.

The first, second and last conditions together with the commutation with the daggers say that
the underlying functor is a `*`-equivalence: it then has an inverse that commutes with the
daggers, with unitary unit and counit. The monoidal structure of `F` is the instance argument.

See more: reutter-uniqueness-unitary-structure p.7
Convention: the source's D and C are *-monoidal; the definition reads only their linear, monoidal and dagger structures and so is written for any such categories, agreeing with the source on *-monoidal ones. Linearity is part of the source's *-equivalence. -/
def IsUnitaryMonoidalEquivalence {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [DaggerCategory D] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] (F : D ⥤ C)
    [F.Monoidal] : Prop :=
  (F.Additive ∧ F.Linear ℂ) ∧ (F.Full ∧ F.Faithful) ∧ IsUnitaryMonoidalFunctor F ∧
    ∀ Y : C, ∃ (X : D) (u : F.obj X ≅ Y), dagger u.hom = u.inv

end TensorCat
