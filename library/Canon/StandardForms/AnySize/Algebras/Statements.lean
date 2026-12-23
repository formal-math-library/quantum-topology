import Canon.CobordismGeneral.Algebras
import Canon.CobordismLurie.AnyUniverse
import Canon.Frobenius.Separable
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.ZeroTruncated
import Canon.Morita.Bicategory
import Canon.TensorCat.TC.Presentation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Framed two-dimensional field theories with values in all algebras over a field

The algebras over a field `k`, of any dimension, all their bimodules and the maps of bimodules are
modelled by a symmetric monoidal `(∞, 2)`-category whose spaces lie in the universe above that of
`k`. Its fully dualizable objects are the finite-dimensional separable algebras up to Morita
equivalence, and these classify the framed two-dimensional field theories with values in it, the
bordisms being lifted to its universe.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie
open scoped TensorProduct

namespace StandardForms.AnySize

open CobordismGeneral Morita

/-- **Framed two-dimensional theories with values in the algebras of any dimension are separable
algebras.** Let `k` be a field, of whatever universe. There are a symmetric monoidal
`(∞, 2)`-category `C`, with spaces in the universe above that of `k`, and an object `[A]` of `C`
for every `k`-algebra `A`, of any dimension, with the following properties, in which algebras and
bimodules lie in the universe of `k`.

1. Every object of `C` is equivalent to some `[A]`.
2. The morphism `(∞, 1)`-category from `[A]` to `[B]` has discrete mapping spaces, and there are
   equivalences of its homotopy category with the category of all `(A, B)`-bimodules under which an
   identity goes to the regular bimodule and a composite to the relative tensor product, up to
   isomorphism.
3. `[k]` is a unit object and `[A ⊗[k] B]` is a monoidal product of `[A]` and `[B]`.
4. `[A]` is fully dualizable exactly when `A` is Morita equivalent to a finite-dimensional
   separable algebra.
5. Evaluation at the framed point is a bijection from the components of the space of framed
   field theories with values in `C` onto the Morita classes of finite-dimensional separable
   algebras: a theory goes to the class of `B` exactly when its value at the point is equivalent
   to `[B]`.

In particular `[k × k]` is the value at the point of a field theory, and `[k[x]]` and
`[k[x]/(x²)]` are not, the latter algebra being that of dual numbers.

Morita equivalence is equivalence in the bicategory of algebras, bimodules and bimodule maps.

Catalogue: qt-thm-w-std-anysize-algebras

See more: schommer-pries-thesis-2d-extended-tqft p.264
Convention: a morphism from A to B is an (A,B)-bimodule, composed in the order of travel, the thesis using the opposite order; separable means having a separability idempotent, equivalent to projectivity as a bimodule; bordisms are lifted to C's universe and not completed (same functors into complete C). -/
theorem algebras (k : Type u) [Field k] :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2,
      IsSymmetricMonoidalComplete C ∧
      ∃ obj : Alg2.{u} k → (C.obj (1 : ℕ)).Obj,
        (∀ x : (C.obj (1 : ℕ)).Obj, ∃ A : Alg2.{u} k,
          IsEquivalentObj (C.obj (1 : ℕ)) x (obj A)) ∧
        (∀ A B : Alg2.{u} k, ∀ f g : ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj,
          IsHomotopicallyDiscrete
            (((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace f g).core) ∧
        (∃ Φ : ∀ A B : Alg2.{u} k,
            hoCat ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)) ≌ (A ⟶ B),
          (∀ A a, IsIdentityArrow (C.obj (1 : ℕ)) a →
            Nonempty ((Φ A A).functor.obj a ≅ 𝟙 A)) ∧
          ∀ A B D a b c, IsCompositeArrow (C.obj (1 : ℕ)) a b c →
            Nonempty ((Φ A D).functor.obj c ≅
              (Φ A B).functor.obj a ≫ (Φ B D).functor.obj b)) ∧
        TensorCat.IsUnitObj C (m := (1 : ℕ)) (obj ⟨k⟩) ∧
        (∀ A B : Alg2.{u} k,
          TensorCat.IsTensorObj C (obj A) (obj B) (obj ⟨A.carrier ⊗[k] B.carrier⟩)) ∧
        (∀ A : Alg2.{u} k, IsFullyDualizable C (obj A) ↔ ∃ B : Alg2.{u} k,
          Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
            Nonempty (Bicategory.Equivalence A B)) ∧
        (∃ e : SSet.π₀ (symmMonoidalFun (liftGamma.{u + 1} (PBordFrGamma 2 2)) C).core ≃
            Quot fun B B' : {B : Alg2.{u} k //
                Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier} =>
              Nonempty (Bicategory.Equivalence B.1 B'.1),
          ∀ Z B, e (SSet.π₀.mk Z) = Quot.mk _ B ↔
            IsEquivalentObj (C.obj (1 : ℕ)) ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj B.1)) ∧
        (∃ Z, IsEquivalentObj (C.obj (1 : ℕ))
          ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨k × k⟩)) ∧
        ∀ Z,
          ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨Polynomial k⟩) ∧
            ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨DualNumber k⟩) :=
  sorry

end StandardForms.AnySize
