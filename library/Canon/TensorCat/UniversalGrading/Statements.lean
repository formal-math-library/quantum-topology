/-
The universal grading of a fusion category, its trivial component and its group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Canon.TensorCat.Centralizer
import Canon.TensorCat.FPdim
import Canon.TensorCat.MaximalPointed
import Canon.TensorCat.TrivialComponent
import Canon.TensorCat.UniversalGrading
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.Data.ZMod.Defs

/-!
# The universal grading of a fusion category

* existence and uniqueness of the universal grading, and its characters as the tensor
  automorphisms of the identity functor;
* its trivial component is the adjoint subcategory;
* for a non-degenerate braided fusion category its group is the dual of the group of invertible
  objects, and the adjoint and the pointed subcategories centralize each other;
* fusion categories of prime power Frobenius–Perron dimension `p ^ n` have a faithful grading of
  order `p` and are nilpotent.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w₁ w₂ v u

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k

/-- A fusion category has a universal grading: there is a faithful grading through which every
faithful grading factors by exactly one homomorphism of groups, sending the degree of each
simple object to its degree, and every such homomorphism is surjective. Two universal gradings
differ by exactly one isomorphism of groups respecting the components. The monoidal natural
automorphisms of the identity functor are the characters of the universal grading group, each
acting on an object of degree `u` by the value of its character at `u`.

Catalogue: qt-thm-w-existence-of-the-universal-grading-of-a-fusion-c
First proved or stated (we believe): Gelaki–Nikshych (2008), Nilpotent fusion categories. -/
theorem exists_isUniversal_grading :
    (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∀ (G : Type w₂) [Group G] (δ : Grading G C), δ.IsFaithful →
        (∃! π : U →* G, ∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ∧
        ∀ π : U →* G, (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) →
          Function.Surjective π) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C) (U' : Type w₂) [Group U'] (γ' : Grading U' C),
      γ.IsUniversal → γ'.IsUniversal →
        ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X) ∧
    ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ),
        ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : U) (X : C), γ.component u X →
          ψ.hom.hom.app X = ((e ψ u : kˣ) : k) • 𝟙 X := sorry

/-- The trivial component of any universal grading of a fusion category is the adjoint
subcategory.

Catalogue: qt-thm-w-trivial-component-of-the-universal-grading-equal
First proved or stated (we believe): Gelaki–Nikshych (2008), Nilpotent fusion categories. -/
theorem trivialComponent_eq_adjointSubcategory_of_isUniversal [RightRigidCategory C]
    [HasBinaryBiproducts C] (U : Type w₁) [Group U] (γ : Grading U C) (hγ : γ.IsUniversal) :
    γ.trivialComponent = adjointSubcategory C := sorry

/-- A fusion category over an algebraically closed field of characteristic zero has a universal
grading, unique up to a unique isomorphism of the grading groups carrying one grading to the
other. If it is braided, its invertible objects form a finite abelian group, and if the braiding is
non-degenerate the universal grading group is isomorphic to the character group of this group, by
the scalars of the double braidings of invertible with homogeneous objects.

Catalogue: qt-thm-w-universal-grading-group-of-a-non-degenerate-brai
First proved or stated (we believe): Schneider (2001), Some properties of factorizable Hopf algebras [Hopf algebra case]; Gelaki, Nikshych (2008), Nilpotent fusion categories [modular case]; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I [non-degenerate case, stated as known]. -/
theorem universalGradingGroup_mulEquiv_characters_invertible [CharZero k] :
    (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C) (U' : Type w₂) [Group U'] (γ' : Grading U' C),
      γ.IsUniversal → γ'.IsUniversal →
        ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X) ∧
    ∀ [BraidedCategory C], Finite (Skeleton C)ˣ ∧ (∀ a b : (Skeleton C)ˣ, a * b = b * a) ∧
      (HasTrivialMugerCenter C → ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
        ∃ e : U ≃* ((Skeleton C)ˣ →* kˣ),
          ∀ (g : (Skeleton C)ˣ) (u : U) (X : C), γ.component u X →
            (β_ ((fromSkeleton C).obj g.1) X).hom ≫ (β_ X ((fromSkeleton C).obj g.1)).hom =
              ((e u g : kˣ) : k) • 𝟙 ((fromSkeleton C).obj g.1 ⊗ X)) := sorry

/-- In a non-degenerate braided fusion category over an algebraically closed field of
characteristic zero the adjoint subcategory and the maximal pointed subcategory are each other's
centralizer, and the simple objects of the latter are the invertible objects.

Catalogue: qt-thm-w-adjoint-and-pointed-subcategories-of-a-non-degen
First proved or stated (we believe): Gelaki, Nikshych (2008), Nilpotent fusion categories [pseudounitary modular case]; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I [non-degenerate case]. -/
theorem centralizer_adjointSubcategory_eq_maximalPointedSubcategory [CharZero k]
    [BraidedCategory C] [RightRigidCategory C] [HasBinaryBiproducts C]
    (hC : HasTrivialMugerCenter C) :
    centralizer (adjointSubcategory C) = maximalPointedSubcategory k C ∧
    centralizer (maximalPointedSubcategory k C) = adjointSubcategory C ∧
    ∀ (X : C), Simple X ∧ maximalPointedSubcategory k C X ↔ IsInvertible X := sorry

end Fusion

/-- A fusion category over an algebraically closed field of characteristic zero whose
Frobenius–Perron dimension is a positive power of a prime `p` has a faithful grading by the
cyclic group of order `p` and is nilpotent.

Catalogue: qt-thm-w-fusion-categories-of-prime-power-frobeniusperron
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories; Gelaki, Nikshych (2008), Nilpotent fusion categories (nilpotency formulation). -/
theorem isUpperCentralNilpotent_of_FPdimCat_eq_primePow (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [RightRigidCategory C] [LeftRigidCategory C] {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (h : FPdimCat k C = (p : ℝ) ^ n) :
    (∃ γ : Grading (Multiplicative (ZMod p)) C, γ.IsFaithful) ∧ IsUpperCentralNilpotent C := sorry

end TensorCat
