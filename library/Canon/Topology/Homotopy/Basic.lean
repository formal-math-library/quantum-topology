import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Equiv

universe u v

open CategoryTheory unitInterval

namespace ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def Homotopy.onCylinder {f₀ f₁ : C(X, Y)} (F : Homotopy f₀ f₁) : C(X × I, Y) :=
  F.toContinuousMap.comp prodSwap

@[simp]
lemma Homotopy.onCylinder_apply {f₀ f₁ : C(X, Y)} (F : Homotopy f₀ f₁) (x : X) (t : I) :
    F.onCylinder (x, t) = F (t, x) := rfl

abbrev HomotopyOfPairs (f₀ f₁ : C(X, Y)) (A : Set X) (B : Set Y) :=
  HomotopyWith f₀ f₁ fun f ↦ Set.MapsTo f A B

abbrev HomotopicOfPairs (f₀ f₁ : C(X, Y)) (A : Set X) (B : Set Y) : Prop :=
  HomotopicWith f₀ f₁ fun f ↦ Set.MapsTo f A B

abbrev BasedHomotopy (f₀ f₁ : C(X, Y)) (x₀ : X) (y₀ : Y) :=
  HomotopyOfPairs f₀ f₁ {x₀} {y₀}

abbrev BasedHomotopic (f₀ f₁ : C(X, Y)) (x₀ : X) (y₀ : Y) : Prop :=
  HomotopicOfPairs f₀ f₁ {x₀} {y₀}

abbrev BasedMap (x₀ : X) (y₀ : Y) : Type (max u v) :=
  {f : C(X, Y) // f x₀ = y₀}

def IsHomotopyEquiv (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp f).Homotopic (.id X) ∧ (f.comp g).Homotopic (.id Y)

structure BasedHomotopyEquiv (x₀ : X) (y₀ : Y) where
  toFun : BasedMap x₀ y₀
  invFun : BasedMap y₀ x₀
  left_inv : BasedHomotopic (invFun.1.comp toFun.1) (.id X) x₀ x₀
  right_inv : BasedHomotopic (toFun.1.comp invFun.1) (.id Y) y₀ y₀

end ContinuousMap

abbrev PointedTopCat : Type (u + 1) :=
  Under (TopCat.of PUnit.{u + 1})

namespace PointedTopCat

def pt (X : PointedTopCat.{u}) : X.right :=
  X.hom.hom PUnit.unit

def of (X : Type u) [TopologicalSpace X] (x : X) : PointedTopCat.{u} :=
  Under.mk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))

def homotopic : HomRel PointedTopCat.{u} := fun ⦃X Y⦄ f g ↦
  ContinuousMap.BasedHomotopic f.right.hom g.right.hom X.pt Y.pt

abbrev HomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient homotopic.{u}

end PointedTopCat

namespace TopCat

def homotopic : HomRel TopCat.{u} := fun ⦃_ _⦄ f g ↦ ContinuousMap.Homotopic f.hom g.hom

abbrev HomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient homotopic.{u}

end TopCat
