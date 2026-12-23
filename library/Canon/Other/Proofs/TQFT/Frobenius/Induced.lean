import Canon.Other.Proofs.Category.Frobenius.Basic
import Canon.Other.Proofs.TQFT.Basic
import Canon.Other.Proofs.TQFT.Circle
import Canon.Other.Proofs.TQFT.Elementary

/-!
# The Frobenius algebra of a two-dimensional theory

A two-dimensional theory gives the space of the circle four maps, by the pair of pants in its two
directions and the disc in its two directions.

## Main definitions

* `Canon.Bord.circle`: the circle as an object of `Bord 1`.
* `Canon.TQFT.IsInducedFrobenius Z A φ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon

/-- The circle as an object of the bordism category.
-/
@[reducible]
def Bord.circle : Bord 1 := ⟨TQFT.circle⟩

namespace TQFT

universe u

variable {k : Type u} [CommRing k]

/-- A morphism is given by a connected elementary bordism: for source and target made of circles
this is a disc or a pair of pants. -/
def IsElementaryConnected {X Y : Bord 1} (f : X ⟶ Y) : Prop :=
  ∃ W : Bordism X.manifold Y.manifold, ConnectedSpace W.carrier ∧ W.IsElementary ∧
    Bord.homMk W = f

/-- The Frobenius algebra `A` is the one that the two-dimensional theory `Z` induces on the space
of the circle, `φ` identifying the two: the pair of pants from two circles to one is the
multiplication, the one from one circle to two is the comultiplication, the disc into the circle
is the unit and the disc out of the circle is the counit. Each holds, after the structure maps
of the monoidal functor, for every connected elementary bordism with these ends, and there is one.

-/
def IsInducedFrobenius (Z : TQFT k 1) (A : FrobeniusAlgebra k)
    (φ : A.X ≅ Z.toFunctor.obj Bord.circle) : Prop :=
  (∃ f : Bord.circle ⊗ Bord.circle ⟶ Bord.circle, IsElementaryConnected f) ∧
  (∃ f : Bord.circle ⟶ Bord.circle ⊗ Bord.circle, IsElementaryConnected f) ∧
  (∃ f : 𝟙_ (Bord 1) ⟶ Bord.circle, IsElementaryConnected f) ∧
  (∃ f : Bord.circle ⟶ 𝟙_ (Bord 1), IsElementaryConnected f) ∧
  (∀ f : Bord.circle ⊗ Bord.circle ⟶ Bord.circle, IsElementaryConnected f →
    μ[A.X] ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫
      Functor.LaxMonoidal.μ Z.toFunctor Bord.circle Bord.circle ≫ Z.toFunctor.map f) ∧
  (∀ f : Bord.circle ⟶ Bord.circle ⊗ Bord.circle, IsElementaryConnected f →
    Δ[A.X] ≫ (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ Z.toFunctor Bord.circle Bord.circle =
      φ.hom ≫ Z.toFunctor.map f) ∧
  (∀ f : 𝟙_ (Bord 1) ⟶ Bord.circle, IsElementaryConnected f →
    η[A.X] ≫ φ.hom = Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.toFunctor.map f) ∧
  (∀ f : Bord.circle ⟶ 𝟙_ (Bord 1), IsElementaryConnected f →
    ε[A.X] ≫ Functor.LaxMonoidal.ε Z.toFunctor = φ.hom ≫ Z.toFunctor.map f)

end TQFT

end Canon
