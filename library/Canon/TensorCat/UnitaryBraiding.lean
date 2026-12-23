/-
Braidings of unitary fusion categories, given by the crossings of particle types.
-/
import Canon.TensorCat.Unitary

/-!
# Braidings of a unitary fusion category, on its particle types

The particle types of a unitary fusion category are its simple objects. In the description of
anyons a braiding is given on particle types alone: a unitary crossing
`R a b : a ⊗ b ⟶ b ⊗ a` for every ordered pair of particle types, subject to the Yang–Baxter
equation and to the rule that a strand slides over and under every splitting vertex
`c ⟶ x ⊗ y` and every fusion vertex `x ⊗ y ⟶ c`.

## Main definitions

* `TensorCat.SlidesOverSplitting X`, `TensorCat.SlidesOverFusion X`: the two sliding rules,
  for a family of crossings `X p q : p ⊗ q ⟶ q ⊗ p` of simple objects.
* `TensorCat.UnitaryBraiding C`: a braiding of the unitary fusion category `C`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

section Sliding

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A family of crossings `X p q : p ⊗ q ⟶ q ⊗ p` of simple objects slides across splitting
vertices when, for all simple objects `x`, `y`, `c`, `d` and every splitting operator
`ψ : c ⟶ x ⊗ y`, the strand `d` may be moved across the vertex `ψ` from either side:
`(1 ⊗ ψ) ∘ X c d = (X x d ⊗ 1) ∘ (1 ⊗ X y d) ∘ (ψ ⊗ 1)` as morphisms `c ⊗ d ⟶ d ⊗ (x ⊗ y)` and
`(ψ ⊗ 1) ∘ X d c = (1 ⊗ X d y) ∘ (X d x ⊗ 1) ∘ (1 ⊗ ψ)` as morphisms `d ⊗ c ⟶ (x ⊗ y) ⊗ d`, the
triple tensor products being rebracketed by the associator. -/
def SlidesOverSplitting (X : ∀ (p q : C) [Simple p] [Simple q], p ⊗ q ⟶ q ⊗ p) : Prop :=
  ∀ (x y c d : C) [Simple x] [Simple y] [Simple c] [Simple d] (ψ : c ⟶ x ⊗ y),
    X c d ≫ d ◁ ψ =
        ψ ▷ d ≫ (α_ x y d).hom ≫ x ◁ X y d ≫ (α_ x d y).inv ≫ X x d ▷ y ≫ (α_ d x y).hom ∧
      X d c ≫ ψ ▷ d =
        d ◁ ψ ≫ (α_ d x y).inv ≫ X d x ▷ y ≫ (α_ x d y).hom ≫ x ◁ X d y ≫ (α_ x y d).inv

/-- A family of crossings `X p q : p ⊗ q ⟶ q ⊗ p` of simple objects slides across fusion
vertices when, for all simple objects `x`, `y`, `c`, `d` and every fusion operator
`φ : x ⊗ y ⟶ c`, the strand `d` may be moved across the vertex `φ` from either side:
`X c d ∘ (φ ⊗ 1) = (1 ⊗ φ) ∘ (X x d ⊗ 1) ∘ (1 ⊗ X y d)` as morphisms `(x ⊗ y) ⊗ d ⟶ d ⊗ c` and
`X d c ∘ (1 ⊗ φ) = (φ ⊗ 1) ∘ (1 ⊗ X d y) ∘ (X d x ⊗ 1)` as morphisms `d ⊗ (x ⊗ y) ⟶ c ⊗ d`, the
triple tensor products being rebracketed by the associator. -/
def SlidesOverFusion (X : ∀ (p q : C) [Simple p] [Simple q], p ⊗ q ⟶ q ⊗ p) : Prop :=
  ∀ (x y c d : C) [Simple x] [Simple y] [Simple c] [Simple d] (φ : x ⊗ y ⟶ c),
    φ ▷ d ≫ X c d =
        (α_ x y d).hom ≫ x ◁ X y d ≫ (α_ x d y).inv ≫ X x d ▷ y ≫ (α_ d x y).hom ≫ d ◁ φ ∧
      d ◁ φ ≫ X d c =
        (α_ d x y).inv ≫ X d x ▷ y ≫ (α_ x d y).hom ≫ x ◁ X d y ≫ (α_ x y d).inv ≫ φ ▷ d

end Sliding

/-- A braiding of a unitary fusion category `C`, given on its particle types, the simple objects
of `C`. It consists of a crossing `R a b : a ⊗ b ⟶ b ⊗ a` for every ordered pair of particle
types `a`, `b`, the exchange of the two particles, such that

1. every `R a b` is unitary: it is invertible and its inverse is its adjoint `(R a b)†`, the
   crossing of the opposite kind;
2. the Yang–Baxter equation holds: for all particle types `a`, `b`, `c`,
   `(R b c ⊗ 1) ∘ (1 ⊗ R a c) ∘ (R a b ⊗ 1) = (1 ⊗ R a b) ∘ (R a c ⊗ 1) ∘ (1 ⊗ R b c)` as
   morphisms from `a ⊗ b ⊗ c` to `c ⊗ b ⊗ a`;
3. a strand slides across every trivalent vertex: the crossings `R` slide across splitting
   vertices and across fusion vertices (`TensorCat.SlidesOverSplitting`,
   `TensorCat.SlidesOverFusion`), and so do the opposite crossings
   `(R q p)† : p ⊗ q ⟶ q ⊗ p` put in the place of `R p q`.

Convention: the triple tensor products, which the source writes without brackets, are
rebracketed by the associator of `C`; the Yang–Baxter equation is an equation of morphisms
from `(a ⊗ b) ⊗ c` to `c ⊗ (b ⊗ a)`.

See more: kitaev-anyons p.80
See more: kitaev-anyons p.80 -/
structure UnitaryBraiding (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] where
  /-- The crossing `R a b : a ⊗ b ⟶ b ⊗ a` that exchanges the particle types `a` and `b`. -/
  R (a b : C) [Simple a] [Simple b] : a ⊗ b ⟶ b ⊗ a
  R_comp_dagger (a b : C) [Simple a] [Simple b] : R a b ≫ dagger (R a b) = 𝟙 (a ⊗ b)
  dagger_comp_R (a b : C) [Simple a] [Simple b] : dagger (R a b) ≫ R a b = 𝟙 (b ⊗ a)
  yang_baxter (a b c : C) [Simple a] [Simple b] [Simple c] :
    R a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ R a c ≫ (α_ b c a).inv ≫ R b c ▷ a ≫ (α_ c b a).hom =
      (α_ a b c).hom ≫ a ◁ R b c ≫ (α_ a c b).inv ≫ R a c ▷ b ≫ (α_ c a b).hom ≫ c ◁ R a b
  slidesOverSplitting : SlidesOverSplitting R
  slidesOverSplitting_dagger : SlidesOverSplitting fun p q => dagger (R q p)
  slidesOverFusion : SlidesOverFusion R
  slidesOverFusion_dagger : SlidesOverFusion fun p q => dagger (R q p)

end TensorCat
