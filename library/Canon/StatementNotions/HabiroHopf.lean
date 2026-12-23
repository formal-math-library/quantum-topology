/-
Habiro Hopf algebras in braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# Habiro Hopf algebras

A Hopf algebra in a braided monoidal category acts on itself by the adjoint action.  The action is
braided cocommutative when the two parts of the coproduct may be exchanged in it, passing the
element acted upon on either side.  A Habiro Hopf algebra is a Hopf algebra with such an adjoint
action, a copairing and a pairing inverse to each other, and a central ribbon element from which
the copairing is made.

## Main definitions

* `StatementNotions.adjointAction`: the left adjoint actions of a Hopf algebra on its powers.
* `StatementNotions.IsBraidedCocommutative`: braided cocommutativity of the adjoint action.
* `StatementNotions.HabiroHopfObj X`: a Habiro Hopf algebra structure on the object `X`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The powers `𝟙`, `X`, `X ⊗ X`, `X ⊗ (X ⊗ X)`, … of an object. -/
abbrev powerObj (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => X
  | n + 2 => X ⊗ powerObj X (n + 1)

/-- The left adjoint actions `α_n : X ⊗ X ^ n ⟶ X ^ n` of a Hopf algebra on its powers: `α₀` is the
counit, `α₁` is `α = μ ∘ (μ ⊗ S) ∘ (id ⊗ c) ∘ (Δ ⊗ id)`, and `α_{n+1}` is
`(α ⊗ α_n) ∘ (id ⊗ c ⊗ id) ∘ (Δ ⊗ id)` for `n ≥ 1`.

Convention: an index that is left out is `1`, so that `adjointAction X` is `α`.

See more: bbrp-algebraic-presentation-4 p.16 -/
def adjointAction (X : C) [HopfObj X] : (n : ℕ := 1) → (X ⊗ powerObj X n ⟶ powerObj X n)
  | 0 => (ρ_ X).hom ≫ ε[X]
  | n + 1 =>
    let α : X ⊗ X ⟶ X :=
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X]
    match n with
    | 0 => α
    | n + 1 => Δ[X] ▷ _ ≫ tensorμ X X X (powerObj X (n + 1)) ≫ (α ⊗ₘ adjointAction X (n + 1))

/-- The left adjoint action of a Hopf algebra is **braided cocommutative**, axiom `(h0)`: letting
the first part of a coproduct act and passing the second part over gives the same as letting the
second part act and passing the result back under the first.

See more: bbrp-algebraic-presentation-4 p.18 -/
def IsBraidedCocommutative (X : C) [HopfObj X] : Prop :=
  Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAction X ▷ X =
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAction X ≫ (β_ X X).inv

/-- A **Habiro Hopf algebra** structure on an object of a braided monoidal category: a Hopf algebra
with invertible antipode and braided cocommutative left adjoint action, a copairing `𝟙 ⟶ X ⊗ X`,
a pairing `X ⊗ X ⟶ 𝟙`, a ribbon element `𝟙 ⟶ X` and its multiplicative inverse, subject to the
axioms `(h0)`–`(h9)`.

See more: bbrp-algebraic-presentation-4 p.26 -/
structure HabiroHopfObj (X : C) where
  /-- The Hopf algebra. -/
  [hopf : HopfObj X]
  /-- The inverse of the antipode. -/
  antipodeInv : X ⟶ X
  antipode_antipodeInv : 𝒮[X] ≫ antipodeInv = 𝟙 X
  antipodeInv_antipode : antipodeInv ≫ 𝒮[X] = 𝟙 X
  /-- The copairing. -/
  copairing : 𝟙_ C ⟶ X ⊗ X
  /-- The pairing. -/
  pairing : X ⊗ X ⟶ 𝟙_ C
  /-- The ribbon element. -/
  ribbon : 𝟙_ C ⟶ X
  /-- The multiplicative inverse of the ribbon element. -/
  ribbonInv : 𝟙_ C ⟶ X
  /-- Axiom (h0). -/
  isBraidedCocommutative : IsBraidedCocommutative X
  /-- Axiom (h1). -/
  ribbon_central : (λ_ X).inv ≫ ribbon ▷ X ≫ μ[X] = (ρ_ X).inv ≫ X ◁ ribbon ≫ μ[X]
  /-- Axiom (h2). -/
  ribbon_ribbonInv : (λ_ (𝟙_ C)).inv ≫ (ribbon ⊗ₘ ribbonInv) ≫ μ[X] = η[X]
  /-- Axiom (h3). -/
  ribbon_counit : ribbon ≫ ε[X] = 𝟙 (𝟙_ C)
  /-- Axiom (h4). -/
  ribbon_antipode : ribbon ≫ 𝒮[X] = ribbon
  /-- Axiom (h5). -/
  copairing_eq : copairing = ribbon ≫ Δ[X] ≫
    (((λ_ X).inv ≫ ribbonInv ▷ X ≫ μ[X]) ⊗ₘ ((ρ_ X).inv ≫ X ◁ ribbonInv ≫ μ[X]))
  /-- Axiom (h6). -/
  copairing_comul : copairing ≫ X ◁ Δ[X] =
    copairing ≫ BPHopfObj.insertCopairing copairing ≫ μ[X] ▷ (X ⊗ X)
  /-- Axiom (h7). -/
  copairing_pairing :
    (λ_ X).inv ≫ copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ pairing ≫ (ρ_ X).hom = 𝟙 X
  /-- Axiom (h7'). -/
  pairing_copairing :
    (ρ_ X).inv ≫ X ◁ copairing ≫ (α_ X X X).inv ≫ pairing ▷ X ≫ (λ_ X).hom = 𝟙 X
  /-- Axiom (h8). -/
  ribbon_pairing : (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (ribbon ⊗ₘ ribbon) ≫ μ[X]) ⊗ₘ ribbon) ≫
    pairing = 𝟙 (𝟙_ C)
  /-- Axiom (h9). -/
  antipode_antipode : 𝒮[X] ≫ 𝒮[X] =
    (ρ_ X).inv ≫ X ◁ copairing ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
      X ◁ pairing ≫ (ρ_ X).hom

end StatementNotions
