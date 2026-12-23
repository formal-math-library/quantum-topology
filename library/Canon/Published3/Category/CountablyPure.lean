/-
Countably pure subfamilies of a family of sets with unary operations.
-/
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Set.Countable

/-!
# Countably pure subfamilies

A functor of sets, or more generally a family of sets with unary operations between them, may be
seen as an algebra with many sorts. A subfamily is pure if every system of equations with parameters
in the subfamily that has a solution in the whole family already has one in the subfamily.

## Main definition

* `Published3.IsCountablyPure F S`: the subfamily `S` of `F` is pure for countable systems.
-/

universe w v u

open CategoryTheory

namespace Published3

/-- Let `F` be a family of sets with a unary operation for each arrow of a quiver. A subfamily `S`
is **countably pure** (`ℵ₁`-pure) if every system of countably many equations `f xᵢ = xⱼ` between
unknowns `x₀, x₁, …`, some of which are given by elements of `S`, has a solution in `S` if it has
one in `F`.

See more: standard textbooks -/
def IsCountablyPure {J : Type u} [Quiver.{v} J] (F : J ⥤q Type w) (S : ∀ j, Set (F.obj j)) : Prop :=
  ∀ (s : ℕ → J) (E : Set (Σ i j, s i ⟶ s j)) (P : Set ℕ) (x : ∀ i, F.obj (s i)), E.Countable →
    (∀ e ∈ E, F.map e.2.2 (x e.1) = x e.2.1) → (∀ i ∈ P, x i ∈ S (s i)) →
      ∃ y : ∀ i, F.obj (s i), (∀ i, y i ∈ S (s i)) ∧ (∀ e ∈ E, F.map e.2.2 (y e.1) = y e.2.1) ∧
        ∀ i ∈ P, y i = x i

end Published3
