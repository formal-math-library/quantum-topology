/-
Endomorphisms on neighbouring factors of a tensor power.
-/
import Canon.BraidRep.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Endomorphisms on neighbouring factors

An endomorphism of `X ⊗ X` acts on all pairs of neighbouring factors of a tensor power of `X`.
Kazhdan and Wenzl find the Hecke algebras in a relation between its two copies on the third power.

* `adjacent a n i`: the endomorphism `a` of `X ⊗ X` on the factors `i` and `i + 1` of `X^{⊗n}`.
* `BraidRelation γ a`: the relation of Kazhdan and Wenzl.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- An endomorphism of `X ⊗ X` on the first two factors of `X ⊗ (X ⊗ Y)`. -/
def onFirst (a : X ⊗ X ⟶ X ⊗ X) (Y : C) : X ⊗ (X ⊗ Y) ⟶ X ⊗ (X ⊗ Y) :=
  (α_ X X Y).inv ≫ a ▷ Y ≫ (α_ X X Y).hom

/-- An endomorphism `a` of `X ⊗ X` **on two neighbouring factors of a tensor power**: the
endomorphism `ι^{⊗i} ⊗ a ⊗ ι^{⊗(n-i-2)}` of `X^{⊗n}`, which is `a` on the factors `i` and `i + 1`
and the identity on the others.

Convention: factors are numbered from 0; the category need not be strict, and the power is bracketed to the right.

See more: jordans-sl-n-type p.16 -/
def adjacent (a : X ⊗ X ⟶ X ⊗ X) : (n : ℕ) → Fin (n - 1) → End (tensorPow X n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => Fin.cases (onFirst a (tensorPow X n)) (fun j => X ◁ adjacent a (n + 1) j) i

/-- The **relation of Kazhdan and Wenzl** between the two copies `a₁ = a ⊗ ι` and `a₂ = ι ⊗ a` on
`X ⊗ X ⊗ X` of an endomorphism `a` of `X ⊗ X`: `a₁ a₂ a₁ - γ a₁ = a₂ a₁ a₂ - γ a₂`.

See more: jordans-sl-n-type p.16 -/
def BraidRelation {k : Type w} [Semiring k] [Preadditive C] [Linear k C] (γ : k)
    (a : X ⊗ X ⟶ X ⊗ X) : Prop :=
  onFirst a X ≫ X ◁ a ≫ onFirst a X - γ • onFirst a X =
    X ◁ a ≫ onFirst a X ≫ X ◁ a - γ • X ◁ a

end Published3.KazhdanWenzl
