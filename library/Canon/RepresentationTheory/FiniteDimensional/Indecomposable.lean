import Canon.Skein.TemperleyLieb.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Combinatorics.Quiver.Prefunctor


universe v u w w₁

open CategoryTheory

namespace Module

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A module is indecomposable when it is not zero and, whenever it is the internal direct sum
of two submodules, one of the two is zero. -/
def IsIndecomposable : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule R M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- A module over a ring `R` is a principal indecomposable module when it is isomorphic to one
of the summands of some decomposition of the regular module `R` into finitely many
indecomposable submodules (left ideals). -/
def IsPrincipalIndecomposable : Prop :=
  ∃ (n : ℕ) (P : Fin n → Submodule R R), DirectSum.IsInternal P ∧
    (∀ i, IsIndecomposable R (P i)) ∧ ∃ i, Nonempty (M ≃ₗ[R] P i)

end Module

namespace Quiver

abbrev Representation (k : Type u) [Ring k] (Q : Type w) [Quiver.{w₁} Q] : Type _ :=
  Q ⥤q ModuleCat.{v} k

variable (k : Type u) [CommRing k] (Q : Type w) [Quiver.{w₁} Q] [Fintype Q] [DecidableEq Q]

abbrev PathAlgebra.Gen : Type _ := Q ⊕ (Σ a b : Q, a ⟶ b)

open FreeAlgebra in
inductive PathAlgebra.Rel :
    FreeAlgebra k (PathAlgebra.Gen Q) → FreeAlgebra k (PathAlgebra.Gen Q) → Prop
  | idem (a b : Q) :
      Rel (ι k (.inl a) * ι k (.inl b)) (if a = b then ι k (.inl a) else 0)
  | sum : Rel (∑ a, ι k (.inl a)) 1
  | target {a b : Q} (x : a ⟶ b) :
      Rel (ι k (.inl b) * ι k (.inr ⟨a, b, x⟩)) (ι k (.inr ⟨a, b, x⟩))
  | source {a b : Q} (x : a ⟶ b) :
      Rel (ι k (.inr ⟨a, b, x⟩) * ι k (.inl a)) (ι k (.inr ⟨a, b, x⟩))

abbrev PathAlgebra : Type _ := RingQuot (PathAlgebra.Rel k Q)

variable {Q}

def PathAlgebra.vertex (a : Q) : PathAlgebra k Q :=
  RingQuot.mkAlgHom k (PathAlgebra.Rel k Q) (FreeAlgebra.ι k (.inl a))

def PathAlgebra.arrow {a b : Q} (x : a ⟶ b) : PathAlgebra k Q :=
  RingQuot.mkAlgHom k (PathAlgebra.Rel k Q) (FreeAlgebra.ι k (.inr ⟨a, b, x⟩))

end Quiver

inductive KroneckerQuiver : Type
  | a
  | b
  deriving DecidableEq

namespace KroneckerQuiver

inductive Arrow : KroneckerQuiver → KroneckerQuiver → Type
  | X : Arrow a b
  | Y : Arrow a b

instance : Quiver KroneckerQuiver := ⟨Arrow⟩

instance : Fintype KroneckerQuiver := ⟨{a, b}, fun v => by cases v <;> decide⟩

end KroneckerQuiver

namespace TemperleyLieb

def standardLabels (n : ℕ) : Set ℤ := {p | 0 ≤ p ∧ 2 * p ≤ n}

def simpleLabels {R : Type u} [Zero R] (δ : R) (n : ℕ) : Set ℤ :=
  {p | p ∈ standardLabels n ∧ ¬(δ = 0 ∧ 0 < n ∧ 2 * p = n)}

noncomputable def extendByZero {R : Type u} [CommRing R] {δ : R} {n : ℕ} (S : Set ℤ)
    (V : S → ModuleCat.{v} (TemperleyLieb R δ n)) (p : ℤ) :
    ModuleCat.{v} (TemperleyLieb R δ n) := by
  classical
  exact if h : p ∈ S then V ⟨p, h⟩ else ModuleCat.of _ PUnit.{v + 1}

end TemperleyLieb
