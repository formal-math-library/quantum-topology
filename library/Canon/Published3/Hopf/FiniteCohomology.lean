/-
Finite generation of the cohomology of a bialgebra over classes of even degree.
-/
import Canon.Published3.Hopf.TotalCohomology

/-!
# Finite generation of the cohomology of a bialgebra

Classes in `Ext^•(k, k)` over a bialgebra `H` act on the cohomology `H^•(H, V)` of every module `V`
by composition.  The theorem of Friedlander and Suslin and its relatives say that, for certain
Hopf algebras, finitely many classes of even degree suffice for the cohomology of every
finite-dimensional module to be finitely generated over the algebra that they generate.

## Main definitions

* `Published3.IsFiniteOverClasses χ V`: the cohomology of `V` is finitely generated over the classes
  `χ`.
* `Published3.HasFiniteCohomology k H`: the finite generation property of `H`.
-/

noncomputable section

namespace Published3

open CategoryTheory Abelian DirectSum
open scoped ModuleCat

universe u v

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Bialgebra k H]

/-- Composition with a class of `Ext^d(k, k)`, on the cohomology of `V` in all degrees. -/
def composeClass {d : ℕ} (a : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) d)
    (V : ModuleCat.{u} H) : TotalCohomology k V →ₗ[k] TotalCohomology k V :=
  DirectSum.toModule k ℕ _ fun n =>
    DirectSum.lof k ℕ (fun m => Ext.{u} (Bialgebra.trivialModule k H) V m) (d + n) ∘ₗ
      Ext.precompOfLinear a k V rfl

/-- The cohomology `H^•(H, V)` is **finitely generated over the classes** `χ i` of `Ext^•(k, k)`, as
a module over the algebra that they generate, which acts by composition: there are finitely many
elements such that only the whole of `H^•(H, V)` is a subspace that contains them and is stable
under composition with each `χ i`.

See more: mpsw-cohomology-finite-dimensional p.23; mpsw-cohomology-finite-dimensional p.30
Convention: the classes `χ i` have any degrees `d i`; over a Hopf algebra those of even degree commute, so that the algebra is a quotient of the polynomial ring in them. -/
def IsFiniteOverClasses {ι : Type v} {d : ι → ℕ}
    (χ : ∀ i, Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) (d i))
    (V : ModuleCat.{u} H) : Prop :=
  ∃ s : Set (TotalCohomology k V), s.Finite ∧ ∀ N : Submodule k (TotalCohomology k V),
    s ⊆ N → (∀ i, ∀ x ∈ N, composeClass (χ i) V x ∈ N) → N = ⊤

variable (k H)

/-- **Finite generation of the cohomology of a bialgebra** `H`: there are finitely many classes of
even degree in `Ext^•(k, k)` over which the cohomology `H^•(H, V)` of every finite-dimensional
`H`-module `V` is finitely generated.

See more: mpsw-cohomology-finite-dimensional p.30; mpsw-cohomology-finite-dimensional p.23; etingof-ostrik-finite-tensor-categories p.10
Convention: the source says that the algebra `H^•(H, k)` is finitely generated and each `H^•(H, V)` a finitely generated module over it. For a Hopf algebra this is the same, since `H^•(H, k)` is graded commutative and so finite over finitely many classes of even degree. -/
def HasFiniteCohomology : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℕ)
    (χ : ∀ i, Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) (d i)),
    (∀ i, Even (d i)) ∧ ∀ V : ModuleCat.{u} H, Module.Finite k V → IsFiniteOverClasses χ V

end Published3
