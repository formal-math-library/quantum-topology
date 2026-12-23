import Canon.Published2.Paragroup.StringTrace
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Subalgebra

/-!
# Path models of towers of algebras

The basic construction, iterated, makes a tower of an inclusion of finite-dimensional C*-algebras
with a Markov trace. The algebras of this tower are isomorphic to the algebras of strings on the
Bratteli diagram of the inclusion. The isomorphisms can be chosen together, so that the inclusions,
the traces and the Jones projections of the tower become those of the string algebra. Such a choice
is a path model of the tower: a system of matrix units for all its algebras at once.

The algebras `A i i ⊆ A i (i + 1) ⊆ ⋯` in a row of a λ-lattice are a tower of this kind, whose graph
is the principal graph of the row.

## Main definition

* `Published2.Paragroup.PathModel Γ M τ e`: the path models, on the graph `Γ`, of a tower `M` with
  trace `τ` and Jones projections `e`.
-/

namespace Published2.Paragroup

variable {V : Type} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A **path model** of a tower `M 0 ⊆ M 1 ⊆ ⋯` with trace `τ` and Jones projections `e 1, e 2, …`,
where `e n` lies in `M (n + 1)`: for every `n`, an isomorphism of the algebra of the strings of
length `n` on a graph with `M n`. The isomorphisms extend one another, preserve the trace and carry
the Jones projections of the string algebra to those of the tower.

See more: jones-penneys-embedding-theorem-finite p.18
See more: jones-penneys-embedding-theorem-finite p.15
Convention: the algebras of the tower lie in one star-algebra, and `e 0` is not used; `e n` is an idempotent, the source's `E n` divided by the eigenvalue of the graph. -/
structure PathModel (Γ : StringGraph V) (M : ℕ → StarSubalgebra ℂ 𝔄) (τ : 𝔄 →ₗ[ℂ] ℂ)
    (e : ℕ → 𝔄) where
  /-- The isomorphisms. -/
  equiv : ∀ n, Γ.Level n ≃⋆ₐ[ℂ] M n
  /-- Each of them extends the one before. -/
  equiv_incl : ∀ n x, (equiv (n + 1) (Γ.incl n x) : 𝔄) = equiv n x
  /-- They preserve the trace. -/
  trace_equiv : ∀ n x, τ (equiv n x) = Γ.levelTrace n x
  /-- They carry Jones projections to Jones projections. -/
  equiv_jonesProj : ∀ n, (equiv (n + 2) (Γ.jonesProj n) : 𝔄) = e (n + 1)

end Published2.Paragroup
