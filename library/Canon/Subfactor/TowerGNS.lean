import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The GNS representation of a tower of algebras

For a tower of complex algebras with involutions and positive linear forms that agree along the
tower, the Gelfand–Naimark–Segal construction gives a Hilbert space on which all the algebras act,
with a cyclic vector whose vector state is the given form.  It is determined up to a unitary by
these properties, which are taken as its definition here.

## Main definition

* `Subfactor.IsTowerGNS j st f π Ω`: the representations `π` with the vector `Ω` are the GNS
  representation of the forms `f` on the tower `j` with the involutions `st`.
-/

open scoped InnerProductSpace

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The representations `π n` of the algebras `A n` of a tower, with the vector `Ω`, are the GNS
representation of the linear forms `f n`: the maps `st n` are involutions that make the algebras
`*`-algebras and the maps `j n` of the tower `*`-maps; the representations agree along the `j n`,
they take the `st n` to adjoints, the vector state of `Ω` is the form, and `Ω` is cyclic, that is
the vectors `π n a Ω` span a dense subspace.  A single algebra is the constant tower.

See more: banica-principles-operator-algebras p.159
Convention: for a tower of algebras (a single one: the constant tower), the union acting; separation and completion by their characterisation up to a unitary: cyclic, vector state the form; complex *-algebras (the source: C*-algebras); inner products linear in the second variable. -/
structure IsTowerGNS [CompleteSpace H] {A : ℕ → Type*} [∀ n, Ring (A n)]
    [∀ n, Algebra ℂ (A n)]
    (j : ∀ n, A n →ₐ[ℂ] A (n + 1)) (st : ∀ n, A n → A n) (f : ∀ n, A n →ₗ[ℂ] ℂ)
    (π : ∀ n, A n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : Prop where
  /-- The involutions are conjugate-linear. -/
  st_add_smul : ∀ n (c : ℂ) a b, st n (a + c • b) = st n a + (starRingEnd ℂ) c • st n b
  /-- The involutions reverse products. -/
  st_mul : ∀ n a b, st n (a * b) = st n b * st n a
  /-- The involutions square to the identity. -/
  st_st : ∀ n a, st n (st n a) = a
  /-- The maps of the tower respect the involutions. -/
  j_st : ∀ n a, j n (st n a) = st (n + 1) (j n a)
  /-- The representations agree along the tower. -/
  compat : ∀ n a, π (n + 1) (j n a) = π n a
  /-- The involutions go to adjoints. -/
  map_adjoint : ∀ n a, π n (st n a) = star (π n a)
  /-- The vector state of `Ω` is the form. -/
  inner_eq : ∀ n a, ⟪Ω, π n a Ω⟫_ℂ = f n a
  /-- The vector `Ω` is cyclic. -/
  cyclic : (Submodule.span ℂ {v : H | ∃ n a, v = π n a Ω}).topologicalClosure = ⊤

end Subfactor
