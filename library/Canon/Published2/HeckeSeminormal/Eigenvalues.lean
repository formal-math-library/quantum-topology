import Canon.Published2.HeckeSeminormal.Representation

/-!
# Eigenvalues of elements of the Hecke algebra of type A

A central element of the Hecke algebra, such as the full twist or the sum of the Murphy operators,
acts on every simple module as a scalar. So it has one eigenvalue for every Young diagram.

## Main definition

* `Published2.HeckeSeminormal.HasEigenvalues ht y m`: the element `y` acts on the simple module of
  every diagram `μ` as the scalar `m μ`.
-/

namespace Published2.HeckeSeminormal

open HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The element `y` of the Hecke algebra on `n` strands **has the eigenvalues** `m μ`: for every
Young diagram `μ` with `n` cells it acts on the simple module `V_μ` as the scalar `m μ`.

See more: aiston-morton-idempotents-hecke p.22
Convention: the source says `y e_μ = m_μ e_μ` for the idempotents `e_μ`, which is the same; `t` is a unit of a commutative ring for which all quantum integers `[1], [2], …` are units; there is no condition for diagrams that do not have `n` cells. -/
def HasEigenvalues (ht : Admissible t) {n : ℕ} (y : HeckeAlgebraB R ((t : R) - 1) t n)
    (m : YoungDiagram → R) : Prop :=
  ∀ μ, representation ht n μ y = algebraMap R _ (m μ)

end Published2.HeckeSeminormal
