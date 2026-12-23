import Canon.RingTheory.Bialgebra.FilteredGraded

/-!
# Filtered algebras and filtered coalgebras

## Main definitions

* `Published5.IsFilteredAlgebra F`: the filtration `F` of an algebra, decreasing or increasing,
  makes it a filtered algebra.
* `Published5.IsFilteredCoalgebra F`: the filtration `F` of a coalgebra, decreasing or increasing,
  makes it a filtered coalgebra.
-/

universe u v

namespace Published5

/-- The `n`-th subspace of a filtration of either direction. -/
def step {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A] :
    VectorSpaceFiltration K A → ℕ → Submodule K A
  | .decreasing F => F
  | .increasing F => F

/-- A **filtered algebra**: the algebra `A` over the field `K` with a filtration `F`, either
`A = F 0 ⊇ F 1 ⊇ F 2 ⊇ …` or `F 0 ⊆ F 1 ⊆ F 2 ⊆ …`, compatible with the product: `1` lies in `F 0`,
and the product sends `F p × F q` into `F (p + q)`.

See more: cdm-vassiliev-book p.477 -/
class IsFilteredAlgebra {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    (F : VectorSpaceFiltration K A) : Prop where
  /-- The unit lies in `F 0`. -/
  one_mem : (1 : A) ∈ step F 0
  /-- The product sends `F p × F q` into `F (p + q)`. -/
  mul_le : ∀ p q, step F p * step F q ≤ step F (p + q)

/-- A **filtered coalgebra**: the coalgebra `A` over the field `K` with a filtration `F`, either
`A = F 0 ⊇ F 1 ⊇ F 2 ⊇ …` or `F 0 ⊆ F 1 ⊆ F 2 ⊆ …`, compatible with the coproduct, which sends `F n`
into the sum of the `F p ⊗ F q` with `p + q = n`.

See more: cdm-vassiliev-book p.477 -/
class IsFilteredCoalgebra {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A]
    [Coalgebra K A] (F : VectorSpaceFiltration K A) : Prop where
  /-- The coproduct sends `F n` into `∑_{p+q=n} F p ⊗ F q`. -/
  comul_mem : ∀ n, ∀ a ∈ step F n,
    Coalgebra.comul (R := K) a ∈ Submodule.tensorAntidiagonal (step F) n

end Published5
