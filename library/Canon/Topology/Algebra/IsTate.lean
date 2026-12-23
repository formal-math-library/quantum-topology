/-
Tate algebras over a complete nonarchimedean field.
-/
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Tate algebras over a complete nonarchimedean field

Let `k` be a complete nonarchimedean field.  A topological `k`-algebra `R` is a *Tate
`k`-algebra* when it has a subring `R₀`, a *ring of definition*, whose multiples `a R₀` by the
non-zero elements `a` of `k` form a basis of open neighbourhoods of `0`.  The field `k` itself,
with `R₀` its ring of integers, and the algebra `k⟨T⟩` of restricted power series, with `R₀` the
series with integral coefficients, are Tate `k`-algebras.

## Main definitions

* `Algebra.IsTate k R`: the topological `k`-algebra `R` is a Tate `k`-algebra.
-/

open Topology Pointwise

/-- The commutative topological algebra `R` over the complete nonarchimedean field `k` is a
*Tate `k`-algebra*: `R` is a topological ring, the scalar multiplication `k × R → R` is
continuous, and some subring `R₀` of `R`, a ring of definition, is such that the sets `a R₀`,
where `a` runs over the group `kˣ` of non-zero elements of `k`, are open and form a basis of
neighbourhoods of `0` in `R`.

Only the existence of the subring `R₀` is asked: it is not part of the structure.  The norm of
`k` enters through the topology of `k` alone.

See more: scholze-perfectoid-spaces p.8
Convention: the complete nonarchimedean field `k` is a complete nontrivially normed field with an ultrametric distance, Mathlib's form; `R` is commutative; a topological `k`-algebra is a topological ring with continuous scalar multiplication. -/
structure Algebra.IsTate (k : Type*) [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] (R : Type*) [CommRing R] [TopologicalSpace R] [Algebra k R] : Prop where
  /-- The ring `R` is a topological ring. -/
  isTopologicalRing : IsTopologicalRing R
  /-- The scalar multiplication `k × R → R` is continuous. -/
  continuousSMul : ContinuousSMul k R
  /-- A ring of definition: a subring `R₀` whose multiples `a R₀`, `a ∈ kˣ`, are open and form
  a basis of neighbourhoods of `0`. -/
  exists_subring : ∃ R₀ : Subring R, (∀ a : kˣ, IsOpen ((a : k) • (R₀ : Set R))) ∧
    (𝓝 (0 : R)).HasBasis (fun _ : kˣ => True) fun a => (a : k) • (R₀ : Set R)
