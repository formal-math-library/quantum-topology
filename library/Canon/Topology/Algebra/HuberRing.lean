import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Defs

open Filter Topology

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

variable (A) in
class IsAdicRing : Prop where
  exists_isAdic : ∃ I : Ideal A, IsAdic I

namespace TopologicalRing

variable {A : Type u} [Ring A] [TopologicalSpace A]

/-- A subset `S` of a ring with a topology, commutative or not, is bounded if each neighbourhood
`U` of `0` contains all products `v * s` with `v` in some neighbourhood `V` of `0` and `s ∈ S`.

See more: scholze-weinstein-berkeley p.20
Convention: any ring with a topology may stand for the topological ring, as continuity of the operations plays no part in the condition; `V` multiplies from the left; neighbourhoods need not be open. -/
def IsBounded (S : Set A) : Prop :=
  ∀ U ∈ 𝓝 (0 : A), ∃ V ∈ 𝓝 (0 : A), ∀ v ∈ V, ∀ s ∈ S, v * s ∈ U

end TopologicalRing

def Subring.IsRingOfDefinition (A₀ : Subring A) : Prop :=
  IsOpen (A₀ : Set A) ∧ ∃ I : Ideal A₀, I.FG ∧ IsAdic I

variable (A) in
class IsHuberRing : Prop extends IsTopologicalRing A where
  exists_isRingOfDefinition : ∃ A₀ : Subring A, A₀.IsRingOfDefinition

def IsPseudoUniformizer (ϖ : A) : Prop :=
  IsUnit ϖ ∧ IsTopologicallyNilpotent ϖ

variable (A) in
/-- A Tate ring: a Huber ring that has a pseudo-uniformizer, a topologically nilpotent unit.
There is no base field in this notion; a Tate algebra over a field is `IsTateAlgebra`.

See more: scholze-weinstein-berkeley p.51
See more: scholze-weinstein-berkeley p.51
See more: bms-integral-padic-hodge p.26
See more: scholze-weinstein-berkeley p.20
See more: scholze-weinstein-berkeley p.51
Convention: the condition is stated for any ring with a topology, without a field `k` and its scalars; for a topological algebra over a nonarchimedean field `k` it is equivalent to the existence of a subring `R₀` whose multiples `a • R₀`, `a ≠ 0`, form a basis of neighbourhoods of `0`. -/
class IsTateRing : Prop extends IsHuberRing A where
  exists_isPseudoUniformizer : ∃ ϖ : A, IsPseudoUniformizer ϖ

variable (A) in
class IsAnalyticHuberRing : Prop extends IsHuberRing A where
  span_isTopologicallyNilpotent : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤

/-- An element is power-bounded if the set of all its powers, the zeroth included, is bounded. -/
def IsPowerBounded (x : A) : Prop :=
  TopologicalRing.IsBounded (Set.range (x ^ · : ℕ → A))

variable (A) in
/-- The set `A°` of the power-bounded elements of `A`. For a Huber ring, or any nonarchimedean
ring, it is a subring, see `powerBoundedSubring`.

See more: scholze-weinstein-berkeley p.21
See more: scholze-weinstein-berkeley p.22
Convention: any commutative ring with a topology may stand for the Huber ring `A`, as the condition on an element reads only multiplication and the neighbourhoods of `0`. -/
def powerBounded : Set A :=
  {x | IsPowerBounded x}

/-- A subring `A⁺` of `A` is a ring of integral elements if it is open, integrally closed in `A`
and made up of power-bounded elements.

See more: scholze-weinstein-berkeley p.22
Convention: any commutative ring with a topology may stand for the Huber ring `A`; the three conditions are the source's, and `HuberPair` asks besides that `A` be a Huber ring. -/
def Subring.IsRingOfIntegralElements (R : Subring A) : Prop :=
  IsOpen (R : Set A) ∧ IsIntegrallyClosedIn R A ∧ (R : Set A) ⊆ powerBounded A

variable (A) in
structure HuberPair where
  isHuberRing : IsHuberRing A
  plus : Subring A
  isRingOfIntegralElements : plus.IsRingOfIntegralElements

variable (A) in
class IsUniformHuberRing : Prop extends IsHuberRing A where
  isBounded_powerBounded : TopologicalRing.IsBounded (powerBounded A)
