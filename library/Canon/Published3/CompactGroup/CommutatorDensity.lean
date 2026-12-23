import Canon.RepresentationTheory.Lie.GKModule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RepresentationTheory.Character

/-!
# The law of a product of random commutators

Let `G` be a compact group and let `a₁, b₁, …, a_g, b_g` be independent random elements of `G`,
distributed by the normalised Haar measure. The product of the commutators `a_i b_i a_i⁻¹ b_i⁻¹` is
then distributed with the density `∑ χ(1) ^ (1 - 2 * g) χ`, the sum over the irreducible characters.

## Main definitions

* `Published3.irreducibleCharacters G`: the irreducible characters of `G`.
* `Published3.commutatorDensity μ g`: the series, as a square integrable function.
-/

namespace Published3

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- The **irreducible characters** of the topological group `G`: the traces of its irreducible
continuous finite-dimensional complex representations, as continuous functions on `G`.

See more: kirillov-jr-lie-groups-lie-algebras p.49 -/
def irreducibleCharacters : Set C(G, ℂ) :=
  {χ | ∃ σ : ContinuousIrrep G, ∀ x, χ x = σ.rep.character x}

/-- The density with respect to the normalised Haar measure `μ` of the law of a product of `g`
commutators of independent random elements of the compact group `G`: the square integrable function
`∑ χ(1) ^ (1 - 2 * g) χ`, where `χ` runs through the irreducible characters of `G`.

See more: pickrell-xia-ergodicity-mapping-class p.3
Convention: the source has a single commutator, `g = 1`; the value is `0` if the series does not converge. -/
noncomputable def commutatorDensity [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (g : ℕ) : Lp ℂ 2 μ :=
  ∑' χ : irreducibleCharacters G,
    (χ.1 1) ^ (1 - 2 * g : ℤ) • ContinuousMap.toLp (E := ℂ) 2 μ ℂ χ.1

end Published3
