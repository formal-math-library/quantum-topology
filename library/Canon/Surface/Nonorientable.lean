/-
Closed non-orientable surfaces of a given genus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Basic

/-!
# Closed non-orientable surfaces

The closed non-orientable surface with `g ≥ 1` crosscaps is the `2g`-gon with its sides glued
in pairs by the word `a₁ a₁ a₂ a₂ ⋯ a_g a_g`: for `g = 1` it is the projective plane, for
`g = 2` the Klein bottle.

## Main definitions

* `Surface.CrosscapRel g`: the identification of two consecutive arcs of the boundary circle
  of the disc, in the same direction.
* `Surface.IsNonorientableOfGenus S g`: the space `S` is the closed non-orientable surface
  with `g` crosscaps.
-/

open Real

namespace Surface

/-- The boundary circle of the closed unit disc is cut into `2g` arcs of equal length, and the
point in proportion `s` along the arc `2j` is related to the point in proportion `s` along the
arc `2j + 1`. -/
def CrosscapRel (g : ℕ) (z w : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ (j : Fin g) (s : ℝ), s ∈ Set.Icc 0 1 ∧
    (z : ℂ) = Circle.exp (π * (2 * (j : ℕ) + s) / g) ∧
    (w : ℂ) = Circle.exp (π * (2 * (j : ℕ) + 1 + s) / g)

/-- The topological space `S` is the closed non-orientable surface of genus `g`, with `g ≥ 1`
crosscaps, the connected sum of `g` projective planes: it is the quotient of the closed disc,
regarded as a `2g`-gon, by the identification of its sides along the word
`a₁ a₁ a₂ a₂ ⋯ a_g a_g`, the two copies of each letter running in the same direction around
the boundary.

See more: standard textbooks
Convention: the surface is given up to homeomorphism by its polygon model; the genus of a non-orientable surface is its number of crosscaps and is at least 1, so no space has genus 0 in this sense. -/
def IsNonorientableOfGenus (S : Type*) [TopologicalSpace S] (g : ℕ) : Prop :=
  0 < g ∧ ∃ f : Metric.closedBall (0 : ℂ) 1 → S, Topology.IsQuotientMap f ∧
    ∀ z w, f z = f w ↔ Relation.EqvGen (CrosscapRel g) z w

end Surface
