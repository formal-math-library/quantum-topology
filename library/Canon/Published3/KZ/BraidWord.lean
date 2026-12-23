import Canon.KZ.Monodromy
import Canon.Published3.ChordDiagram.StrandGroup
import Canon.Published3.KZ.BraidIntegral
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Kontsevich integral of a braid word

The generator `σ i` of the braid group on `n` strands is the half turn of two neighbouring ones
among the points `0, 1, …, n - 1` of the plane. Its Kontsevich integral, together with the
transposition of the two strands, is its value under the monodromy representation of the formal
Knizhnik–Zamolodchikov equation. The values of the letters of a braid word multiply to the value of
the word.

## Main definitions

* `Published3.generatorIntegral i`: the Kontsevich integral of `σ i`.
* `Published3.generatorMonodromy i`: the value of `σ i` under the monodromy representation.
* `Published3.braidWordIntegral w`: the Kontsevich integral of the braid word `w`.
-/

namespace Published3

open StrandChord SemidirectProduct

variable {n : ℕ}

/-- The Kontsevich integral of a braid is invertible. -/
theorem isUnit_braidIntegral (c : ℝ → Fin n → ℂ) : IsUnit (braidIntegral c) := by
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  rw [GradedCompletion.component_apply, braidIntegral, PowerSeries.coeff_mk]
  simp [KZ.iteratedIntegral, pairingDiagram]

/-- The **Kontsevich integral of the braid generator `σ i`** on `n` strands, for `i = 0, …, n - 2`:
that of the path on which the points `i` and `i + 1` of the configuration `0, 1, …, n - 1` change
places by a counterclockwise half turn about their midpoint and the other points stay. It is an
invertible series of chord diagrams on the strands.

See more: cdm-vassiliev-book p.236
See more: cdm-vassiliev-book p.279
Convention: strands are numbered from 0 by the places of the points at the start of the path, which is the lower end of the braid; the points lie on the real line at the distance 1 from each other. -/
noncomputable def generatorIntegral (i : Fin (n - 1)) : (CompletedChordAlgebra ℂ (Fin n))ˣ :=
  (isUnit_braidIntegral (KZ.halfTurn i)).unit

/-- The **value of the braid generator `σ i` under the monodromy representation** of the formal
Knizhnik–Zamolodchikov equation: the transposition `s` of the strands `i` and `i + 1`, put on top of
the Kontsevich integral of the half turn of these two strands. As a pair it is `(s(D), s)`, where
`D` is this integral and `s(D)` is `D` with its strands renumbered by their upper ends.

See more: cdm-vassiliev-book p.316
See more: le-murakami-universal-vk p.23
See more: cdm-vassiliev-book p.279
Convention: the base point is the configuration `0, 1, …, n - 1`, where the source takes points that are infinitely far apart, which conjugates the representation; in a product of braids the left factor is on top. -/
noncomputable def generatorMonodromy (i : Fin (n - 1)) : StrandGroup ℂ (Fin n) :=
  inr (Braid.BraidGroup.adjSwap n i) * inl (generatorIntegral i)

/-- The **Kontsevich integral of a braid word** `w` on `n` strands, a series of chord diagrams on
the strands. A letter `(i, true)` of the word is the generator `σ i` and a letter `(i, false)` is
its inverse, and the first letter is on top. The integrals of the letters are multiplied, each with
its strands renumbered by the permutation of the letters above it.

See more: cdm-vassiliev-book p.236
See more: le-murakami-universal-vk p.23
See more: cdm-vassiliev-book p.279
Convention: strands are numbered from 0 by their upper ends; the ends of the braid are the points `0, 1, …, n - 1` of the real line. -/
noncomputable def braidWordIntegral (w : List (Fin (n - 1) × Bool)) :
    CompletedChordAlgebra ℂ (Fin n) :=
  (FreeGroup.lift generatorMonodromy (FreeGroup.mk w)).left.val

end Published3
