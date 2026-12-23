/-
The projection from framed to unframed chord diagrams.
-/
import Canon.ChordDiagram.CompletedSpace

/-!
# From framed to unframed chord diagrams

The space of unframed chord diagrams on `k` circles is the quotient of the space of framed chord
diagrams by the diagrams with an isolated chord. The projection respects the number of chords, so
it applies to series of chord diagrams term by term. It takes the Kontsevich integral of a framed
link to that of the link.

## Main definitions

* `Published2.ChordSeries.unframe R k`: the projection of the space of framed chord diagrams onto
  the space of unframed ones.
* `Published2.ChordSeries.unframeSeries R k`: the projection of series.
-/

noncomputable section

namespace Published2.ChordSeries

open ChordDiagram

variable (R : Type*) [CommRing R] (k : ℕ)

/-- The **projection** of the space of framed chord diagrams on `k` circles onto the space of
unframed ones: it divides by the one-term relations, that is by the diagrams with an isolated
chord.

See more: cdm-vassiliev-book p.105
See more: cdm-vassiliev-book p.109
See more: bar-natan-vassiliev-invariants p.23
Convention: chord diagrams of all orders together, on `k` numbered oriented circles, with coefficients in any commutative ring; the sources have one circle. -/
def unframe : Space R k →ₗ[R] ReducedSpace R k :=
  Submodule.factor (le_sup_left : fourTerm R k ≤ fourTerm R k ⊔ oneTerm R k)

private theorem unframe_mem (d : ℕ) (x : Space R k) (hx : x ∈ Space.degree R k d) :
    unframe R k x ∈ ReducedSpace.degree R k d := by
  suffices h : Space.degree R k d ≤ (ReducedSpace.degree R k d).comap (unframe R k) from h hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, hD, rfl⟩
  exact Submodule.subset_span ⟨D, hD, rfl⟩

/-- The **projection of series** of framed chord diagrams on `k` circles onto series of unframed
ones: each term is taken modulo the one-term relations.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.109
Convention: coefficients in any commutative ring; the sources take the complex numbers. -/
def unframeSeries : Space.Completed R k →ₗ[R] Completed R k :=
  LinearMap.pi fun d => (unframe R k).restrict (unframe_mem R k d) ∘ₗ LinearMap.proj d

end Published2.ChordSeries

end
