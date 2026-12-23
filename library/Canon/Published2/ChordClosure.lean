import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.Links2.ChordClosure.FourTerm

/-!
# Closing chord diagrams on strands to chord diagrams on circles

Join oriented strands end to end into oriented circles; a circle may run through a strand against
its orientation.  A chord diagram on the strands becomes a chord diagram on the circles, with the
sign `-1` for each end of a chord on a strand that is run through backwards.  Four-term relations go
to four-term relations, so that this is a linear map from the algebra of chord diagrams on strands
to the space of chord diagrams on circles.  It keeps the number of chords and extends to formal
series.

## Main definitions

* `Published2.ClosingPattern ι k`: a way to join the strands `ι` into `k` circles.
* `Published2.ClosingPattern.close P D`: the chord diagram `D` closed up.
* `Published2.ClosingPattern.closure R P`: the closing map.
* `Published2.ClosingPattern.closureSeries R P`: the closing map for formal series.
-/

namespace Published2

open StrandChord ChordDiagram ChordClosure

/-- A way to join the strands `ι` end to end into `k` oriented circles: for every circle the list of
the strands through which it runs, in their order around the circle, with the entry `(s, true)` for
the strand `s` run through upwards, along its orientation, and `(s, false)` for the strand `s` run
through downwards.  Every strand is run through exactly once; a circle without strand is allowed.

See more: le-murakami-universal-vk p.23 -/
structure ClosingPattern (ι : Type*) [DecidableEq ι] (k : ℕ) where
  /-- The strands along each circle, with their directions. -/
  walk : Fin k → List (ι × Bool)
  /-- Every strand is run through exactly once. -/
  sum_count : ∀ s, ∑ c, ((walk c).map Prod.fst).count s = 1

namespace ClosingPattern

variable {ι : Type*} [DecidableEq ι] {k : ℕ} (P : ClosingPattern ι k)

/-- The chord diagram on `k` circles obtained from the chord diagram `D` on strands by joining the
strands into circles: the ends of the chords are met along each circle strand by strand, from the
bottom to the top on a strand run through upwards and from the top to the bottom on a strand run
through downwards.

See more: le-murakami-universal-vk p.23 -/
def close (D : Diagram ι) : OnCircles k :=
  .mk (word D P.walk) (isCode_word P.sum_count D)

/-- Closing up keeps the number of chords. -/
theorem order_close (D : Diagram ι) : (P.close D).order = D.degree :=
  order_word P.sum_count D

variable (R : Type*) [CommRing R]

/-- The **closing map** from the algebra of chord diagrams on strands to the space of chord diagrams
on circles, both modulo the four-term relations: the class of a diagram goes to the class of the
closed diagram, with the sign `-1` for each end of a chord on a strand run through downwards.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.4
Convention: the source closes strands that are all run through along their orientations, by a permutation; a strand run through backwards is reversed first, with the sign of the source's operation `S`. -/
noncomputable def closure : ChordAlgebra R ι →ₗ[R] Space R k :=
  ChordAlgebra.liftLinear R (fun D =>
    (-1 : ℤ) ^ ((Raw.points D.chords).filter fun x => ∃ c, (x.1, false) ∈ P.walk c).card •
      Space.of R (P.close D)) fun T hT => by
    obtain ⟨f, hf⟩ := exists_linearMap R P.sum_count
    have h := congrArg f (ChordAlgebra.of_isFourTermQuad R hT)
    rwa [map_add, map_add, hf, hf, hf, hf] at h

theorem closure_of (D : Diagram ι) : P.closure R (ChordAlgebra.of R ι D) =
    (-1 : ℤ) ^ ((Raw.points D.chords).filter fun x => ∃ c, (x.1, false) ∈ P.walk c).card •
      Space.of R (P.close D) :=
  ChordAlgebra.liftLinear_of R _ _ D

/-- The closing map keeps the number of chords. -/
theorem closure_mem_degree {d : ℕ} {x : ChordAlgebra R ι} (hx : x ∈ ChordAlgebra.degreePart R ι d) :
    P.closure R x ∈ Space.degree R k d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, rfl, rfl⟩
    rw [closure_of, ← P.order_close]
    exact zsmul_mem (Space.of_mem_degree R _) _
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The closing map for formal series of chord diagrams, applied in each degree.

See more: le-murakami-universal-vk p.23 -/
noncomputable def closureSeries : CompletedChordAlgebra R ι →ₗ[R] Space.Completed R k :=
  LinearMap.pi fun d => (P.closure R ∘ₗ GradedCompletion.component _ d).codRestrict
    (Space.degree R k d) fun x => P.closure_mem_degree R (GradedCompletion.component_mem d x)

end ClosingPattern

end Published2
