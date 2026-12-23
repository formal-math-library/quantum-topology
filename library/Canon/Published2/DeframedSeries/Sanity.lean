/-
Tests for the deframing of series of chord diagrams.
-/
import Canon.ChordDiagram.Deframing.Sanity
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Published2.DeframedSeries

/-!
# Tests for the deframing of series of chord diagrams

* The map is a section of the projection of framed onto unframed series, and its image consists of
  the series whose terms are fixed by the deframing operator.
* On one circle it is a homomorphism of algebras.
* Examples: the diagram with two crossing chords, and a chord between two circles. Non-example: the
  diagram with one chord on a circle is not in the image.
* It is the map by which the framed Kontsevich integral is formed from the unframed one.
-/

namespace Published2.DeframedSeries.Sanity

open ChordDiagram Kontsevich
open scoped Manifold

variable (R : Type*) [CommRing R] {k : ℕ}

/-- Property. Forgetting the framing again gives back the series. -/
theorem toReduced_deframe (x : Completed R k) :
    Space.Completed.toReduced R k (deframe R k x) = x :=
  funext fun d => Subtype.ext (toReduced_unframedSection R (x d).1)

/-- Property. Going the other way applies the deframing operator to every term. -/
theorem deframe_toReduced (x : Space.Completed R k) (d : ℕ) :
    (deframe R k (Space.Completed.toReduced R k x) d : Space R k) =
      ChordDiagram.deframe R k (x d) :=
  unframedSection_toReduced R (x d).1

/-- Property. The image consists of the series whose terms the deframing operator fixes. -/
theorem mem_range_deframe_iff (x : Space.Completed R k) :
    x ∈ LinearMap.range (deframe R k) ↔
      ∀ d, ChordDiagram.deframe R k (x d) = (x d : Space R k) := by
  constructor
  · rintro ⟨y, rfl⟩ d
    rw [← deframe_toReduced, toReduced_deframe]
  · exact fun h => ⟨Space.Completed.toReduced R k x,
      funext fun d => Subtype.ext ((deframe_toReduced R x d).trans (h d))⟩

/-- Property. On one circle the unit goes to the unit. -/
theorem deframe_one : deframe R 1 1 = 1 := by
  funext d
  apply Subtype.ext
  change unframedSection R 1 ((1 : Completed R 1) d) = ((1 : Space.Completed R 1) d : Space R 1)
  rw [Completed.one_apply, Space.Completed.one_apply]
  split_ifs
  · exact unframedSection_one R
  · exact map_zero _

/-- Property. On one circle products go to products. -/
theorem deframe_mul (x y : Completed R 1) :
    deframe R 1 (x * y) = deframe R 1 x * deframe R 1 y := by
  have h : ∀ a b : ReducedSpace R 1,
      unframedSection R 1 (a * b) = unframedSection R 1 a * unframedSection R 1 b := fun a b => by
    obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
    obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
    rw [← Space.toReduced_mul, unframedSection_toReduced, unframedSection_toReduced,
      unframedSection_toReduced, ChordDiagram.deframe_mul]
  funext d
  apply Subtype.ext
  change unframedSection R 1 ((x * y) d) = ((deframe R 1 x * deframe R 1 y) d : Space R 1)
  rw [Completed.mul_apply, Space.Completed.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ => h _ _

/-- Example. A series whose term of degree two is the diagram `X` with two crossing chords goes to a
series whose term of degree two is `X - Θ ^ 2`. -/
theorem deframe_cross {x : Completed R 1}
    (hx : x.term 2 = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    (deframe R 1 x).term 2 = Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) -
      Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) :=
  (congrArg (unframedSection R 1) hx).trans (DeframingSanity.unframedSection_values R).2

/-- Example. On two circles a chord from one circle to the other is not replaced: a series whose
term of degree one is this diagram goes to a series with the same term of degree one. -/
theorem deframe_chordBetween {x : Completed R 2}
    (hx : x.term 1 = ReducedSpace.of R (OnCircles.mk ![[0], [0]] (by decide))) :
    (deframe R 2 x).term 1 = Space.of R (OnCircles.mk ![[0], [0]] (by decide)) :=
  (congrArg (unframedSection R 2) hx).trans <| (unframedSection_of R _).trans <|
    OnCircles.isolateSum_mk_of_selfLetters_eq_empty R _ (by decide)

/-- Non-example. A series whose term of degree one is the diagram `Θ` with one chord is not in the
image. -/
theorem not_mem_range_deframe [Nontrivial R] {x : Space.Completed R 1}
    (hx : x.term 1 = Space.of R (OnCircles.mk ![[0, 0]] (by decide))) :
    x ∉ LinearMap.range (deframe R 1) := by
  intro h
  have h1 := (mem_range_deframe_iff R x).1 h 1
  change ChordDiagram.deframe R 1 (x.term 1) = x.term 1 at h1
  rw [hx, DeframingSanity.deframe_theta] at h1
  exact Space.of_ne_zero R _ h1.symm

/-- Link. The framed Kontsevich integral of a knot `K` with self-linking number `w` is the
Kontsevich integral, taken as a series of framed diagrams by this map, times `exp (w Θ / 2)`. -/
theorem framedIntegral_eq (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    framedIntegral K w = deframe ℂ 1 (integral K) * framedIntegral.expTheta ((w 0 : ℂ) / 2) :=
  framedIntegral_eq_mul K w

/-- Link. For complex coefficients this is the lift used for the framed Kontsevich integral. -/
theorem deframe_eq_toFramed (x : Completed ℂ k) : deframe ℂ k x = framedIntegral.toFramed x :=
  rfl

end Published2.DeframedSeries.Sanity
