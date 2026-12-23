import Canon.Lemmas.Tangle.ChainIsotopy
import Canon.Published3.Tangle.CurlTangle
import Canon.Tangle.Elementary

/-!
# Tests for the strand with a curl

The diagram of the curl has exactly one crossing, of the sign prescribed, and the first Reidemeister
move of that sign makes it out of a strand without crossings.  So the curl is isotopic to a strand
without crossings, but its diagram is not.
-/

namespace Published3.CurlTangleSanity

open Set TangleB

/-- The strand goes up from one end point on the bottom line to one on the top line. -/
theorem curlTangle_ends (positive : Bool) (i : Fin 1) :
    (curlTangle positive).arc i 0 = (2, 0, 0) ∧
      (curlTangle positive).arc i 1 = (2, 0, (curlTangle positive).height) :=
  ⟨curlArc_zero true positive, curlArc_one true positive⟩

/-- The projection is generic, so that it is a diagram of the tangle. -/
theorem hasGenericProjection_curlTangle (positive : Bool) :
    (curlTangle positive).HasGenericProjection :=
  TangleB.hasGenericProjection_curlTangle true positive

/-- The diagram has exactly one crossing. -/
theorem encard_crossings_curlTangle (positive : Bool) :
    (curlTangle positive).crossings.encard = 1 := by
  rw [curlTangle, crossings_curlTangle_true]
  exact encard_singleton _

/-- The crossing is positive exactly when it should be. -/
theorem isPositiveCrossing_curlTangle (positive : Bool) :
    ∀ c ∈ (curlTangle positive).crossings,
      (curlTangle positive).IsPositiveCrossing c ↔ positive = true := by
  rw [curlTangle, crossings_curlTangle_true]
  rintro c rfl
  exact TangleB.isPositiveCrossing_curlTangle positive

/-- **The first Reidemeister move** puts the curl in place of a strand without crossings. -/
theorem exists_isCurlMove_curlTangle (positive : Bool) :
    ∃ T : TangleB 1 0, T.crossings = ∅ ∧ T.IsCurlMove positive (curlTangle positive) := by
  refine ⟨TangleB.curlTangle false positive, crossings_curlTangle_false positive,
    Or.inl ⟨(1 / 2, 127 / 864), (5 / 2, 737 / 864),
      ⟨rfl, rfl, TangleB.hasGenericProjection_curlTangle _ _,
        TangleB.hasGenericProjection_curlTangle _ _, curl_rect_subset_strip, ⟨_, curl_cross_mem⟩,
        curl_carrier_diff _ _ _⟩,
      curlStrand false positive, curlStrand true positive, curlStrand_isStrandIn _ _,
      curlStrand_isStrandIn _ _, curlStrand_zero _ _ _, curlStrand_one _ _ _,
      curl_carrier_band _ _, curl_carrier_band _ _, ?_, (5 / 4, 1 / 2), ?_,
      TangleB.isPositiveCrossing_curlTangle positive⟩⟩
  · rw [crossings_curlTangle_false]
    exact empty_disjoint _
  · rw [curlTangle, crossings_curlTangle_true]
    exact inter_eq_left.2 (singleton_subset_iff.2 curl_cross_mem_rect)

/-- The curl can be pulled straight: a tangle without crossings is isotopic, with its end points
fixed, to a tangle with the image of the curl. -/
theorem exists_fixedEndIsotopic_curlTangle (positive : Bool) :
    ∃ T T' : TangleB 1 0, T.crossings = ∅ ∧ T'.carrier = (curlTangle positive).carrier ∧
      T.FixedEndIsotopic T' := by
  obtain ⟨T, hT, h⟩ := exists_isCurlMove_curlTangle positive
  cases positive
  · obtain ⟨-, -, T', hc, hi⟩ := exists_fixedEndIsotopic_of_step (Or.inr (Or.inl h))
    exact ⟨T, T', hT, hc, hi⟩
  · obtain ⟨-, -, T', hc, hi⟩ := exists_fixedEndIsotopic_of_step (Or.inr (Or.inr (Or.inl h)))
    exact ⟨T, T', hT, hc, hi⟩

end Published3.CurlTangleSanity
