/-
The edges of the square cut by a diagonal, by the other diagonal and by a curved arc.
-/
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# Edges of the cut squares

The unit square without its corners is cut into two ideal triangles by the diagonal `u = v`
(`square`), by the other diagonal `u + v = 1` (`squareFlip`) and by the arc `v (2 - u) = u`
(`squareCurved`).  The three triangulations have the same four boundary edges, the sides of the
square, and their edge `0` is an interior edge.  No homeomorphism of the square without its
corners carries the bottom side onto the diagonal `u + v = 1` while it maps the left side and
the top side onto themselves.
-/

open Topology

namespace Surface

namespace IdealTriangulation

/-- The diagonal of the cut square is not a boundary edge: it is a side of both faces. -/
theorem square_not_isBoundaryEdge_zero : ¬ square.IsBoundaryEdge 0 := by
  rintro ⟨p, -, hp⟩
  have h0 : ((0 : Fin 2), (2 : Fin 3)) = p := hp (0, 2) rfl
  have h1 : ((1 : Fin 2), (0 : Fin 3)) = p := hp (1, 0) rfl
  exact absurd (h0.trans h1.symm) (by decide)

/-- The four sides of the square are edges of the square cut by either diagonal, with the same
labels. -/
theorem squareFlip_edgeSet_of_ne {e : Fin 5} (he : e ≠ 0) :
    squareFlip.edgeSet e = square.edgeSet e := by
  rw [squareFlip_edgeSet, square_edgeSet]
  fin_cases e
  · exact absurd rfl he
  all_goals rfl

/-- The four sides of the square are edges of the square cut by the curved arc, with the same
labels as in the square cut by the diagonal. -/
theorem squareCurved_edgeSet_of_ne {e : Fin 5} (he : e ≠ 0) :
    squareCurved.edgeSet e = square.edgeSet e := by
  have h1 : squareCurved.edgeSet e = squareSlide 1 '' square.edgeSet e := congr_edgeSet _ _ _
  have hkey : ∀ q : (squareCornersᶜ : Set (unitInterval × unitInterval)),
      squareEdgeCond e ((squareSlide 1 q : unitInterval × unitInterval).1 : ℝ)
          ((squareSlide 1 q : unitInterval × unitInterval).2 : ℝ) ↔
        squareEdgeCond e ((q : unitInterval × unitInterval).1 : ℝ)
          ((q : unitInterval × unitInterval).2 : ℝ) := by
    intro q
    have hv : ((squareSlide 1 q : unitInterval × unitInterval).2 : ℝ) =
        slide 1 ((q : unitInterval × unitInterval).2 : ℝ) := by
      rw [(squareSlide_coords 1 q).2]
      rfl
    have hu : ((squareSlide 1 q : unitInterval × unitInterval).1 : ℝ) =
        ((q : unitInterval × unitInterval).1 : ℝ) := (squareSlide_coords 1 q).1
    rw [hu, hv]
    fin_cases e
    · exact absurd rfl he
    · exact slide_eq_zero_iff zero_le_one (q : unitInterval × unitInterval).2.2
    · exact Iff.rfl
    · exact slide_eq_one_iff zero_le_one (q : unitInterval × unitInterval).2.2
    · exact Iff.rfl
  rw [h1, square_edgeSet]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hkey q).2 hq
  · intro hp
    refine ⟨(squareSlide 1).symm p, ?_, (squareSlide 1).apply_symm_apply p⟩
    have := hkey ((squareSlide 1).symm p)
    rw [(squareSlide 1).apply_symm_apply] at this
    exact this.1 hp

/-- The curved arc is not the diagonal: the centre of the square lies on the diagonal only. -/
theorem squareCurved_edgeSet_zero_ne : squareCurved.edgeSet 0 ≠ square.edgeSet 0 := by
  intro h
  have hI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have hc : ((⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩) : unitInterval × unitInterval) ∈ squareCornersᶜ := by
    rintro ⟨h1 | h1, -⟩
    · change (1 / 2 : ℝ) = 0 at h1
      norm_num at h1
    · change (1 / 2 : ℝ) = 1 at h1
      norm_num at h1
  have hm : (⟨(⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩), hc⟩ :
      (squareCornersᶜ : Set (unitInterval × unitInterval))) ∈ square.edgeSet 0 := by
    rw [square_edgeSet]
    change (1 / 2 : ℝ) = 1 / 2
    rfl
  rw [← h, squareCurved_edgeSet_zero] at hm
  have hm' : (1 / 2 : ℝ) * (2 - 1 / 2) = 1 / 2 := hm
  norm_num at hm'

/-- No homeomorphism of the square without its corners carries the bottom side onto the diagonal
`u + v = 1` and maps the left side and the top side onto themselves: the image of a path from
the left side to the top side that avoids the bottom would cross that diagonal. -/
theorem not_exists_homeomorph_square_bottom_diagonal :
    ¬ ∃ h : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
        (squareCornersᶜ : Set (unitInterval × unitInterval)),
      h '' square.edgeSet 1 = squareFlip.edgeSet 0 ∧ h '' square.edgeSet 4 = square.edgeSet 4 ∧
        h '' square.edgeSet 3 = square.edgeSet 3 := by
  rintro ⟨h, he1, he4, he3⟩
  -- a path from the left side to the top which avoids the bottom
  have hmem : ∀ t : unitInterval, ((t : ℝ) / 2 ∈ unitInterval) ∧
      ((1 + (t : ℝ)) / 2 ∈ unitInterval) := by
    intro t
    obtain ⟨h0, h1⟩ := t.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hnc : ∀ t : unitInterval,
      ((⟨(t : ℝ) / 2, (hmem t).1⟩, ⟨(1 + (t : ℝ)) / 2, (hmem t).2⟩) :
        unitInterval × unitInterval) ∈ squareCornersᶜ := by
    intro t
    obtain ⟨h0, h1⟩ := t.2
    rintro ⟨h3 | h3, h4 | h4⟩
    · change (1 + (t : ℝ)) / 2 = 0 at h4
      linarith
    · change (t : ℝ) / 2 = 0 at h3
      change (1 + (t : ℝ)) / 2 = 1 at h4
      linarith
    · change (1 + (t : ℝ)) / 2 = 0 at h4
      linarith
    · change (t : ℝ) / 2 = 1 at h3
      linarith
  let γ : unitInterval → (squareCornersᶜ : Set (unitInterval × unitInterval)) := fun t =>
    ⟨(⟨(t : ℝ) / 2, (hmem t).1⟩, ⟨(1 + (t : ℝ)) / 2, (hmem t).2⟩), hnc t⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
  let φ : (squareCornersᶜ : Set (unitInterval × unitInterval)) → ℝ := fun p =>
    ((p : unitInterval × unitInterval).1 : ℝ) + ((p : unitInterval × unitInterval).2 : ℝ) - 1
  have hφ : Continuous φ := by
    fun_prop
  have hcont : Continuous fun t => φ (h (γ t)) := hφ.comp (h.continuous.comp hγ)
  -- the start lies on the left side, the end on the top
  have h0 : φ (h (γ 0)) < 0 := by
    have hm : h (γ 0) ∈ square.edgeSet 4 := by
      rw [← he4]
      refine Set.mem_image_of_mem h ?_
      rw [square_edgeSet]
      change ((0 : unitInterval) : ℝ) / 2 = 0
      simp
    rw [square_edgeSet] at hm
    have hu : (((h (γ 0)) : unitInterval × unitInterval).1 : ℝ) = 0 := hm
    have hv1 := ((h (γ 0)) : unitInterval × unitInterval).2.2.2
    have hne : (((h (γ 0)) : unitInterval × unitInterval).2 : ℝ) ≠ 1 := fun h1 =>
      (h (γ 0)).2 ⟨Or.inl hu, Or.inr h1⟩
    change (((h (γ 0)) : unitInterval × unitInterval).1 : ℝ) +
      (((h (γ 0)) : unitInterval × unitInterval).2 : ℝ) - 1 < 0
    rw [hu]
    have := lt_of_le_of_ne hv1 hne
    linarith
  have h1 : 0 < φ (h (γ 1)) := by
    have hm : h (γ 1) ∈ square.edgeSet 3 := by
      rw [← he3]
      refine Set.mem_image_of_mem h ?_
      rw [square_edgeSet]
      change (1 + ((1 : unitInterval) : ℝ)) / 2 = 1
      simp
    rw [square_edgeSet] at hm
    have hv : (((h (γ 1)) : unitInterval × unitInterval).2 : ℝ) = 1 := hm
    have hu0 := ((h (γ 1)) : unitInterval × unitInterval).1.2.1
    have hne : (((h (γ 1)) : unitInterval × unitInterval).1 : ℝ) ≠ 0 := fun h1 =>
      (h (γ 1)).2 ⟨Or.inl h1, Or.inr hv⟩
    change 0 < (((h (γ 1)) : unitInterval × unitInterval).1 : ℝ) +
      (((h (γ 1)) : unitInterval × unitInterval).2 : ℝ) - 1
    rw [hv]
    have := lt_of_le_of_ne hu0 (Ne.symm hne)
    linarith
  -- in between the path meets the diagonal `u + v = 1`
  obtain ⟨t, ht⟩ : ∃ t, φ (h (γ t)) = 0 :=
    intermediate_value_univ 0 1 hcont ⟨h0.le, h1.le⟩
  have hm : h (γ t) ∈ squareFlip.edgeSet 0 := by
    rw [squareFlip_edgeSet]
    change (((h (γ t)) : unitInterval × unitInterval).1 : ℝ) +
      (((h (γ t)) : unitInterval × unitInterval).2 : ℝ) = 1
    have : (((h (γ t)) : unitInterval × unitInterval).1 : ℝ) +
      (((h (γ t)) : unitInterval × unitInterval).2 : ℝ) - 1 = 0 := ht
    linarith
  rw [← he1] at hm
  obtain ⟨q, hq, hqe⟩ := hm
  rw [h.injective hqe, square_edgeSet] at hq
  have hq' : (1 + (t : ℝ)) / 2 = 0 := hq
  have := t.2.1
  linarith

end IdealTriangulation

end Surface
