/-
Tests of the open stars in the barycentric subdivision.
-/
import Canon.Published2.BarycentricSubdivision.Coordinate.Sanity
import Canon.Published2.BarycentricSubdivision.Realization.Sanity
import Canon.Published2.BarycentricSubdivision.Star
import Canon.Published2.OpenStar.Sanity

/-!
# Tests of the open stars in the barycentric subdivision

A point lies in the star of a face exactly when its coordinates on the face exceed all others.  The
stars cover the polyhedron, and those of two faces meet only if one face contains the other.  They
are the open stars of the vertices of the subdivision, carried to the polyhedron of the complex.
-/

namespace Published2.BarycentricSubdivision.StarSanity

open CoordinateSanity

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {x : V →₀ ℝ} {s t : Finset V}

/-- Property. The star is the union of the interiors of the simplices of the subdivision that have
the barycentre of the face as a corner: a point lies in it if and only if it is a combination, with
positive weights, of the corners of such a simplex. -/
theorem mem_openStar_iff_exists :
    x ∈ openStar K s ↔ ∃ c, IsCoordinates K x c ∧ s ∈ c.support := by
  rw [openStar, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_cases hc : ∃ c, IsCoordinates K x c
    · obtain ⟨c, hc⟩ := hc
      rw [coordinate_eq hc] at h
      exact ⟨c, hc, Finsupp.mem_support_iff.2 h.ne'⟩
    · rw [coordinate, dif_neg hc] at h
      exact absurd h (lt_irrefl 0)
  · rintro ⟨c, hc, hs⟩
    rw [coordinate_eq hc]
    exact lt_of_le_of_ne (hc.nonneg s) (Finsupp.mem_support_iff.1 hs).symm

/-- Link. The star is the open star of the face, as a vertex of the complex that is the subdivision,
carried to the polyhedron of `K`. -/
theorem openStar_eq_image [DecidableEq V] : openStar K s =
    ofSubdivision '' OpenStar.openStar (DefectTQFT.barycentricSubdivision K).realization
      {Finsupp.single s 1} := by
  ext x
  have h (c : Finset V →₀ ℝ) := OpenStar.Sanity.mem_openStar_realization_iff
    (DefectTQFT.barycentricSubdivision K) {s} c
  simp only [Finset.image_singleton, Finset.mem_singleton, forall_eq] at h
  simp only [mem_openStar_iff_exists, Set.mem_image, h]
  constructor
  · rintro ⟨c, hc, hs⟩
    have hx := RealizationSanity.ofSubdivision_toSubdivision (exists_isCoordinates_iff.1 ⟨c, hc⟩)
    rw [RealizationSanity.toSubdivision_eq hc] at hx
    exact ⟨c, ⟨hx.1, lt_of_le_of_ne (hc.nonneg s) (Finsupp.mem_support_iff.1 hs).symm⟩, hx.2⟩
  · rintro ⟨c, ⟨hc, hs⟩, rfl⟩
    exact ⟨c, RealizationSanity.isCoordinates_ofSubdivision hc, Finsupp.mem_support_iff.2 hs.ne'⟩

/-- Property. A point of the polyhedron lies in the star of a face if and only if each of its
coordinates on the face is greater than each one off the face. -/
theorem mem_openStar_iff_lt [DecidableEq V] (hs : s.Nonempty) :
    x ∈ openStar K s ↔ x ∈ K.realization.space ∧ (∀ v ∈ s, 0 < x v) ∧
      ∀ v ∈ s, ∀ w ∉ s, x w < x v := by
  by_cases hx : x ∈ K.realization.space
  swap
  · rw [openStar, Set.mem_ofPred_eq, coordinate_of_notMem hx]
    simp [hx]
  obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 hx
  have h0 := apply_nonneg hc
  have : Nonempty s := hs.to_subtype
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [openStar, Set.mem_ofPred_eq, coordinate_eq_iInf_sub_iSup hx hs, mul_pos_iff_of_pos_left hcard,
    lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, and_iff_right hx]
  have hS : 0 ≤ ⨆ w : {w // w ∉ s}, x w := Real.iSup_nonneg fun w => h0 w
  constructor
  · intro h
    have hI : ∀ v ∈ s, (⨆ w : {w // w ∉ s}, x w) < x v := fun v hv =>
      h.trans_le (ciInf_le (Set.finite_range _).bddBelow (⟨v, hv⟩ : s))
    refine ⟨fun v hv => hS.trans_lt (hI v hv), fun v hv w hw => lt_of_le_of_lt ?_ (hI v hv)⟩
    refine le_ciSup (f := fun w : {w // w ∉ s} => x w) ?_ ⟨w, hw⟩
    refine (((x.support.finite_toSet.image x).insert 0).subset ?_).bddAbove
    rintro _ ⟨w, rfl⟩
    by_cases h : x w = 0
    · exact Or.inl h
    · exact Or.inr ⟨w, Finsupp.mem_support_iff.2 h, rfl⟩
  · rintro ⟨hpos, hlt⟩
    obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : s => x v)
    rw [← hv]
    by_cases hne : (x.support \ s).Nonempty
    · obtain ⟨w, hw, hmax⟩ := (x.support \ s).exists_max_image x hne
      refine (Real.iSup_le (fun u => ?_) (h0 w)).trans_lt (hlt v v.2 w (Finset.mem_sdiff.1 hw).2)
      by_cases hu : x u = 0
      · exact hu.trans_le (h0 w)
      · exact hmax u (Finset.mem_sdiff.2 ⟨Finsupp.mem_support_iff.2 hu, u.2⟩)
    · refine (Real.iSup_le (fun u => ?_) le_rfl).trans_lt (hpos v v.2)
      by_contra hu
      exact hne ⟨u, Finset.mem_sdiff.2 ⟨Finsupp.mem_support_iff.2 fun h => hu h.le, u.2⟩⟩

/-- Property. The stars of two faces meet only if one of the faces contains the other. -/
theorem subset_or_subset (hs : x ∈ openStar K s) (ht : x ∈ openStar K t) : s ⊆ t ∨ t ⊆ s := by
  obtain ⟨c, hc, hsc⟩ := mem_openStar_iff_exists.1 hs
  obtain ⟨c', hc', htc⟩ := mem_openStar_iff_exists.1 ht
  obtain rfl := unique hc hc'
  exact hc.support_mem.2.2.total hsc htc

/-- Property. The stars of the faces cover the polyhedron of the complex and nothing else. -/
theorem iUnion_openStar [DecidableEq V] :
    ⋃ s ∈ K.faces, openStar K s = K.realization.space := by
  ext x
  rw [← exists_isCoordinates_iff]
  simp only [Set.mem_iUnion, mem_openStar_iff_exists]
  constructor
  · rintro ⟨s, -, c, hc, -⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨s, hs⟩ := hc.support_mem.1
    exact ⟨s, hc.support_mem.2.1 s hs, c, hc, hs⟩

/-- Value. The barycentre of the face `t` lies in the star of `t` and in no other star. -/
theorem centroid_mem_openStar_iff (ht : t ∈ K.faces) :
    (t.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) ∈ openStar K s ↔ s = t := by
  classical
  rw [openStar, Set.mem_ofPred_eq, coordinate_eq (isCoordinates_centroid ht), Finsupp.single_apply]
  split_ifs with h
  · simp [h]
  · simp [Ne.symm h]

end Published2.BarycentricSubdivision.StarSanity
