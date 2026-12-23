import Canon.Lemmas.SimplicialComplex.UnitSegmentLocal
import Canon.Published2.DerivedSubdivision
import Canon.Published2.GeometricComplex.Barycentric.Sanity
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Tests for derived subdivisions

The barycentres are centres.  A vertex is its own centre, and a simplex contains the centres of its
faces and no others.  For a segment any point between the ends may be taken.

The vertices of a derived subdivision are the centres, and two of them span an edge when one simplex
is a face of the other.  The simplices cover the same space as before.  A segment is cut into two.
-/

namespace Published2.DerivedSubdivisionTests

open Geometry DerivedSubdivision GeometricComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {c : Finset E → E}
  {s t : Finset E}

/-- A simplex contains the centres of its faces, and no others. -/
theorem mem_convexHull_iff (hc : IsCentreMap K c) (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    c s ∈ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
  classical
  refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.2 h) (hc s hs).1⟩
  by_contra hst
  refine (hc s hs).2 (Set.mem_iUnion₂.2 ⟨s ∩ t, ?_, ?_⟩)
  · exact Finset.inter_subset_left.ssubset_of_ne fun h => hst (Finset.inter_eq_left.1 h)
  · rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨(hc s hs).1, h⟩

/-- Different simplices have different centres. -/
theorem injOn (hc : IsCentreMap K c) : Set.InjOn c K.faces := fun s hs t ht h =>
  ((mem_convexHull_iff hc hs ht).1 (h ▸ (hc t ht).1)).antisymm
    ((mem_convexHull_iff hc ht hs).1 (h ▸ (hc s hs).1))

/-- A vertex is its own centre. -/
theorem apply_singleton (hc : IsCentreMap K c) {v : E} (hv : v ∈ K.vertices) : c {v} = v := by
  have h := (hc {v} hv).1
  rwa [Finset.coe_singleton, convexHull_singleton] at h

/-- A convex combination of all vertices of a simplex with positive coefficients is a centre. -/
theorem mem_simplexInterior {w : E → ℝ} (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 < w v)
    (hw1 : ∑ v ∈ s, w v = 1) : ∑ v ∈ s, w v • v ∈ OpenStar.simplexInterior s := by
  classical
  refine ⟨Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩, fun h => ?_⟩
  obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨w', hw', hw1', hx⟩ := Finset.mem_convexHull'.1 hx
  have hu' : u ∈ K.faces := K.down_closed hs hu.1 <| Finset.nonempty_iff_ne_empty.2 fun h => by
    rw [h, Finset.sum_empty] at hw1'
    exact zero_ne_one hw1'
  have h1 := BarycentricSanity.isBarycentric_indicator hs (fun v hv => (hw v hv).le) hw1
  have h2 := BarycentricSanity.isBarycentric_indicator hu' hw' hw1'
  rw [hx] at h2
  obtain ⟨v, hv, hvu⟩ := Finset.exists_of_ssubset hu
  have h3 := DFunLike.congr_fun (BarycentricSanity.unique h1 h2) v
  rw [Finsupp.indicator_of_mem hv, Finsupp.indicator_of_notMem hvu] at h3
  exact (hw v hv).ne' h3

/-- The barycentres are centres. -/
theorem isCentreMap_centroid (K : SimplicialComplex ℝ E) :
    IsCentreMap K fun s => s.centroid ℝ id := fun s hs => by
  have hn := K.nonempty_of_mem_faces hs
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hn.card_pos
  have h := mem_simplexInterior (w := fun _ => (s.card : ℝ)⁻¹) hs (fun v _ => inv_pos.2 hc)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
  dsimp only
  rwa [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hn)]

/-- The centre of the segment from `0` to `1` may be any point between the ends. -/
theorem isCentreMap_unitSegment_iff (c : Finset ℝ → ℝ) :
    IsCentreMap SimplicialComplex.unitSegment c ↔
      c {0} = 0 ∧ c {1} = 1 ∧ c {0, 1} ∈ Set.Ioo 0 1 := by
  have h0 : {0} ∈ SimplicialComplex.unitSegment.faces := ⟨Finset.singleton_nonempty 0, by simp⟩
  have h1 : {1} ∈ SimplicialComplex.unitSegment.faces := ⟨Finset.singleton_nonempty 1, by simp⟩
  have h01 : {0, 1} ∈ SimplicialComplex.unitSegment.faces :=
    ⟨Finset.insert_nonempty _ _, subset_rfl⟩
  constructor
  · intro hc
    refine ⟨apply_singleton hc h0, apply_singleton hc h1, ?_⟩
    have h := (hc _ h01).1
    have h2 : c {0, 1} ≠ 0 := fun h => by
      have := (mem_convexHull_iff hc h01 h0).1 (by simp [h])
      exact absurd (this (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))) (by simp)
    have h3 : c {0, 1} ≠ 1 := fun h => by
      have := (mem_convexHull_iff hc h01 h1).1 (by simp [h])
      exact absurd (this (Finset.mem_insert_self 0 _)) (by simp)
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one] at h
    exact ⟨h.1.lt_of_ne' h2, h.2.lt_of_ne h3⟩
  · rintro ⟨hc0, hc1, hc⟩ s ⟨hs, hs'⟩
    have h := (Finset.coe_nonempty.2 hs).subset_pair_iff_eq.1
      ((Finset.coe_subset.2 hs').trans_eq Finset.coe_pair)
    obtain rfl | rfl | rfl : s = {0} ∨ s = {1} ∨ s = {0, 1} := by
      simpa only [← Finset.coe_inj, Finset.coe_singleton, Finset.coe_pair] using h
    · rw [hc0]
      simpa using mem_simplexInterior (w := fun _ => 1) h0 (by simp) (by simp)
    · rw [hc1]
      simpa using mem_simplexInterior (w := fun _ => 1) h1 (by simp) (by simp)
    · have := mem_simplexInterior (w := fun v => if v = 0 then 1 - c {0, 1} else c {0, 1}) h01
        (by simp [hc.1, hc.2]) (by simp)
      simpa using this

/-! ### The subdivision -/

/-- The vertices are the centres. -/
theorem singleton_mem_faces_iff (hc : IsCentreMap K c) {p : E} :
    {p} ∈ (derivedSubdivision K c hc).faces ↔ ∃ s ∈ K.faces, c s = p := by
  constructor
  · rintro ⟨C, ⟨s, hs⟩, hC, -, hp⟩
    have h : c s ∈ c '' C := ⟨s, hs, rfl⟩
    rw [← hp] at h
    exact ⟨s, hC hs, by simpa using h⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨{s}, Finset.singleton_nonempty s, by simpa using hs, by simp, by simp⟩

/-- The centres of two simplices span an edge, or are equal, when one simplex is a face of the
other. -/
theorem pair_mem_faces_iff [DecidableEq E] (hc : IsCentreMap K c) (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) : {c s, c t} ∈ (derivedSubdivision K c hc).faces ↔ s ⊆ t ∨ t ⊆ s := by
  constructor
  · rintro ⟨C, -, hC, h, hp⟩
    have key {r : Finset E} (hr : r ∈ K.faces) (hrp : c r ∈ ({c s, c t} : Finset E)) : r ∈ C := by
      obtain ⟨r', hr', e⟩ : c r ∈ c '' C := hp ▸ hrp
      exact injOn hc (hC hr') hr e ▸ hr'
    exact h.total (key hs (by simp)) (key ht (by simp))
  · intro h
    refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, by simp [Set.image_pair]⟩
    · simp [Set.insert_subset_iff, hs, ht]
    · rw [Finset.coe_pair]
      exact h.elim IsChain.pair fun h => Set.pair_comm t s ▸ IsChain.pair h

/-- Every simplex of a derived subdivision lies in a simplex of the complex. -/
theorem exists_subset_convexHull (hc : IsCentreMap K c) {x : Finset E}
    (hx : x ∈ (derivedSubdivision K c hc).faces) :
    ∃ t ∈ K.faces, (x : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨C, hne, hC, h, hx⟩ := hx
  obtain ⟨t, ht, hle⟩ := exists_top hne h
  refine ⟨t, hC ht, ?_⟩
  rw [hx]
  rintro _ ⟨s, hs, rfl⟩
  exact (mem_convexHull_iff hc (hC hs) (hC ht)).2 (hle s hs)

/-- A derived subdivision covers the same space as the complex. -/
theorem space_eq (hc : IsCentreMap K c) : (derivedSubdivision K c hc).space = K.space := by
  ext p
  simp only [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨t, ht, h⟩ := exists_subset_convexHull hc hx
    exact ⟨t, ht, convexHull_min h (convex_convexHull ℝ _) hp⟩
  · rintro ⟨t, ht, hp⟩
    classical
    obtain ⟨C, hne, hC, h, -, hp⟩ := exists_chain_mem_convexHull hc ht hp
    exact ⟨C.image c, ⟨C, hne, hC, h, Finset.coe_image⟩, by rwa [Finset.coe_image]⟩

/-- The segment from `0` to `1` is cut into two segments at the centre `m`. -/
theorem faces_unitSegment {c : Finset ℝ → ℝ} (hc : IsCentreMap SimplicialComplex.unitSegment c)
    {m : ℝ} (hm : c {0, 1} = m) :
    (derivedSubdivision SimplicialComplex.unitSegment c hc).faces =
      {{0}, {m}, {1}, {0, m}, {m, 1}} := by
  have h0 : {0} ∈ SimplicialComplex.unitSegment.faces := ⟨Finset.singleton_nonempty 0, by simp⟩
  have h1 : {1} ∈ SimplicialComplex.unitSegment.faces := ⟨Finset.singleton_nonempty 1, by simp⟩
  have h01 : {0, 1} ∈ SimplicialComplex.unitSegment.faces :=
    ⟨Finset.insert_nonempty _ _, subset_rfl⟩
  have hc0 := apply_singleton hc h0
  have hc1 := apply_singleton hc h1
  ext x
  constructor
  · rintro ⟨C, hne, hC, h, hx⟩
    have hx' (z : ℝ) : z ∈ x ↔ {0} ∈ C ∧ z = 0 ∨ {1} ∈ C ∧ z = 1 ∨ {0, 1} ∈ C ∧ z = m := by
      rw [← Finset.mem_coe, hx]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hs' := (Finset.coe_nonempty.2 (hC hs).1).subset_pair_iff_eq.1
          ((Finset.coe_subset.2 (hC hs).2).trans_eq Finset.coe_pair)
        obtain rfl | rfl | rfl : s = {0} ∨ s = {1} ∨ s = {0, 1} := by
          simpa only [← Finset.coe_inj, Finset.coe_singleton, Finset.coe_pair] using hs'
        exacts [.inl ⟨hs, hc0⟩, .inr (.inl ⟨hs, hc1⟩), .inr (.inr ⟨hs, hm⟩)]
      · rintro (⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩)
        exacts [⟨_, hs, hc0⟩, ⟨_, hs, hc1⟩, ⟨_, hs, hm⟩]
    have hn : {0} ∈ C → {1} ∉ C := fun h0 h1 => by simpa using h.total h0 h1
    obtain ⟨z, hz⟩ : x.Nonempty :=
      Finset.coe_nonempty.1 (hx ▸ (Finset.coe_nonempty.2 hne).image c)
    by_cases h0 : {0} ∈ C <;> by_cases h1 : {1} ∈ C <;> by_cases h01 : {0, 1} ∈ C <;>
      simp only [h0, h1, h01, true_and, false_and, or_false, false_or, not_true, not_false_eq_true,
        forall_const] at hx' hn
    · exact .inr (.inr (.inr (.inl (Finset.ext fun z => by simp [hx']))))
    · exact .inl (Finset.ext fun z => by simp [hx'])
    · exact .inr (.inr (.inr (.inr (Finset.ext fun z => by simp [hx', or_comm]))))
    · exact .inr (.inr (.inl (Finset.ext fun z => by simp [hx'])))
    · exact .inr (.inl (Finset.ext fun z => by simp [hx']))
    · exact ((hx' z).1 hz).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact (singleton_mem_faces_iff hc).2 ⟨_, h0, hc0⟩
    · exact (singleton_mem_faces_iff hc).2 ⟨_, h01, hm⟩
    · exact (singleton_mem_faces_iff hc).2 ⟨_, h1, hc1⟩
    · simpa [hc0, hm] using pair_mem_faces_iff hc h0 h01
    · simpa [hc1, hm] using pair_mem_faces_iff hc h01 h1

end Published2.DerivedSubdivisionTests
