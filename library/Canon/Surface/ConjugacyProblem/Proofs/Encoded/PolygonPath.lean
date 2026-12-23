/-
Polygonal arcs in open parts of a finite complex.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron

/-!
# Polygonal arcs in open parts of a finite complex

Every point of the space of a finite complex is joined to the points near it by segments in the
space, so two points of a connected open part are joined by an arc made of finitely many segments
there, and likewise two points that segments join to the part.

## Main definitions

* `NormalSurfaces.Conjugacy.InSegments K A`: finitely many segments of the space cover `A`.

## Main results

* `NormalSurfaces.Conjugacy.exists_polygonal_arc`: the polygonal arc.
-/

open Set Filter Metric Topology Geometry Canon

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The set is covered by finitely many segments that lie in the space of the complex. -/
def InSegments (K : SimplicialComplex ℝ E) (A : Set E) : Prop :=
  ∃ S : Finset (E × E), (∀ p ∈ S, segment ℝ p.1 p.2 ⊆ K.space) ∧
    A ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2

/-- A segment of the space is covered by segments. -/
theorem inSegments_segment {x y : E} (h : segment ℝ x y ⊆ K.space) :
    InSegments K (segment ℝ x y) :=
  ⟨{(x, y)}, by simpa using h, by simp⟩

/-- Unions of two sets covered by segments are covered by segments. -/
theorem InSegments.union {A B : Set E} (hA : InSegments K A) (hB : InSegments K B) :
    InSegments K (A ∪ B) := by
  classical
  obtain ⟨S, hS, hAS⟩ := hA
  obtain ⟨S', hS', hBS⟩ := hB
  refine ⟨S ∪ S', fun p hp => (Finset.mem_union.1 hp).elim (hS p) (hS' p), ?_⟩
  rw [Finset.set_biUnion_union]
  exact union_subset_union hAS hBS

/-- A finite union of sets covered by segments is covered by segments. -/
theorem InSegments.biUnion {ι : Type*} {I : Finset ι} {A : ι → Set E}
    (h : ∀ i ∈ I, InSegments K (A i)) : InSegments K (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert i I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i I)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A smaller set is covered by segments. -/
theorem InSegments.mono {A B : Set E} (hA : InSegments K A) (h : B ⊆ A) : InSegments K B :=
  hA.imp fun _ hS => ⟨hS.1, h.trans hS.2⟩

/-- A point is joined to the points near it by segments in the space. -/
theorem exists_ball_segment_subset (hK : K.faces.Finite) {x : E} (hx : x ∈ K.space) {O : Set E}
    (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ r > 0, ball x r ⊆ O ∧ ∀ y ∈ K.space ∩ ball x r, segment ℝ x y ⊆ K.space ∩ O := by
  obtain ⟨f, hf, hxf⟩ := exists_face_mem_openFace K hx
  obtain ⟨V, hV, hxV, hVf⟩ := exists_star_nhds hK hf hxf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.inter hO) x ⟨hxV, hxO⟩
  refine ⟨r, hr, hball.trans inter_subset_right, fun y hy => subset_inter ?_
    (((convex_ball x r).segment_subset (mem_ball_self hr) hy.2).trans
      (hball.trans inter_subset_right))⟩
  obtain ⟨t, ht, hft, hyt⟩ := hVf y ⟨hy.1, (hball hy.2).1⟩
  exact ((convex_convexHull ℝ _).segment_subset
    (convexHull_mono (Finset.coe_subset.2 hft) (openFace_subset_convexHull f hxf))
    (openFace_subset_convexHull t hyt)).trans (K.convexHull_subset_space ht)

/-- Two different points of a connected part of the space are joined in any open set around it by an
arc made of finitely many segments of the space. -/
theorem exists_polygonal_arc_of_isPreconnected (hK : K.faces.Finite) {O T : Set E} (hO : IsOpen O)
    (hT : T ⊆ K.space ∩ O) (hc : IsPreconnected T) {x y : E} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : ∃ A ⊆ K.space ∩ O, Jordan.IsArc A x y ∧ InSegments K A := by
  refine (?_ : x = y ∨ _).resolve_left hxy
  refine hc.induction₂'
    (fun x y => x = y ∨ ∃ A ⊆ K.space ∩ O, Jordan.IsArc A x y ∧ InSegments K A) ?_ ?_ hx hy
  · intro x hx
    obtain ⟨r, hr, hrO, hseg⟩ := exists_ball_segment_subset hK (hT hx).1 hO (hT hx).2
    filter_upwards [inter_mem_nhdsWithin T (ball_mem_nhds x hr)] with y hy
    by_cases hxy : x = y
    · exact ⟨Or.inl hxy, Or.inl hxy.symm⟩
    · have hs := hseg y ⟨(hT hy.1).1, hy.2⟩
      have hin : InSegments K (segment ℝ x y) := inSegments_segment (hs.trans inter_subset_left)
      exact ⟨Or.inr ⟨_, hs, Jordan.isArc_segment hxy, hin⟩,
        Or.inr ⟨_, hs, (Jordan.isArc_segment hxy).symm, hin⟩⟩
  · intro x y z _ _ _ hxy hyz
    rcases hxy with rfl | ⟨A, hA, hAarc, hAs⟩
    · exact hyz
    rcases hyz with rfl | ⟨B, hB, hBarc, hBs⟩
    · exact Or.inr ⟨A, hA, hAarc, hAs⟩
    by_cases hxz : x = z
    · exact Or.inl hxz
    obtain ⟨C, hC, hCarc⟩ := hAarc.exists_subset_union hBarc hxz
    exact Or.inr ⟨C, hC.trans (union_subset hA hB), hCarc, (hAs.union hBs).mono hC⟩

/-- Two different points, each of which a segment joins into a connected open part of the space,
are joined by an arc made of finitely many segments that lies there but for its ends. -/
theorem exists_polygonal_arc (hK : K.faces.Finite) {O : Set E} (hO : IsOpen O)
    (hc : IsPreconnected (K.space ∩ O)) {p q p' q' : E} (hpp' : p ≠ p') (hpO : p ∉ O)
    (hp : p ∈ K.space) (hp' : p' ∈ K.space) (hseg : segment ℝ p q \ {p} ⊆ K.space ∩ O)
    (hseg' : segment ℝ p' q' \ {p'} ⊆ K.space ∩ O) (hq : q ≠ p) (hq' : q' ≠ p') :
    ∃ A ⊆ (K.space ∩ O) ∪ {p, p'}, Jordan.IsArc A p p' ∧ InSegments K A := by
  have hs : ∀ {u v : E}, u ∈ K.space → segment ℝ u v \ {u} ⊆ K.space ∩ O →
      segment ℝ u v ⊆ K.space := fun {u v} hu h z hz => by
    by_cases hzu : z = u
    · exact hzu ▸ hu
    · exact (h ⟨hz, hzu⟩).1
  have hqm := hseg ⟨right_mem_segment ℝ p q, hq⟩
  have hqm' := hseg' ⟨right_mem_segment ℝ p' q', hq'⟩
  have hin := inSegments_segment (hs hp hseg)
  have hin' := inSegments_segment (hs hp' hseg')
  have hpq' : p ≠ q' := fun h => hpO (h ▸ hqm'.2)
  have hsub : segment ℝ p q ∪ segment ℝ p' q' ⊆ K.space ∩ O ∪ {p, p'} := by
    rintro z (hz | hz)
    · by_cases h : z = p
      exacts [Or.inr (Or.inl h), Or.inl (hseg ⟨hz, h⟩)]
    · by_cases h : z = p'
      exacts [Or.inr (Or.inr h), Or.inl (hseg' ⟨hz, h⟩)]
  -- from p to the inner end of the second segment
  obtain ⟨B, hB, hBarc, hBs⟩ : ∃ B ⊆ segment ℝ p q ∪ K.space ∩ O,
      Jordan.IsArc B p q' ∧ InSegments K B := by
    by_cases hqq : q = q'
    · exact hqq ▸ ⟨_, subset_union_left, Jordan.isArc_segment hq.symm, hin⟩
    obtain ⟨A, hA, hAarc, hAs⟩ :=
      exists_polygonal_arc_of_isPreconnected hK hO subset_rfl hc hqm hqm' hqq
    obtain ⟨B, hB, hBarc⟩ := (Jordan.isArc_segment hq.symm).exists_subset_union hAarc hpq'
    exact ⟨B, hB.trans (union_subset_union_right _ hA), hBarc, (hin.union hAs).mono hB⟩
  obtain ⟨C, hC, hCarc⟩ := hBarc.exists_subset_union (Jordan.isArc_segment hq'.symm).symm hpp'
  refine ⟨C, fun z hz => ?_, hCarc, (hBs.union hin').mono hC⟩
  rcases hC hz with h | h
  · exact (hB h).elim (fun h => hsub (Or.inl h)) Or.inl
  · exact hsub (Or.inr h)

end NormalSurfaces.Conjugacy
