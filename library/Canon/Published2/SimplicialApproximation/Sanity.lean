/-
Tests for simplicial approximations.
-/
import Canon.Lemmas.DefectTQFT.PL.FullSubcomplexRefinement
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Published2.OpenStar.Sanity
import Canon.Published2.SimplicialApproximation
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity

/-!
# Tests for simplicial approximations

* A simplicial approximation takes simplices to simplices, and a point goes to the closed simplices
  that contain its image under the given map; this describes the notion.
* Simplicial approximations can be composed.
* For a subdivision: a vertex goes to a vertex of the simplices on which it lies.
* On a segment with a new vertex in the middle.
-/

namespace Published2.SimplicialApproximationSanity

open Geometry SimplicialComplex OpenStar Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G} {φ f : E → F} {ψ g : F → G}

/-- The open star of a vertex: the points all of whose simplices have this vertex. -/
theorem mem_openStar_singleton {v x : E} : x ∈ openStar K {v} ↔
    x ∈ K.space ∧ ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) → v ∈ t := by
  simp only [Sanity.mem_openStar_iff, Finset.singleton_subset_iff]

/-- **Spanier's condition.** The map `f` takes the polyhedron to the polyhedron, and whenever `f x`
lies on a simplex `t`, the simplicial map takes some simplex on which `x` lies into `t`. -/
theorem isSimplicialApproximation_iff : IsSimplicialApproximation K L φ f ↔
    MapsTo f K.space L.space ∧ ∀ x ∈ K.space, ∀ t ∈ L.faces, f x ∈ convexHull ℝ (t : Set F) →
      ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧ MapsTo φ s t := by
  constructor
  · intro h
    have key : ∀ x ∈ K.space, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
        ∀ v ∈ s, f x ∈ openStar L {φ v} := fun x hx => by
      obtain ⟨s, hs, hxs, hmin⟩ := Sanity.exists_mem_simplexInterior hx
      refine ⟨s, hs, hxs.1, fun v hv => h v (K.down_closed hs (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v)) (mem_openStar_singleton.2 ⟨hx, fun t ht hxt =>
          hmin t ht hxt hv⟩)⟩
    refine ⟨fun x hx => ?_, fun x hx t ht hxt => ?_⟩
    · obtain ⟨s, hs, -, h⟩ := key x hx
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
      exact (mem_openStar_singleton.1 (h v hv)).1
    · obtain ⟨s, hs, hxs, h⟩ := key x hx
      exact ⟨s, hs, hxs, fun v hv => (mem_openStar_singleton.1 (h v hv)).2 t ht hxt⟩
  · rintro ⟨hf, h⟩ v - x hx
    rw [mem_openStar_singleton] at hx ⊢
    refine ⟨hf hx.1, fun t ht hxt => ?_⟩
    obtain ⟨s, hs, hxs, hst⟩ := h x hx.1 t ht hxt
    exact hst (hx.2 s hs hxs)

/-- The centre of a simplex lies in the open stars of its vertices. -/
theorem exists_forall_mem_openStar {s : Finset E} (hs : s ∈ K.faces) :
    ∃ x, ∀ v ∈ s, x ∈ openStar K {v} := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces hs).card_pos
  have h1 : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  refine ⟨∑ v ∈ s, (s.card : ℝ)⁻¹ • v, fun v hv => mem_openStar_singleton.2 ⟨?_, fun t ht hxt =>
    subset_of_pos_weights hs ht (fun _ _ => inv_pos.2 hpos) h1 hxt hv⟩⟩
  exact mem_space_iff.2 ⟨s, hs, (convex_convexHull ℝ _).sum_mem (fun v _ => (inv_pos.2 hpos).le)
    h1 fun v hv => subset_convexHull ℝ _ hv⟩

/-- A simplicial approximation takes simplices to simplices. -/
theorem image_mem_faces [DecidableEq F] (h : IsSimplicialApproximation K L φ f) {s : Finset E}
    (hs : s ∈ K.faces) : s.image φ ∈ L.faces := by
  obtain ⟨x, hx⟩ := exists_forall_mem_openStar hs
  have hv : ∀ v ∈ s, f x ∈ openStar L {φ v} := fun v hv =>
    h v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
      (hx v hv)
  obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (mem_openStar_singleton.1 (hv v hvs)).1
  exact L.down_closed ht (Finset.image_subset_iff.2 fun u hu =>
    (mem_openStar_singleton.1 (hv u hu)).2 t ht hxt) ((K.nonempty_of_mem_faces hs).image φ)

/-- The linear extension of a simplicial approximation sends a point of the interior of a simplex
into every simplex that contains the image under the given map. -/
theorem sum_smul_mem_convexHull (h : IsSimplicialApproximation K L φ f) {s : Finset E}
    (hs : s ∈ K.faces) {w : E → ℝ} (hw : ∀ v ∈ s, 0 < w v) (h1 : ∑ v ∈ s, w v = 1) {t : Finset F}
    (ht : t ∈ L.faces) (hxt : f (∑ v ∈ s, w v • v) ∈ convexHull ℝ (t : Set F)) :
    ∑ v ∈ s, w v • φ v ∈ convexHull ℝ (t : Set F) := by
  obtain ⟨u, hu, hxu, hut⟩ := (isSimplicialApproximation_iff.1 h).2 _ (mem_space_iff.2 ⟨s, hs,
    (convex_convexHull ℝ _).sum_mem (fun v hv => (hw v hv).le) h1 fun v hv =>
      subset_convexHull ℝ _ hv⟩) t ht hxt
  exact (convex_convexHull ℝ _).sum_mem (fun v hv => (hw v hv).le) h1 fun v hv =>
    subset_convexHull ℝ _ (hut (subset_of_pos_weights hs hu hw h1 hxu hv))

/-- Simplicial approximations can be composed. -/
theorem comp (h : IsSimplicialApproximation K L φ f) (h' : IsSimplicialApproximation L M ψ g) :
    IsSimplicialApproximation K M (ψ ∘ φ) (g ∘ f) := fun v hv => by
  classical
  refine (h' (φ v) ?_).comp (h v hv)
  have := image_mem_faces h (s := {v}) hv
  rwa [Finset.image_singleton] at this

/-- **A subdivision.** A map of vertices from a subdivision to the complex is a simplicial
approximation of the identity exactly when every vertex goes to a vertex of each simplex on which it
lies. -/
theorem isSimplicialApproximation_id_iff {K' : SimplicialComplex ℝ E} {φ : E → E}
    (h : K'.IsSubdivisionOf K) : IsSimplicialApproximation K' K φ id ↔
      ∀ v ∈ K'.vertices, ∀ t ∈ K.faces, v ∈ convexHull ℝ (t : Set E) → φ v ∈ t := by
  classical
  constructor
  · intro hφ v hv
    refine (mem_openStar_singleton.1 (hφ v hv (mem_openStar_singleton.2
      ⟨K'.vertices_subset_space hv, fun t ht hvt => ?_⟩))).2
    have := subset_of_pos_weights hv ht (a := fun _ => 1) (by simp) (by simp) (by simpa using hvt)
    exact this (Finset.mem_singleton_self v)
  · intro hφ v hv x hx
    refine mem_openStar_singleton.2 ⟨h.1 ▸ (mem_openStar_singleton.1 hx).1, fun t ht hxt => ?_⟩
    refine hφ v hv t ht ?_
    obtain ⟨c, ⟨hc, h0, h1⟩, rfl⟩ := mem_space_iff_exists_weights.1 (mem_openStar_singleton.1 hx).1
    obtain ⟨u, hu, hcu⟩ := h.2.1 _ hc
    refine subset_convexHull_of_sum_mem ht hu hcu (u := c)
      (fun w hw => (h0 w).lt_of_ne (Finsupp.mem_support_iff.1 hw).symm)
      (by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h1) hxt ?_
    exact (mem_openStar_singleton.1 hx).2 _ hc
      (mem_convexHull_iff_exists_finsupp.2 ⟨c, subset_rfl, h0, h1, rfl⟩)

/-- A simplex of the segment that contains a point other than `q` has the other end `p`. -/
theorem mem_of_subset_pair {p q x : ℝ} {t : Finset ℝ} (ht : t ⊆ {p, q})
    (hx : x ∈ convexHull ℝ (t : Set ℝ)) (hne : x ≠ q) : p ∈ t := by
  by_contra hp
  refine hne (convexHull_min (fun y hy => ?_) (convex_singleton q) hx)
  have := ht hy
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  exact this.resolve_left fun h => hp (h ▸ hy)

/-- The segment with a new vertex in its middle: a map of vertices that fixes the ends is a
simplicial approximation of the identity exactly when it sends the new vertex to an end. -/
theorem isSimplicialApproximation_midpoint_iff {φ : ℝ → ℝ} (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    IsSimplicialApproximation (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
      (realSegment 0 1 zero_lt_one) φ id ↔ φ (1 / 2) = 0 ∨ φ (1 / 2) = 1 := by
  rw [isSimplicialApproximation_id_iff LocallyFiniteSanity.isSubdivisionOf_midpoint]
  constructor
  · intro h
    have := h (1 / 2) ⟨Finset.singleton_nonempty _, .inl (by simp)⟩ {0, 1}
      (pair_mem_faces_realSegment _) <| by
        rw [convexHull_coe_pair zero_le_one]
        exact ⟨one_half_pos.le, one_half_lt_one.le⟩
    simpa using this
  · rintro h v ⟨-, hv⟩ t ht hvt
    have hleft : v ≠ 1 → 0 ∈ t := mem_of_subset_pair ht.2 hvt
    have hright : v ≠ 0 → 1 ∈ t := mem_of_subset_pair (Finset.pair_comm (0 : ℝ) 1 ▸ ht.2) hvt
    simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | rfl | rfl
    · exact h0.symm ▸ hleft zero_ne_one
    · exact h.elim (fun h => h.symm ▸ hleft (by norm_num)) fun h => h.symm ▸ hright (by norm_num)
    · exact h.elim (fun h => h.symm ▸ hleft (by norm_num)) fun h => h.symm ▸ hright (by norm_num)
    · exact h1.symm ▸ hright one_ne_zero

/-- A complex may be too coarse: the identity of a segment has no simplicial approximation to the
segment with a new vertex in its middle. -/
theorem not_isSimplicialApproximation_segment (φ : ℝ → ℝ) :
    ¬ IsSimplicialApproximation (realSegment 0 1 zero_lt_one)
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one) φ id := fun h => by
  have key : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ∈
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).faces,
      x ∈ convexHull ℝ (t : Set ℝ) → φ 0 ∈ t := fun x hx =>
    (mem_openStar_singleton.1 (h 0 ⟨Finset.singleton_nonempty _, by simp⟩
      (mem_openStar_singleton.2 ⟨(space_realSegment _).ge ⟨hx.1, hx.2.le⟩, fun t ht hxt =>
        mem_of_subset_pair ht.2 hxt hx.2.ne⟩))).2
  have hleft := key 0 ⟨le_rfl, zero_lt_one⟩ {0} ⟨Finset.singleton_nonempty _, .inl (by simp)⟩
    (by simp)
  have hright := key (3 / 4) (by norm_num) {1 / 2, 1} ⟨Finset.insert_nonempty _ _, .inr subset_rfl⟩
    (by rw [convexHull_coe_pair one_half_lt_one.le]; norm_num)
  rw [Finset.mem_singleton.1 hleft] at hright
  norm_num at hright

end Published2.SimplicialApproximationSanity
