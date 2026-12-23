/-
Tests for marked 3-manifolds.
-/
import Canon.Skein.MarkedThreeManifold
import Canon.Lemmas.Skein.HalfSpaceSegment
import Canon.Manifold.Orientation.Sum

/-!
# Tests for marked 3-manifolds

General properties of `Skein.MarkedThreeManifold`, and examples on the closed half-space
`EuclideanHalfSpace 3`, whose boundary is the plane of the points `(0, t, c)`.

* The marking avoids the interior, it is homeomorphic to a disjoint union of finitely many
  copies of `(0, 1)`, and it is never a nonempty compact set: a point, a closed arc or a circle
  on the boundary cannot be marked.  A 3-manifold without boundary has the empty marking only.
* The data are the two orientations.  Each may be reversed, and the marking may be forgotten.
* **Examples.**  The closed half-space with finitely many parallel open segments of its boundary
  plane, directed the same way, is a marked 3-manifold; so it is with no segment at all.
* **Values.**  On one open segment there are exactly two orientations of the marking: along the
  whole segment the positive direction is that of increasing `t`, or along the whole segment it
  is that of decreasing `t`.
* **What fails.**  A segment in the interior of the half-space, a single point, a closed segment
  of the boundary plane, and any marking of two disjoint copies of the half-space.
-/

namespace Skein.MarkedThreeManifoldSanity

open Set Topology Skein.HalfSpaceSegment
open scoped Manifold ContDiff NNReal

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-- Two structures of marked 3-manifold on the same pair are equal as soon as they have the same
orientation of the 3-manifold and the same orientation of the marking: these are the data. -/
theorem eq_of_orientation_eq_of_direction_eq {S S' : MarkedThreeManifold M N}
    (ho : S.orientation = S'.orientation) (hd : S.direction = S'.direction) : S = S' := by
  cases S
  cases S'
  simp only [MarkedThreeManifold.mk.injEq]
  exact ⟨ho, hd⟩

/-- The marking avoids the interior of the 3-manifold. -/
theorem disjoint_interior (S : MarkedThreeManifold M N) : Disjoint N ((𝓡∂ 3).interior M) :=
  Set.disjoint_left.2 fun x hx =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1 (S.subset_boundary hx)

/-- A 3-manifold without boundary has the empty marking only. -/
theorem eq_empty_of_boundaryless [BoundarylessManifold (𝓡∂ 3) M] (S : MarkedThreeManifold M N) :
    N = ∅ := by
  have h := S.subset_boundary
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact Set.subset_empty_iff.1 h

/-- The marking is homeomorphic to a disjoint union of finitely many copies of the open
interval `(0, 1)`. -/
theorem exists_homeomorph (S : MarkedThreeManifold M N) :
    ∃ k : ℕ, Nonempty (N ≃ₜ Fin k × Ioo (0 : ℝ) 1) := by
  obtain ⟨k, γ, -, hemb, hU, -⟩ := S.exists_param
  exact ⟨k, ⟨(hemb.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_joint, hU]))).symm⟩⟩

/-- A compact marking is empty: open intervals are not compact. -/
theorem eq_empty_of_isCompact (S : MarkedThreeManifold M N) (h : IsCompact N) : N = ∅ := by
  obtain ⟨k, γ, -, hemb, hU, -⟩ := S.exists_param
  have hk : k = 0 := eq_zero_of_isCompact hemb (hU ▸ h)
  subst hk
  rw [← hU]
  simp

/-- **What fails.**  A single point is not a marking. -/
theorem isEmpty_singleton (x : M) : IsEmpty (MarkedThreeManifold M {x}) :=
  ⟨fun S => Set.singleton_ne_empty x (eq_empty_of_isCompact S isCompact_singleton)⟩

/-- Forgetting the marking gives a marked 3-manifold with the same orientation: the marking may
be empty. -/
theorem exists_empty (S : MarkedThreeManifold M N) :
    ∃ S' : MarkedThreeManifold M ∅, S'.orientation = S.orientation :=
  ⟨{  connected := S.connected
      orientation := S.orientation
      subset_boundary := Set.empty_subset _
      direction := fun x => x.2.elim
      exists_param := ⟨0, fun i => i.elim0, fun i => i.elim0, .of_subsingleton _, by simp,
        fun i => i.elim0⟩ }, rfl⟩

/-- The 3-manifold with the reversed orientation and the same oriented marking is a marked
3-manifold. -/
theorem exists_orientation_eq_neg (S : MarkedThreeManifold M N) :
    ∃ S' : MarkedThreeManifold M N,
      S'.orientation = -S.orientation ∧ S'.direction = S.direction :=
  ⟨{ S with orientation := -S.orientation }, rfl, rfl⟩

/-- The same 3-manifold with the orientation of the marking reversed is a marked 3-manifold: the
intervals are run backwards. -/
theorem exists_direction_eq_neg (S : MarkedThreeManifold M N) :
    ∃ S' : MarkedThreeManifold M N,
      S'.orientation = S.orientation ∧ ∀ x, S'.direction x = -S.direction x := by
  obtain ⟨k, γ, hsm, hemb, hU, hdir⟩ := S.exists_param
  refine ⟨{ connected := S.connected
            orientation := S.orientation
            subset_boundary := S.subset_boundary
            direction := fun x => -S.direction x
            exists_param := ⟨k, fun i t => γ i (1 - t), fun i => contMDiffOn_flip (hsm i),
              isEmbedding_flip hemb, ?_, ?_⟩ }, rfl, fun x => rfl⟩
  · rw [← hU]
    exact iUnion_congr fun i => image_flip (γ i)
  · intro i t h ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨hv, hd⟩ := hdir i (1 - t) h ht'
    have hm := mfderiv_flip (I := 𝓡∂ 3) (γ := γ i) (t := t)
      (((hsm i).contMDiffAt (isOpen_Ioo.mem_nhds ht')).mdifferentiableAt (by simp))
    refine ⟨by rw [hm]; exact neg_ne_zero.2 hv, ?_⟩
    change -S.direction ⟨γ i (1 - t), h⟩ = _
    rw [hd, neg_rayOfNeZero, ray_eq_iff, hm]
    exact SameRay.refl _

end General

section HalfSpace

attribute [local instance] t2Space_halfSpace secondCountableTopology_halfSpace

/-- The closed half-space with a marking which is a union of parallel open segments of the
boundary plane at distinct heights, all directed by increasing `t`. -/
theorem exists_of_eq_iUnion_segment {k : ℕ} {c : Fin k → ℝ} (hc : Function.Injective c)
    {N : Set (EuclideanHalfSpace 3)} (hN : N = ⋃ i, segment 0 (c i)) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) N, ∀ x, S.direction x = ray x := by
  subst hN
  exact ⟨{  connected := inferInstance
            orientation := Manifold.Orientation.ofModel (𝓡∂ 3)
              (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).orientation
            subset_boundary := iUnion_subset fun i => segment_zero_subset_boundary (c i)
            direction := fun x => ray x
            exists_param := ⟨k, fun i t => pt 0 t (c i),
              fun i => (contMDiff_pt 0 (c i)).contMDiffOn,
              isEmbedding_pt 0 hc, iUnion_image_pt 0 c, fun i t h ht =>
                ⟨by rw [mfderiv_pt]; exact e_ne_zero _,
                  (ray_eq_iff _ _).2 (by rw [mfderiv_pt])⟩⟩ }, fun x => rfl⟩

/-- **Example.**  The closed half-space with finitely many parallel open segments
`{(0, t, c i) | 0 < t < 1}` of its boundary plane, at distinct heights `c i`, is a marked
3-manifold, each segment being directed by increasing `t`. -/
theorem exists_halfSpace_segments {k : ℕ} (c : Fin k → ℝ) (hc : Function.Injective c) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) (⋃ i, segment 0 (c i)),
      ∀ x, S.direction x = ray x :=
  exists_of_eq_iUnion_segment hc rfl

/-- **Example.**  The closed half-space with the open segment `{(0, t, c) | 0 < t < 1}` of its
boundary plane, directed by increasing `t`, is a marked 3-manifold. -/
theorem exists_halfSpace_segment (c : ℝ) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 c), ∀ x, S.direction x = ray x :=
  exists_of_eq_iUnion_segment (k := 1) (c := fun _ => c) (fun _ _ _ => Subsingleton.elim _ _)
    (iUnion_const _).symm

/-- **Example.**  The same segment directed by decreasing `t` marks the half-space as well. -/
theorem exists_halfSpace_segment_neg (c : ℝ) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 c),
      ∀ x, S.direction x = -ray x := by
  obtain ⟨S, hS⟩ := exists_halfSpace_segment c
  obtain ⟨S', -, hS'⟩ := exists_direction_eq_neg S
  exact ⟨S', fun x => by rw [hS' x, hS x]⟩

/-- **Example.**  The closed half-space without marking is a marked 3-manifold. -/
theorem nonempty_halfSpace_empty : Nonempty (MarkedThreeManifold (EuclideanHalfSpace 3) ∅) := by
  obtain ⟨S, -⟩ := exists_of_eq_iUnion_segment (k := 0) (c := fun i => i.elim0)
    (fun i => i.elim0) (N := ∅) (by simp)
  exact ⟨S⟩

/-- **Values.**  An open segment of the boundary plane of the half-space has exactly two
orientations as a marking: along the whole segment the positive direction is that of increasing
`t`, or along the whole segment it is that of decreasing `t`.  The direction cannot change on
the way, and it is never transverse to the segment. -/
theorem direction_eq_or_eq_neg (c : ℝ)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 c)) :
    (∀ x, S.direction x = ray x) ∨ ∀ x, S.direction x = -ray x := by
  obtain ⟨k, γ, hsm, hemb, hU, hdir⟩ := S.exists_param
  have hmem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ segment 0 c := fun i t ht => by
    rw [← hU]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩
  have hx : ∀ x ∈ segment 0 c, ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, γ i t = x := fun x h => by
    rw [← hU] at h
    obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 h
    exact ⟨i, t, ht, h⟩
  rcases forall_pos_or_forall_neg_of_param_segment hsm hemb hU
    (fun i t ht => (hdir i t (hmem i t ht) ht).1) with h | h
  · refine Or.inl ?_
    rintro ⟨x, hxN⟩
    obtain ⟨i, t, ht, rfl⟩ := hx x hxN
    obtain ⟨hv, hd⟩ := hdir i t hxN ht
    obtain ⟨r, hr, hmf⟩ := h i t ht
    exact hd.trans ((rayOfNeZero_smul_e hv hmf).1 hr)
  · refine Or.inr ?_
    rintro ⟨x, hxN⟩
    obtain ⟨i, t, ht, rfl⟩ := hx x hxN
    obtain ⟨hv, hd⟩ := hdir i t hxN ht
    obtain ⟨r, hr, hmf⟩ := h i t ht
    exact hd.trans ((rayOfNeZero_smul_e hv hmf).2 hr)

/-- **What fails.**  A segment in the interior of the half-space is not a marking: the marking
lies on the boundary. -/
theorem isEmpty_halfSpace_interior_segment (c : ℝ) :
    IsEmpty (MarkedThreeManifold (EuclideanHalfSpace 3) (segment 1 c)) :=
  ⟨fun S => by
    have h := S.subset_boundary
      (mem_image_of_mem _ (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
    exact one_ne_zero ((pt_mem_boundary_iff 1 (1 / 2) c).1 h)⟩

/-- **What fails.**  A single point of the half-space is not a marking. -/
theorem isEmpty_halfSpace_singleton (x : EuclideanHalfSpace 3) :
    IsEmpty (MarkedThreeManifold (EuclideanHalfSpace 3) {x}) :=
  isEmpty_singleton x

/-- **What fails.**  A closed segment of the boundary plane is not a marking: the intervals are
open. -/
theorem isEmpty_halfSpace_closed_segment (c : ℝ) :
    IsEmpty (MarkedThreeManifold (EuclideanHalfSpace 3) ((fun t => pt 0 t c) '' Icc 0 1)) :=
  ⟨fun S => by
    have h := eq_empty_of_isCompact S (isCompact_Icc.image (contMDiff_pt 0 c).continuous)
    exact ((nonempty_Icc.2 zero_le_one).image _).ne_empty h⟩

/-- **What fails.**  Two disjoint copies of the half-space do not form a marked 3-manifold,
whatever the marking: a marked 3-manifold is connected. -/
theorem isEmpty_sum_halfSpace (N : Set (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)) :
    IsEmpty (MarkedThreeManifold (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) N) :=
  ⟨fun S => by
    have := S.connected
    have hc : Continuous (Sum.isLeft : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → Bool) :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    have h : Sum.isLeft (Sum.inl 0 : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) =
        Sum.isLeft (Sum.inr 0 : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) :=
      PreconnectedSpace.constant inferInstance hc
    simp at h⟩

end HalfSpace

end Skein.MarkedThreeManifoldSanity
