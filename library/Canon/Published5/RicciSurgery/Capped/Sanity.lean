/-
Tests of the notion of a three-manifold capped off along spheres.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Published5.CappedCylinder
import Canon.Lemmas.Published5.CappedExists
import Canon.Lemmas.Published5.CappedRestrict
import Canon.Published5.RicciSurgery.Capped
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Published5.RicciSurgery.IsCapped`
-/

namespace Published5.RicciSurgery.IsCapped

open scoped Manifold ContDiff
open Set Metric TopologicalSpace

variable {M N N' ι : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace N'] [T2Space N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {ρ : ℝ}
  {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {K : Opens M} {φ : K → N}
  {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} {φ' : K → N'}
  {c' : ι → OpenPartialHomeomorph N' (EuclideanSpace ℝ (Fin 3))}

/-- A point of a glued ball outside the closed unit ball lies on the outer half of the neck. -/
theorem exists_neck_point (h : IsCapped ρ e φ c) {i : ι} {q : N} (hq : q ∈ (c i).source)
    (h1 : 1 < ‖c i q‖) : ∃ x : K, (x : M) ∈ (e i).source ∧ φ x = q ∧ e i x = c i q := by
  have hy : c i q ∈ (e i).target := by
    rw [h.neck_target]
    refine ⟨h.cap_target i ▸ (c i).map_source hq, fun hle => ?_⟩
    rw [mem_closedBall_zero_iff] at hle
    exact absurd (h1.trans_le hle) (not_lt.2 (inv_le_one_of_one_le₀ h.one_lt.le))
  have hx : e i ((e i).symm (c i q)) = c i q := (e i).right_inv hy
  have hK : (e i).symm (c i q) ∈ K := (h.neck_inter i _ ((e i).map_target hy)).2 (by rwa [hx])
  have hφ := h.cap_eq i ⟨_, hK⟩ ((e i).map_target hy)
  exact ⟨⟨_, hK⟩, (e i).map_target hy, (c i).injOn hφ.1 hq (hφ.2.trans hx), hx⟩

/-- A point outside the image of the kept part lies in a closed unit ball. -/
theorem exists_ball (h : IsCapped ρ e φ c) {q : N} (hq : q ∉ range φ) :
    ∃ i, q ∈ (c i).source ∧ ‖c i q‖ ≤ 1 := by
  have hq' : q ∈ (range φ)ᶜ := hq
  rw [h.compl_range] at hq'
  obtain ⟨i, hi, hi1⟩ := mem_iUnion.1 hq'
  exact ⟨i, hi, mem_closedBall_zero_iff.1 hi1⟩

/-- A point of a glued ball lies in the kept part if and only if it is outside the closed unit
ball. -/
theorem mem_range_iff (h : IsCapped ρ e φ c) {i : ι} {q : N} (hq : q ∈ (c i).source) :
    q ∈ range φ ↔ 1 < ‖c i q‖ := by
  refine ⟨fun hqφ => lt_of_not_ge fun hle => ?_, fun h1 => ?_⟩
  · have : q ∈ (range φ)ᶜ := by
      rw [h.compl_range]
      exact mem_iUnion.2 ⟨i, hq, mem_closedBall_zero_iff.2 hle⟩
    exact this hqφ
  · obtain ⟨x, -, rfl, -⟩ := h.exists_neck_point hq h1
    exact mem_range_self x

/-- If there is a neck, the new manifold has points outside the kept part. -/
theorem range_ne_univ [Nonempty ι] (h : IsCapped ρ e φ c) : range φ ≠ univ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (c i).target := by
    rw [h.cap_target]
    exact mem_ball_self (zero_lt_one.trans h.one_lt)
  intro hu
  have := (h.mem_range_iff ((c i).map_target h0)).1 (hu ▸ mem_univ _)
  rw [(c i).right_inv h0, norm_zero] at this
  exact absurd this (not_lt.2 zero_le_one)

/-- With no necks the new manifold is a copy of the kept part, which is open and closed. -/
theorem isClosed_and_surjective [IsEmpty ι] (h : IsCapped ρ e φ c) :
    IsClosed (K : Set M) ∧ Function.Surjective φ := by
  constructor
  · rw [← closure_subset_iff_isClosed, closure_eq_self_union_frontier, h.frontier_eq,
      iUnion_of_empty, union_empty]
  · rw [← range_eq_univ, ← compl_empty_iff, h.compl_range, iUnion_of_empty]

/-- A closed unit ball is closed in the new manifold. -/
theorem isClosed_unitBall (h : IsCapped ρ e φ c) (i : ι) :
    IsClosed ((c i).source ∩ c i ⁻¹' closedBall 0 1) := by
  have hsub : closedBall 0 1 ⊆ (c i).target := by
    rw [h.cap_target]
    exact closedBall_subset_ball h.one_lt
  rw [← (c i).symm_image_eq_source_inter_preimage hsub]
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    ((c i).continuousOn_symm.mono hsub)).isClosed

/-- Balls that are glued in at different necks are disjoint. -/
theorem disjoint_caps (h : IsCapped ρ e φ c) {i j : ι} (hij : i ≠ j) :
    Disjoint (c i).source (c j).source := by
  have hout {i j : ι} (hij : i ≠ j) : (c i).source ∩ (c j).source ⊆ c j ⁻¹' ball 0 1 := by
    have key : c j '' ((c i).source ∩ (c j).source) ⊆ closedBall 0 1 := by
      rintro _ ⟨q, ⟨hqi, hqj⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra! h1
      obtain ⟨x, hx, rfl, -⟩ := h.exists_neck_point hqj h1
      obtain ⟨x', hx', hxx', -⟩ :=
        h.exists_neck_point hqi ((h.mem_range_iff hqi).1 (mem_range_self x))
      obtain rfl := h.injective hxx'
      exact disjoint_left.1 (h.neck_disjoint hij) hx' hx
    have hopen : IsOpen (c j '' ((c i).source ∩ (c j).source)) :=
      (c j).isOpen_image_of_subset_source ((c i).open_source.inter (c j).open_source)
        inter_subset_right
    rw [← image_subset_iff, ← interior_closedBall _ one_ne_zero]
    exact hopen.subset_interior_iff.2 key
  have hS : IsPreconnected (c i).source := by
    rw [← (c i).symm_image_target_eq_source, h.cap_target]
    exact (convex_ball _ _).isPreconnected.image _
      ((c i).continuousOn_symm.mono (h.cap_target i).ge)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _
      ((c i).open_source.inter (c j).open_source) (h.isClosed_unitBall j).isOpen_compl
      (fun q hq => or_iff_not_imp_right.2 fun hqj => ⟨hq, (not_not.1 hqj).1⟩)
      (eq_empty_of_forall_notMem fun q hq =>
        hq.2.2 ⟨hq.2.1.2, ball_subset_closedBall (hout hij hq.2.1)⟩) with hs | hs
  · obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (zero_le_one (α := ℝ))
    have hv' : v ∈ (c i).target := by
      rw [h.cap_target, mem_ball_zero_iff, hv]
      exact h.one_lt
    have := hout hij.symm (hs ((c i).map_target hv')).symm
    rw [mem_preimage, (c i).right_inv hv', mem_ball_zero_iff, hv] at this
    exact absurd this (lt_irrefl _)
  · exact disjoint_left.2 fun q hqi hqj =>
      hs hqi ⟨hqj, ball_subset_closedBall (hout hij ⟨hqi, hqj⟩)⟩

/-- On a compact manifold there are finitely many necks. -/
theorem finite [CompactSpace M] (h : IsCapped ρ e φ c) : Finite ι := by
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (zero_le_one (α := ℝ))
  have hv' (i : ι) : v ∈ (e i).target := by
    rw [h.neck_target, mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hv, not_le]
    exact ⟨h.one_lt, inv_lt_one_of_one_lt₀ h.one_lt⟩
  obtain ⟨t, ht⟩ := (isClosed_frontier (s := (K : Set M))).isCompact.elim_finite_subcover
    (fun i => (e i).source) (fun i => (e i).open_source)
    (h.frontier_eq.trans_subset (iUnion_mono fun i => inter_subset_left))
  refine Finite.of_finite_univ (t.finite_toSet.subset fun i _ => ?_)
  have hi : (e i).symm v ∈ frontier (K : Set M) := by
    rw [h.frontier_eq]
    refine mem_iUnion.2 ⟨i, (e i).map_target (hv' i), ?_⟩
    rw [mem_preimage, (e i).right_inv (hv' i), mem_sphere_zero_iff_norm, hv]
  obtain ⟨j, hj, hij⟩ := mem_iUnion₂.1 (ht hi)
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (h.neck_disjoint hne) ((e i).map_target (hv' i)) hij
  exact hj

/-- Surgery on a compact manifold gives a compact manifold. -/
theorem compactSpace [CompactSpace M] (h : IsCapped ρ e φ c) : CompactSpace N := by
  have := h.finite
  obtain ⟨r, h1r, hrρ⟩ := exists_between h.one_lt
  have hsub (i : ι) : closedBall 0 r ⊆ (c i).target := by
    rw [h.cap_target]
    exact closedBall_subset_ball hrρ
  set A : Set M := closure (K : Set M) \ ⋃ i, (e i).source ∩ e i ⁻¹' ball 0 r with hA
  have hAK : A ⊆ K := by
    rintro x ⟨hx, hx'⟩
    by_contra hxK
    have : x ∈ frontier (K : Set M) := by
      rw [frontier, K.isOpen.interior_eq]
      exact ⟨hx, hxK⟩
    rw [h.frontier_eq] at this
    obtain ⟨i, hi, hi1⟩ := mem_iUnion.1 this
    refine hx' (mem_iUnion.2 ⟨i, hi, ?_⟩)
    rw [mem_preimage, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hi1]
    exact h1r
  have hAc : IsCompact (Subtype.val ⁻¹' A : Set K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isClosed_closure.sdiff (isOpen_iUnion fun i =>
      (e i).isOpen_inter_preimage isOpen_ball)).isCompact (by simpa using hAK)
  refine ⟨((hAc.image h.isLocalDiffeomorph.contMDiff.continuous).union
    (isCompact_iUnion fun i => (isCompact_closedBall 0 r).image_of_continuousOn
      ((c i).continuousOn_symm.mono (hsub i)))).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  by_cases hq : q ∈ range φ
  · obtain ⟨x, rfl⟩ := hq
    by_cases hx' : (x : M) ∈ ⋃ i, (e i).source ∩ e i ⁻¹' ball 0 r
    · obtain ⟨i, hi, hir⟩ := mem_iUnion.1 hx'
      obtain ⟨h1, h2⟩ := h.cap_eq i x hi
      refine .inr (mem_iUnion.2 ⟨i, e i x, ball_subset_closedBall hir, ?_⟩)
      rw [← h2, (c i).left_inv h1]
    · exact .inl (mem_image_of_mem _ ⟨subset_closure x.2, hx'⟩)
  · obtain ⟨i, hi, hi1⟩ := h.exists_ball hq
    exact .inr (mem_iUnion.2 ⟨i, c i q, mem_closedBall_zero_iff.2 (hi1.trans h1r.le),
      (c i).left_inv hi⟩)

/-- A point of the new manifold has a counterpart in every other manifold that is obtained by the
same surgery. -/
theorem exists_counterpart (h : IsCapped ρ e φ c) (h' : IsCapped ρ e φ' c') (q : N) :
    ∃ q', (∀ x, φ x = q → φ' x = q') ∧
      ∀ i, q ∈ (c i).source → q' ∈ (c' i).source ∧ c' i q' = c i q := by
  by_cases hq : q ∈ range φ
  · obtain ⟨x, rfl⟩ := hq
    refine ⟨φ' x, fun y hy => congrArg φ' (h.injective hy), fun i hi => ?_⟩
    obtain ⟨y, hy, hxy, hyi⟩ := h.exists_neck_point hi ((h.mem_range_iff hi).1 (mem_range_self x))
    obtain rfl := h.injective hxy
    exact hyi ▸ h'.cap_eq i y hy
  · obtain ⟨i, hi, -⟩ := h.exists_ball hq
    have hi' : c i q ∈ (c' i).target := by
      rw [h'.cap_target, ← h.cap_target i]
      exact (c i).map_source hi
    refine ⟨(c' i).symm (c i q), fun x hxq => absurd ⟨x, hxq⟩ hq, fun j hj => ?_⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h.disjoint_caps hij) hi hj
    exact ⟨(c' i).map_target hi', (c' i).right_inv hi'⟩

/-- The passage from one result of the surgery to another is smooth. -/
theorem contMDiff_counterpart (h : IsCapped ρ e φ c) (h' : IsCapped ρ e φ' c') {f : N → N'}
    (hf : ∀ q, (∀ x, φ x = q → φ' x = f q) ∧
      ∀ i, q ∈ (c i).source → f q ∈ (c' i).source ∧ c' i (f q) = c i q) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
  intro q
  by_cases hq : q ∈ range φ
  · obtain ⟨x, rfl⟩ := hq
    exact (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorph x)
      (h'.isLocalDiffeomorph x) (.of_forall fun y => ((hf _).1 y rfl).symm)).contMDiffAt
  · obtain ⟨i, hi, -⟩ := h.exists_ball hq
    have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ((c' i).symm ∘ c i) (c i).source :=
      (contMDiffOn_symm_of_mem_maximalAtlas (h'.cap_mem i)).comp
        (contMDiffOn_of_mem_maximalAtlas (h.cap_mem i)) fun q hq => by
          rw [mem_preimage, h'.cap_target, ← h.cap_target i]
          exact (c i).map_source hq
    refine (hsm.congr fun q hq => ?_).contMDiffAt ((c i).open_source.mem_nhds hi)
    rw [Function.comp_apply, ← ((hf q).2 i hq).2, (c' i).left_inv ((hf q).2 i hq).1]

/-- The manifold after the surgery is determined up to diffeomorphism by the necks and the part that
is kept. -/
theorem exists_diffeomorph (h : IsCapped ρ e φ c) (h' : IsCapped ρ e φ' c') :
    ∃ ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', (∀ x, ψ (φ x) = φ' x) ∧
      ∀ i, ∀ q ∈ (c i).source, ψ q ∈ (c' i).source ∧ c' i (ψ q) = c i q := by
  choose f hf using h.exists_counterpart h'
  choose g hg using h'.exists_counterpart h
  have hgf (q : N) : g (f q) = q := by
    by_cases hq : q ∈ range φ
    · obtain ⟨x, rfl⟩ := hq
      exact ((hg _).1 x ((hf _).1 x rfl)).symm
    · obtain ⟨i, hi, -⟩ := h.exists_ball hq
      have h1 := (hf q).2 i hi
      have h2 := (hg (f q)).2 i h1.1
      exact (c i).injOn h2.1 hi (h2.2.trans h1.2)
  have hfg (q : N') : f (g q) = q := by
    by_cases hq : q ∈ range φ'
    · obtain ⟨x, rfl⟩ := hq
      exact ((hf _).1 x ((hg _).1 x rfl)).symm
    · obtain ⟨i, hi, -⟩ := h'.exists_ball hq
      have h1 := (hg q).2 i hi
      have h2 := (hf (g q)).2 i h1.1
      exact (c' i).injOn h2.1 hi (h2.2.trans h1.2)
  exact ⟨⟨⟨f, g, hgf, hfg⟩, h.contMDiff_counterpart h' hf, h'.contMDiff_counterpart h hg⟩,
    fun x => ((hf _).1 x rfl).symm, fun i q hq => (hf q).2 i hq⟩

end Published5.RicciSurgery.IsCapped

namespace Published5.CappedCylinder

open RicciSurgery

/-- Three-space is obtained from the outer half of the cylinder by gluing in a ball. -/
theorem isCapped_cylinder {ρ : ℝ} (hρ : 1 < ρ) :
    IsCapped ρ (fun _ : Unit => neck ρ) outerVal fun _ => cap ρ where
  one_lt := hρ
  neck_mem _ := neck_mem_maximalAtlas
  neck_target _ := neck_target (zero_lt_one.trans hρ)
  neck_disjoint _ _ h := absurd rfl h
  neck_inter _ _ _ := Iff.rfl
  frontier_eq := (frontier_outer hρ).trans (Set.iUnion_const _).symm
  isLocalDiffeomorph := isLocalDiffeomorph_outerVal
  injective := outerVal_injective
  cap_mem _ := cap_mem_maximalAtlas
  cap_target _ := rfl
  cap_eq _ _ hx := ⟨outerVal_mem_cap hx, rfl⟩
  compl_range := (compl_range_eq_cap hρ).trans (Set.iUnion_const _).symm

end Published5.CappedCylinder

namespace Published5.RicciSurgery

open scoped Manifold ContDiff
open Set Metric TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The surgery can be done for every countable family of disjoint necks and every open part that
contains their outer halves and ends at their middle spheres. -/
theorem exists_capped {ι : Type*} [Countable ι] {ρ : ℝ} (hρ : 1 < ρ)
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (het : ∀ i, (e i).target = ball 0 ρ \ closedBall 0 ρ⁻¹)
    (hd : Pairwise fun i j => Disjoint (e i).source (e j).source) {K : Opens M}
    (hK : ∀ i, ∀ x ∈ (e i).source, x ∈ K ↔ 1 < ‖e i x‖)
    (hf : frontier (K : Set M) = ⋃ i, (e i).source ∩ e i ⁻¹' sphere 0 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (φ : K → N)
      (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))), IsCapped ρ e φ c :=
  exists_isCapped hρ he het hd hK hf

/-- If `M` is cut along the unit sphere in some coordinates `f` and
the outside is kept, then gluing in a ball gives `M` back. -/
theorem exists_isCapped_self {ρ : ℝ} (hρ : 1 < ρ)
    {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hfρ : ball 0 ρ ⊆ f.target) :
    ∃ (K : Opens M) (e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      (K : Set M)ᶜ = f.symm '' closedBall 0 1 ∧
        IsCapped ρ (fun _ : Unit => e) (Subtype.val : K → M) fun _ => c := by
  obtain ⟨K, e, c, hK, -, -, h⟩ := exists_isCapped_restrict Unit hρ hf hfρ
  exact ⟨K, e, c, hK, h⟩

/-- A closed example: the three-sphere is cut along a two-sphere. -/
theorem exists_isCapped_sphere :
    ∃ (K : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e c : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3))), (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≠ univ ∧
      IsCapped 2 (fun _ : Unit => e) (Subtype.val : K → _) fun _ => c := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨K, e, c, hK, h⟩ := exists_isCapped_self one_lt_two
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) v) (by
      rw [show (chartAt (EuclideanSpace ℝ (Fin 3)) v).target = univ from stereographic'_target _]
      exact subset_univ _)
  refine ⟨K, e, c, fun hu => ?_, h⟩
  rw [hu, compl_univ, eq_comm, image_eq_empty] at hK
  exact (nonempty_closedBall.2 zero_le_one).ne_empty hK

end Published5.RicciSurgery
