import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanPair
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Top homology of manifolds modulo the chains missing a compact set

On a topological `n`-manifold every cycle of degree at least `n` modulo the chains missing a
compact set is null there, as soon as, in degree `n`, it is null at every point of the set; being
null at a point is locally constant.
-/

noncomputable section

open Set Module

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M]

/-- A compact set inside the domain of a chart is exact from the dimension on. -/
theorem isTopExact_of_subset_source (hE : finrank ℝ E ≠ 0) (φ : OpenPartialHomeomorph M E)
    {A : Set M} (hA : IsCompact A) (hAφ : A ⊆ φ.source) : IsTopExact (finrank ℝ E) A := by
  intro i z hi hz hloc
  let e := φ.toHomeomorphSourceTarget
  let f : C(φ.source, E) := (subtypeInclusion φ.target).comp (e : C(φ.source, φ.target))
  let g : C(φ.target, φ.source) := (e.symm : C(φ.target, φ.source))
  have hint : A ⊆ interior φ.source := by rwa [φ.open_source.interior_eq]
  obtain ⟨z', hz'c, hz'⟩ := exists_pushChain_isNullAway_sub hA.isClosed hint hz
  let A' : Set E := φ '' A
  have hA' : IsCompact A' := hA.image_of_continuousOn (φ.continuousOn.mono hAφ)
  have hA't : A' ⊆ φ.target := image_subset_iff.2 fun y hy ↦ φ.map_source (hAφ hy)
  have hf : Set.MapsTo f (((↑) : φ.source → M) ⁻¹' A)ᶜ A'ᶜ := by
    rintro y hy ⟨a, ha, hay⟩
    exact hy (φ.injOn (hAφ ha) y.2 hay ▸ ha : (y : M) ∈ A)
  have hpt : ∀ x ∈ A, Set.MapsTo f (((↑) : φ.source → M) ⁻¹' {x})ᶜ {φ x}ᶜ := fun x hx y hy h ↦
    hy (φ.injOn y.2 (hAφ hx) h)
  have key := isTopExact_of_isCompact hE hA' i (pushChain f i z') hi (hz'c.pushChain f hf) (by
    rintro e' _ ⟨x, hx, rfl⟩
    refine IsNullAway.pushChain f (hpt x hx) (IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (hint hx))
      (hz'c.mono (preimage_mono (singleton_subset_iff.2 hx))) ?_)
    have := (hloc e' x hx).sub (hz'.mono (singleton_subset_iff.2 hx))
    rwa [sub_sub_cancel] at this)
  have hback : IsNullAway (((↑) : φ.target → E) ⁻¹' A')
      (pushChain (e : C(φ.source, φ.target)) i z') := by
    refine IsNullAway.of_pushChain hA'.isClosed (by rwa [φ.open_target.interior_eq])
      (hz'c.pushChain (e : C(φ.source, φ.target)) fun y hy ↦ hf hy) ?_
    rwa [← pushChain_comp]
  have hnull := hback.pushChain g (B := ((↑) : φ.source → M) ⁻¹' A) fun y hy hga ↦
    hy (show (y : E) ∈ A' from ⟨(g y : M), hga, φ.right_inv y.2⟩)
  rw [← pushChain_comp,
    show g.comp (e : C(φ.source, φ.target)) = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply, pushChain_id] at hnull
  have := hz'.add (hnull.pushChain (subtypeInclusion φ.source) (B := A) fun y hy ↦ hy)
  rwa [sub_add_cancel] at this

omit [FiniteDimensional ℝ E] in
/-- Modulo the chains missing the chart image of a compact convex set, a cycle of positive degree
that is null away from one point of the image is null. -/
theorem isNullAway_symm_image_of_singleton (φ : OpenPartialHomeomorph M E) {A' : Set E}
    (hconv : Convex ℝ A') (hA' : IsCompact A') (hrt : A' ⊆ φ.target) {i : ℕ}
    {z : singularChains M (i + 1)} (hzA : IsCycleAway (φ.symm '' A') z) {y : M}
    (hy : y ∈ φ.symm '' A') (hnull : IsNullAway {y} z) : IsNullAway (φ.symm '' A') z := by
  let A : Set M := φ.symm '' A'
  have hA : IsCompact A := hA'.image_of_continuousOn (φ.continuousOn_symm.mono hrt)
  have hAφ : A ⊆ φ.source := image_subset_iff.2 fun y hy ↦ φ.map_target (hrt hy)
  have hAmem : ∀ y ∈ A, φ y ∈ A' := by
    rintro _ ⟨a, ha, rfl⟩
    rwa [φ.right_inv (hrt ha)]
  let e := φ.toHomeomorphSourceTarget
  let f : C(φ.source, E) :=
    (subtypeInclusion φ.target).comp (e : C(φ.source, φ.target))
  let g : C(φ.target, φ.source) := (e.symm : C(φ.target, φ.source))
  have hint : A ⊆ interior φ.source := by rwa [φ.open_source.interior_eq]
  obtain ⟨z', hz'c, hz'⟩ := exists_pushChain_isNullAway_sub hA.isClosed hint hzA
  have hf : MapsTo f (((↑) : φ.source → M) ⁻¹' A)ᶜ A'ᶜ := fun a ha hfa ↦
    ha (show (a : M) ∈ A from ⟨φ a, hfa, φ.left_inv a.2⟩)
  have hpt : ∀ a ∈ A, MapsTo f (((↑) : φ.source → M) ⁻¹' {a})ᶜ {φ a}ᶜ := fun a ha b hb h ↦
    hb (φ.injOn b.2 (hAφ ha) h)
  have hy₁ : IsNullAway {φ y} (pushChain f _ z') := by
    refine IsNullAway.pushChain f (hpt y hy) (IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (hint hy))
      (hz'c.mono (preimage_mono (singleton_subset_iff.2 hy))) ?_)
    have := hnull.sub (hz'.mono (singleton_subset_iff.2 hy))
    rwa [sub_sub_cancel] at this
  have hK := IsNullAway.of_singleton hconv hA' (hAmem y hy) (hz'c.pushChain f hf) hy₁
  have hback : IsNullAway (((↑) : φ.target → E) ⁻¹' A')
      (pushChain (e : C(φ.source, φ.target)) _ z') := by
    refine IsNullAway.of_pushChain hA'.isClosed (by rwa [φ.open_target.interior_eq])
      (hz'c.pushChain (e : C(φ.source, φ.target)) fun b hb ↦ hf hb) ?_
    rwa [← pushChain_comp]
  have hnull' := hback.pushChain g (B := ((↑) : φ.source → M) ⁻¹' A) fun b hb hgb ↦ by
    refine hb (show (b : E) ∈ A' from ?_)
    have := hAmem _ hgb
    rwa [show φ (g b : M) = b from φ.right_inv b.2] at this
  rw [← pushChain_comp,
    show g.comp (e : C(φ.source, φ.target)) = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply, pushChain_id] at hnull'
  have := hz'.add (hnull'.pushChain (subtypeInclusion φ.source) (B := A) fun b hb ↦ hb)
  rwa [sub_add_cancel] at this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every neighbourhood of a point of a chart contains one that is the chart image of a closed
ball. -/
theorem exists_closedBall_subset_target (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {W : Set M} (hW : W ∈ nhds x) :
    ∃ r : ℝ, Metric.closedBall (φ x) r ⊆ φ.target ∧ φ.symm '' Metric.closedBall (φ x) r ⊆ W ∧
      φ.symm '' Metric.closedBall (φ x) r ∈ nhds x := by
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx])))
  refine ⟨r, fun e he ↦ (hrt he).1, image_subset_iff.2 fun e he ↦ (hrt he).2, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hx, (φ.continuousAt hx).preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ hr)] with y hy hy'
  exact ⟨φ y, hy', φ.left_inv hy⟩

/-- Around a point inside a chart, a cycle of the dimension that is null away
from one point of a neighbourhood is so away from every point of it. -/
theorem exists_nhds_isNullAway_iff_of_mem_source {m : ℕ}
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) {x : M} (hx : x ∈ φ.source)
    {z : singularChains M (m + 1)} (hz : IsSingularCycle z) :
    ∃ K ∈ nhds x, ∀ y ∈ K, ∀ y' ∈ K, IsNullAway {y} z → IsNullAway {y'} z := by
  obtain ⟨r, hrt, -, hnhds⟩ := exists_closedBall_subset_target φ hx Filter.univ_mem
  refine ⟨_, hnhds, fun y hy y' hy' hnull ↦ ?_⟩
  refine (isNullAway_symm_image_of_singleton φ (convex_closedBall _ _) (isCompact_closedBall _ _)
    hrt ?_ hy hnull).mono (singleton_subset_iff.2 hy')
  rw [IsCycleAway, show (singularChainComplex M).d (m + 1) (m + 1 - 1) z = 0 from hz]
  exact zero_mem _

/-- A compact subset of a manifold is exact from the dimension on. -/
theorem isTopExact_of_isCompact_manifold {n : ℕ} (hn : n ≠ 0)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {A : Set M} (hA : IsCompact A) :
    IsTopExact n A := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hx : ∀ x : M, ∃ K ∈ nhds x, IsCompact K ∧
      K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := fun x ↦ by
    have : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x))
    exact ⟨K, hK, hKc, hKs⟩
  choose K hK hKc hKs using hx
  obtain ⟨t, -, ht⟩ := hA.elim_nhds_subcover K fun x _ ↦ hK x
  have hex := isTopExact_biUnion (n := n)
    (𝒦 := {A : Set M | IsCompact A ∧
      ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), A ⊆ φ.source})
    (fun A hA ↦ hA.1.isClosed)
    (fun A hA B hB ↦ ⟨hA.1.inter hB.1, hA.2.imp fun φ h ↦ inter_subset_left.trans h⟩)
    (fun A ⟨hA, φ, hAφ⟩ ↦ by
      have := isTopExact_of_subset_source (by rw [hE]; exact hn) φ hA hAφ
      rwa [hE] at this)
    (t.toList.map fun x ↦ K x ∩ A) (by
      simp only [List.mem_map]
      rintro _ ⟨x, -, rfl⟩
      exact ⟨(hKc x).inter_right hA.isClosed, _, inter_subset_left.trans (hKs x)⟩)
  have e : (⋃ B ∈ t.toList.map fun x ↦ K x ∩ A, B) = A := by
    refine subset_antisymm (iUnion₂_subset fun B hB ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hB
      exact inter_subset_right
    · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion₂.2 ⟨K x ∩ A, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, hxy, hy⟩
  rwa [e] at hex

/-- A compact manifold is exact from the dimension on. -/
theorem isTopExact_univ [CompactSpace M] {n : ℕ} (hn : n ≠ 0)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : IsTopExact n (univ : Set M) :=
  isTopExact_of_isCompact_manifold hn isCompact_univ

end Canon

end
