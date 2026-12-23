import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Local homology at the points of a manifold

Modulo the chains missing a point, the cycles of the dimension of a manifold are the multiples of
one of them, which serves for all nearby points as well, and below the dimension every cycle is
null.
-/

noncomputable section

open Metric Set Module Filter
open scoped Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X}

lemma IsCycleAway.zsmul {z : singularChains X n} (hz : IsCycleAway A z) (k : ℤ) :
    IsCycleAway A (k • z) := by
  rw [IsCycleAway, map_zsmul]
  exact zsmul_mem hz k

lemma IsCycleAway.sub {z w : singularChains X n} (hz : IsCycleAway A z) (hw : IsCycleAway A w) :
    IsCycleAway A (z - w) := by
  rw [IsCycleAway, map_sub]
  exact sub_mem hz hw

/-- A multiple of a chain that is null away from a set is so. -/
theorem IsNullAway.zsmul {z : singularChains X n} (hz : IsNullAway A z) (k : ℤ) :
    IsNullAway A (k • z) := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨k • a, by rw [map_zsmul, ← zsmul_sub]; exact zsmul_mem ha k⟩

section Euclidean

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Below the dimension a cycle modulo the chains missing a point is null. -/
theorem isNullAway_singleton_of_ne {x : E} {i : ℕ} (hE : finrank ℝ E ≠ 0)
    (hi : i + 1 ≠ finrank ℝ E) {z : singularChains E (i + 1)} (hz : IsCycleAway {x} z) :
    IsNullAway {x} z := by
  obtain ⟨v, hv, hvz⟩ := exists_boundary_eq_of_punctured hE hi
    (isCycleAway_succ.1 hz) (singularBoundary_mem_reducedCycles z)
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_cycle (z := z - v) (by rw [map_sub, hvz, sub_self])
  exact ⟨a, by rwa [ha, sub_sub_cancel]⟩

omit [FiniteDimensional ℝ E] in
/-- A cycle modulo the chains missing a point may be moved off any bounded set containing it. -/
theorem exists_isCycleAway_isNullAway_sub {K : Set E} (hK : Bornology.IsBounded K) {x : E}
    (hx : x ∈ K) {i : ℕ} {z : singularChains E (i + 1)} (hz : IsCycleAway {x} z) :
    ∃ z', IsCycleAway K z' ∧ IsNullAway {x} (z - z') := by
  obtain ⟨R, hR, hKR⟩ := hK.subset_closedBall_lt 0 x
  have hout : ∀ y, pushOutward x R y ∈ Kᶜ := fun y hy ↦ by
    have := mem_closedBall.1 (hKR hy)
    rw [dist_pushOutward x hR.le] at this
    linarith [(dist_pos.2 y.2 : 0 < dist (y : E) x)]
  let r : C(↥({x}ᶜ : Set E), ↥({x}ᶜ : Set E)) := ⟨fun y ↦ ⟨pushOutward x R y, fun h ↦
      hout y ((show pushOutward x R y = x from h).symm ▸ hx)⟩,
    (pushOutward x R).continuous.subtype_mk _⟩
  have hr : r.Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun p ↦ ⟨(p.2 : E) + ((1 - (p.1 : ℝ)) * (R / ‖(p.2 : E) - x‖)) •
        ((p.2 : E) - x), notMem_of_convex (convex_singleton x) rfl p.2.2 (by
          have := sub_nonneg.2 p.1.2.2
          positivity)⟩
              continuous_toFun := ?_
              map_zero_left := fun y ↦ Subtype.ext (by simp [r, pushOutward])
              map_one_left := fun y ↦ Subtype.ext (by simp) }⟩
    have := continuous_inv_norm_sub (x := x) (S := {x}ᶜ) (fun h ↦ h rfl)
    have h2 := this.comp (continuous_snd (X := unitInterval))
    simp only [Function.comp_def] at h2
    simp only [div_eq_mul_inv]
    exact Continuous.subtype_mk (by fun_prop) _
  obtain ⟨y, hy⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
  have hyc : y ∈ reducedCycles ↥({x}ᶜ : Set E) i :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles z)
  have h0 : reducedClass (reducedCyclesMap r i ⟨y, hyc⟩) =
      reducedClass (⟨y, hyc⟩ : reducedCycles _ i) := by
    rw [← reducedMap_reducedClass, reducedMap_eq_of_homotopic hr, reducedMap_id]
  rw [← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at h0
  obtain ⟨w, hw⟩ := h0
  have hw' : singularBoundary _ i w = Canon.pushChain r i y - y := hw
  refine ⟨z + pushChain (subtypeInclusion _) (i + 1) w, ?_, ?_⟩
  · rw [isCycleAway_succ, map_add, ← pushChain_singularBoundary, hw', map_sub, hy,
      add_sub_cancel, ← pushChain_comp]
    exact pushChain_mem _ hout _
  · rw [sub_add_cancel_left]
    exact isNullAway_of_mem (neg_mem (pushChain_mem _ (fun u ↦ u.2) _))

/-- Modulo the chains missing a point, the cycles of the dimension are the multiples of one. -/
theorem exists_forall_isNullAway_zsmul_sub {m : ℕ} (hE : finrank ℝ E = m + 1) (x : E) :
    ∃ g : singularChains E (m + 1), IsCycleAway {x} g ∧
      ∀ z, IsCycleAway {x} z → ∃ k : ℤ, IsNullAway {x} (z - k • g) := by
  obtain ⟨e⟩ := (reducedHomology_sphere m E hE).1
  obtain ⟨c, hc⟩ := reducedClass_surjective (reducedMap (puncturedSphereMap x) m (e.symm 1))
  let ι := pushChain (subtypeInclusion ({x}ᶜ : Set E)) (n := m)
  have hι : ι c.1 ∈ reducedCycles E m := pushChain_mem_reducedCycles _ c.2
  have := subsingleton_reducedHomology_of_contractible (X := E) (n := m)
  obtain ⟨g, hg⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨ι c.1, hι⟩ : reducedCycles E m)) 0)
  refine ⟨g, ?_, fun z hz ↦ ?_⟩
  · rw [isCycleAway_succ, hg]
    exact pushChain_mem _ (fun y ↦ y.2) _
  obtain ⟨y, hy⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
  have hyc : y ∈ reducedCycles ↥({x}ᶜ : Set E) m :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles z)
  obtain ⟨u, hu⟩ := surjective_reducedMap_puncturedSphereMap x m (reducedClass ⟨y, hyc⟩)
  have hk : reducedClass (⟨y, hyc⟩ : reducedCycles _ m) = e u • reducedClass c := by
    rw [hc, ← hu, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one, e.symm_apply_apply]
  rw [← map_zsmul, ← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at hk
  obtain ⟨w, hw⟩ := hk
  have hw' : singularBoundary _ m w = y - e u • c.1 := hw
  have hcyc : singularBoundary E m
      (z - e u • g - pushChain (subtypeInclusion _) (m + 1) w) = 0 := by
    rw [map_sub, map_sub, map_zsmul, ← pushChain_singularBoundary, hw', map_sub, map_zsmul, hy,
      hg, sub_self]
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_cycle hcyc
  refine ⟨e u, a, ?_⟩
  rw [ha, sub_sub_cancel]
  exact pushChain_mem _ (fun p ↦ p.2) _

/-- A compact convex set carries one cycle modulo the chains missing it whose multiples are, at
each of its points, all cycles of the dimension modulo the chains missing the point. -/
theorem exists_generator_of_convex {m : ℕ} (hE : finrank ℝ E = m + 1) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) {x : E} (hx : x ∈ K) :
    ∃ g : singularChains E (m + 1), IsCycleAway K g ∧
      ∀ y ∈ K, ∀ z, IsCycleAway {y} z → ∃ k : ℤ, IsNullAway {y} (z - k • g) := by
  obtain ⟨g₀, hg₀, hgen⟩ := exists_forall_isNullAway_zsmul_sub hE x
  obtain ⟨g, hg, hgg⟩ := exists_isCycleAway_isNullAway_sub hKc.isBounded hx hg₀
  refine ⟨g, hg, fun y hy z hz ↦ ?_⟩
  obtain ⟨z', hz', hzz⟩ := exists_isCycleAway_isNullAway_sub hKc.isBounded hy hz
  obtain ⟨k, hk⟩ := hgen z' (hz'.mono (singleton_subset_iff.2 hx))
  have hx' : IsNullAway {x} (z' - k • g) := by
    obtain ⟨a, ha⟩ := hgg
    obtain ⟨b, hb⟩ := hk
    refine ⟨b + k • a, ?_⟩
    have := add_mem hb (zsmul_mem ha k)
    rw [zsmul_sub, zsmul_sub] at this
    rw [map_add, map_zsmul]
    convert this using 1
    abel
  refine ⟨k, ?_⟩
  have := hzz.add ((hx'.of_singleton hK hKc hx (hz'.sub (hg.zsmul k))).mono
    (singleton_subset_iff.2 hy))
  rwa [sub_add_sub_cancel] at this

/-- Modulo the chains missing a point, the cycles of the dimension have no torsion. -/
theorem isNullAway_of_zsmul_euclidean {m : ℕ} (hE : finrank ℝ E = m + 1) {x : E}
    {z : singularChains E (m + 1)} (hz : IsCycleAway {x} z) {k : ℤ} (hk : k ≠ 0)
    (h : IsNullAway {x} (k • z)) : IsNullAway {x} z := by
  obtain ⟨e⟩ := (reducedHomology_sphere m E hE).1
  let f : C(↥({x}ᶜ : Set E), sphere (0 : E) 1) := (unitSphereRetraction E).comp
    ⟨fun y ↦ ⟨(y : E) - x, sub_ne_zero.2 y.2⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have hf : f.comp (puncturedSphereMap x) = ContinuousMap.id _ := ContinuousMap.ext fun u ↦
    Subtype.ext (by simp [f, puncturedSphereMap, mem_sphere_zero_iff_norm.1 u.2])
  obtain ⟨y, hy⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
  have hyc : y ∈ reducedCycles ↥({x}ᶜ : Set E) m :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles z)
  obtain ⟨a, ha⟩ := h
  obtain ⟨v, hv⟩ := exists_pushChain_eq ha
  have hdv : singularBoundary _ m v = k • y := by
    refine ((chainRestriction_pushChain ({x}ᶜ : Set E) _).symm.trans ?_).trans
      (chainRestriction_pushChain ({x}ᶜ : Set E) _)
    rw [pushChain_singularBoundary, hv, map_sub, singularBoundary_boundary, sub_zero, map_zsmul,
      ← hy, ← map_zsmul]
  have hcls : k • reducedClass (⟨y, hyc⟩ : reducedCycles _ m) = 0 := by
    rw [← map_zsmul]
    exact reducedClass_eq_zero.2 ⟨v, hdv⟩
  obtain ⟨u, hu⟩ := surjective_reducedMap_puncturedSphereMap x m (reducedClass ⟨y, hyc⟩)
  have hu0 : k • u = 0 := by
    rw [← hu, ← map_zsmul] at hcls
    simpa [← reducedMap_comp, hf, reducedMap_id] using congrArg (reducedMap f m) hcls
  have hu' : u = 0 := e.injective (by
    have := congrArg e hu0
    rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at this
    rw [map_zero]
    exact this.resolve_left hk)
  rw [hu', map_zero, eq_comm, reducedClass_eq_zero] at hu
  obtain ⟨w, hw⟩ := hu
  have hcyc : singularBoundary E m (z - pushChain (subtypeInclusion _) (m + 1) w) = 0 := by
    rw [map_sub, ← pushChain_singularBoundary, show singularBoundary _ m w = y from hw, hy,
      sub_self]
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_cycle hcyc
  refine ⟨b, ?_⟩
  rw [hb, sub_sub_cancel]
  exact pushChain_mem _ (fun p ↦ p.2) _

end Euclidean

section Manifold

variable {m : ℕ} [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

/-- Being null away from a point is an open condition on the point. -/
theorem IsNullAway.eventually_singleton {z : singularChains X n} {x : X} (h : IsNullAway {x} z) :
    ∀ᶠ y in 𝓝 x, IsNullAway {y} z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨C, hC, hCx, hzC⟩ := exists_isCompact_chainsWithin ha
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hx ↦ hCx hx rfl] with y hy
  exact ⟨a, chainsWithin_mono (fun p hp (e : p = y) ↦ hy (e ▸ hp)) hzC⟩

variable (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))))

/-- The chart as a map on its source. -/
private def chartMap : C(φ.source, EuclideanSpace ℝ (Fin (m + 1))) :=
  (subtypeInclusion φ.target).comp
    (φ.toHomeomorphSourceTarget : C(φ.source, φ.target))

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] in
private theorem mapsTo_chartMap {y : X} (hy : y ∈ φ.source) :
    MapsTo (chartMap φ) ((Subtype.val : φ.source → X) ⁻¹' {y})ᶜ {φ y}ᶜ :=
  fun p hp h ↦ hp (φ.injOn p.2 hy h)

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] in
/-- A chain of a chart that is null away from a point in the coordinates is so in the manifold. -/
private theorem isNullAway_of_chart {y : X} (hy : y ∈ φ.source) {c : singularChains φ.source n}
    (hc : IsCycleAway ((Subtype.val : φ.source → X) ⁻¹' {y}) c)
    (h : IsNullAway {φ y} (pushChain (chartMap φ) n c)) :
    IsNullAway {y} (pushChain (subtypeInclusion φ.source) n c) := by
  let e : C(φ.source, φ.target) := φ.toHomeomorphSourceTarget
  let g : C(φ.target, φ.source) := φ.toHomeomorphSourceTarget.symm
  have hback : IsNullAway ((Subtype.val : φ.target → _) ⁻¹' {φ y}) (pushChain e n c) := by
    refine IsNullAway.of_pushChain isClosed_singleton
      (singleton_subset_iff.2 (by rw [φ.open_target.interior_eq]; exact φ.map_source hy))
      (hc.pushChain e fun p hp ↦ mapsTo_chartMap φ hy hp) ?_
    rwa [← pushChain_comp]
  have hnull := hback.pushChain g (B := (Subtype.val : φ.source → X) ⁻¹' {y}) fun p hp h ↦ hp (by
    show (p : EuclideanSpace ℝ (Fin (m + 1))) = φ y
    rw [← φ.right_inv p.2]
    exact congrArg φ h)
  rw [← pushChain_comp, show g.comp e = ContinuousMap.id _ from
    ContinuousMap.ext φ.toHomeomorphSourceTarget.symm_apply_apply, pushChain_id] at hnull
  exact hnull.pushChain (subtypeInclusion φ.source) fun p hp ↦ hp

/-- Below the dimension every cycle modulo the chains missing a point of a manifold is null. -/
theorem isNullAway_singleton_of_manifold {i : ℕ} (hi : i ≠ m) {y : X}
    {z : singularChains X (i + 1)} (hz : IsCycleAway {y} z) : IsNullAway {y} z := by
  let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1))) y
  have hy : y ∈ φ.source := mem_chart_source _ y
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := φ.source) isClosed_singleton
    (singleton_subset_iff.2 (by rwa [φ.open_source.interior_eq])) hz
  have := hzc.add (isNullAway_of_chart φ hy hc (isNullAway_singleton_of_ne (by simp) (by simp [hi])
    (hc.pushChain _ (mapsTo_chartMap φ hy))))
  rwa [sub_add_cancel] at this

/-- Near every point one chain generates the cycles of the dimension modulo the chains missing
any one point. -/
theorem exists_nhds_generator (x : X) :
    ∃ K ∈ 𝓝 x, ∃ g : singularChains X (m + 1), IsCycleAway K g ∧
      ∀ y ∈ K, ∀ z, IsCycleAway {y} z → ∃ k : ℤ, IsNullAway {y} (z - k • g) := by
  let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1))) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx))
  set A := closedBall (φ x) r
  obtain ⟨g₀, hg₀, hgen⟩ := exists_generator_of_convex (K := A) finrank_euclideanSpace_fin
    (convex_closedBall _ _) (isCompact_closedBall _ _) (mem_closedBall_self hr.le)
  obtain ⟨g₁, hg₁, hgg⟩ := exists_pushChain_isNullAway_sub (U := φ.target) isClosed_closedBall
    (by rwa [φ.open_target.interior_eq]) hg₀
  let g : singularChains φ.source (m + 1) :=
    pushChain (φ.toHomeomorphSourceTarget.symm : C(φ.target, φ.source)) _ g₁
  let K : Set X := φ.source ∩ φ ⁻¹' A
  have hgc : IsCycleAway ((Subtype.val : φ.source → X) ⁻¹' K) g :=
    hg₁.pushChain _ fun p hp h ↦ hp (by
      show (p : EuclideanSpace ℝ (Fin (m + 1))) ∈ A
      rw [← φ.right_inv p.2]
      exact h.2)
  have hK : K ∈ 𝓝 x := Filter.inter_mem (φ.open_source.mem_nhds hx)
    ((φ.continuousAt hx).preimage_mem_nhds (closedBall_mem_nhds _ hr))
  have hgK : IsCycleAway K (pushChain (subtypeInclusion φ.source) (m + 1) g) :=
    hgc.pushChain (subtypeInclusion φ.source) (B := K) fun p hp ↦ hp
  refine ⟨K, hK, pushChain (subtypeInclusion φ.source) (m + 1) g, hgK, fun y hy z hz ↦ ?_⟩
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := φ.source) isClosed_singleton
    (singleton_subset_iff.2 (by rw [φ.open_source.interior_eq]; exact hy.1)) hz
  obtain ⟨k, hk⟩ := hgen (φ y) hy.2 _ (hc.pushChain _ (mapsTo_chartMap φ hy.1))
  have hg' : pushChain (chartMap φ) _ g = pushChain (subtypeInclusion φ.target) _ g₁ := by
    rw [← pushChain_comp, show (chartMap φ).comp
        (φ.toHomeomorphSourceTarget.symm : C(φ.target, φ.source)) = subtypeInclusion φ.target from
      ContinuousMap.ext fun p ↦ φ.right_inv p.2]
  have hnull : IsNullAway {φ y} (pushChain (chartMap φ) _ (c - k • g)) := by
    obtain ⟨a, ha⟩ := hgg.mono (singleton_subset_iff.2 (show φ y ∈ A from hy.2))
    obtain ⟨b, hb⟩ := hk
    refine ⟨b + k • a, ?_⟩
    rw [map_sub (pushChain (chartMap φ) _), map_zsmul, hg', map_add, map_zsmul]
    have := add_mem hb (zsmul_mem ha k)
    rw [zsmul_sub, zsmul_sub] at this
    convert this using 1
    abel
  refine ⟨k, ?_⟩
  have := hzc.add (isNullAway_of_chart φ hy.1
    (hc.sub ((hgc.mono (preimage_mono (singleton_subset_iff.2 hy))).zsmul k)) hnull)
  rw [map_sub, map_zsmul, sub_add_sub_cancel] at this
  exact this

/-- Modulo the chains missing a point of a manifold, the cycles of the dimension have no
torsion. -/
theorem isNullAway_of_zsmul {y : X} {z : singularChains X (m + 1)} (hz : IsCycleAway {y} z)
    {k : ℤ} (hk : k ≠ 0) (h : IsNullAway {y} (k • z)) : IsNullAway {y} z := by
  let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1))) y
  have hy : y ∈ φ.source := mem_chart_source _ y
  have hint : ({y} : Set X) ⊆ interior φ.source :=
    singleton_subset_iff.2 (by rwa [φ.open_source.interior_eq])
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub isClosed_singleton hint hz
  have hkc : IsNullAway {y} (pushChain (subtypeInclusion φ.source) (m + 1) (k • c)) := by
    obtain ⟨a, ha⟩ := hzc
    obtain ⟨b, hb⟩ := h
    refine ⟨b - k • a, ?_⟩
    rw [map_sub, map_zsmul, map_zsmul]
    convert sub_mem hb (zsmul_mem ha k) using 1
    rw [zsmul_sub, zsmul_sub]
    abel
  have hnull := (IsNullAway.of_pushChain isClosed_singleton hint (hc.zsmul k) hkc).pushChain
    (chartMap φ) (mapsTo_chartMap φ hy)
  rw [map_zsmul] at hnull
  have := hzc.add (isNullAway_of_chart φ hy hc (isNullAway_of_zsmul_euclidean (by simp)
    (hc.pushChain _ (mapsTo_chartMap φ hy)) hk hnull))
  rwa [sub_add_cancel] at this

end Manifold

end Canon

end
