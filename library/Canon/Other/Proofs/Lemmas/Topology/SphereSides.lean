import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereParity
import Mathlib.Topology.Instances.Shrink

/-!
# The sides of a null-homotopic sphere

If a map of the ball into a connected 3-manifold with boundary embeds the rim onto the zero set of
a function which, off a small set, changes sign across a flat surface there, one of the two sides
of the zero set lies in a compact set and off the boundary.

## Main results

* `Canon.exists_side_of_ball`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

universe u

/-- A property which near every point is, off a set with dense complement, constantly true or
constantly false is constant off the set in a connected space. -/
theorem forall_or_forall_of_eventually {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {p : Y → Prop} {S : Set Y} (hd : Dense Sᶜ)
    (h : ∀ y, (∀ᶠ w in 𝓝 y, w ∉ S → p w) ∨ ∀ᶠ w in 𝓝 y, w ∉ S → ¬ p w) :
    (∀ w ∉ S, p w) ∨ ∀ w ∉ S, ¬ p w := by
  set U := {y | ∀ᶠ w in 𝓝 y, w ∉ S → p w}
  set V := {y | ∀ᶠ w in 𝓝 y, w ∉ S → ¬ p w}
  have hdisj : Disjoint U V := by
    refine disjoint_left.2 fun y hy hy' ↦ ?_
    obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.1 (hd y) _ (hy.and hy')
    exact hw.2 hwS (hw.1 hwS)
  have hUc : Uᶜ = V := Set.ext fun y ↦
    ⟨fun hy ↦ (h y).resolve_left hy, fun hy hy' ↦ disjoint_left.1 hdisj hy' hy⟩
  have hU : IsClopen U :=
    ⟨⟨hUc ▸ isOpen_setOfPred_eventually_nhds⟩, isOpen_setOfPred_eventually_nhds⟩
  rcases isClopen_iff.1 hU with hU | hU
  · refine .inr fun w hw ↦ ?_
    have : w ∈ V := hUc ▸ (show w ∉ U from hU ▸ notMem_empty w)
    exact (Eventually.self_of_nhds this) hw
  · exact .inl fun w hw ↦ (Eventually.self_of_nhds (show w ∈ U from hU ▸ mem_univ w)) hw

/-- If a map of the ball into a connected 3-manifold with boundary embeds the sphere onto the zero
set of a function, with flat points off a closed part of it without inner points that separates
nothing locally, a side of the zero set has compact closure and is off the boundary. -/
theorem exists_side_of_ball {Y : Type u} [TopologicalSpace Y] [Small.{0} Y] [PreconnectedSpace Y]
    (hY : IsTopologicalManifoldWithBoundary 3 Y)
    (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) {h : Y → ℝ} (hh : Continuous h)
    (hFS : F '' (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = {y | h y = 0})
    (hF : InjOn F (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {G : Set Y} (hG : G ⊆ {y | h y = 0}) (hGc : IsClosed G) (hGint : interior G = ∅)
    (hGloc : ∀ z ∈ G, ∃ B, IsOpen B ∧ z ∈ B ∧ IsPreconnected (B \ G))
    (hflat : ∀ z, h z = 0 → z ∉ G → ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)),
      z ∈ φ.source ∧ ∀ w ∈ φ.source, SignType.sign (h w) = SignType.sign (φ w 0)) :
    (IsCompact {y | 0 ≤ h y} ∧ ∀ y, 0 < h y → y ∉ manifoldBoundary 3 Y) ∨
      (IsCompact {y | h y ≤ 0} ∧ ∀ y, h y < 0 → y ∉ manifoldBoundary 3 Y) := by
  classical
  set S := {y | h y = 0}
  let e : Y ≃ₜ Shrink.{0} Y := Shrink.homeomorph Y
  obtain ⟨D', C', hC', hD', hloc', hflip'⟩ := exists_parity_set (hY.of_homeomorph e)
    ((⟨e, e.continuous⟩ : C(Y, Shrink.{0} Y)).comp F) (S := e '' S)
    (by rw [← hFS, ← image_comp]; rfl) fun a ha b hb hab ↦ hF ha hb (e.injective hab)
  set D := e ⁻¹' D'
  have hsign : ∀ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)),
      (∀ w ∈ φ.source, SignType.sign (h w) = SignType.sign (φ w 0)) →
      ∀ w ∈ φ.source, (0 < h w ↔ 0 < φ w 0) ∧ (h w < 0 ↔ φ w 0 < 0) ∧ (h w = 0 ↔ φ w 0 = 0) :=
    fun φ hφ w hw ↦ by
      rw [← sign_eq_one_iff, ← sign_eq_neg_one_iff, ← sign_eq_zero_iff (a := h w), hφ w hw,
        sign_eq_one_iff, sign_eq_neg_one_iff, sign_eq_zero_iff]
      simp
  have hside : ∀ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), ∀ z ∈ φ.source,
      φ z 0 = 0 → ∀ U ∈ 𝓝 z, ∀ c : ℝ, c ≠ 0 → ∃ v ∈ U ∩ φ.source, 0 < c * φ v 0 := by
    intro φ z hz hz0 U hU c hc
    have hlim : Tendsto (fun a : ℝ ↦ φ z + a • EuclideanSpace.single 0 c) (𝓝[>] 0) (𝓝 (φ z)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact (show Continuous fun a : ℝ ↦ φ z + a • EuclideanSpace.single 0 c by fun_prop).tendsto'
        0 _ (by simp)
    obtain ⟨a, ⟨haU, hat⟩, ha0⟩ := ((((φ.tendsto_symm hz).comp hlim).eventually_mem hU).and
      (hlim.eventually_mem (φ.open_target.mem_nhds (φ.map_source hz))) |>.and
      self_mem_nhdsWithin).exists
    refine ⟨_, ⟨haU, φ.map_target hat⟩, ?_⟩
    rw [Function.comp_apply, φ.right_inv hat]
    simp [hz0]
    have : 0 < a := ha0
    rw [mul_left_comm]
    exact mul_pos this (mul_self_pos.2 hc)
  have hcont : IsClosed S := isClosed_eq hh continuous_const
  have hSint : interior S = ∅ := by
    refine subset_empty_iff.1 (hGint ▸ interior_maximal (fun z hz ↦ ?_) isOpen_interior)
    by_contra hzG
    have hzS : h z = 0 := (interior_subset (s := S) hz :)
    obtain ⟨φ, hφz, hφ⟩ := hflat z hzS hzG
    obtain ⟨v, ⟨hvS, hvφ⟩, hv⟩ := hside φ z hφz ((hsign φ hφ z hφz).2.2.1 hzS) _
      (isOpen_interior.mem_nhds hz) 1 one_ne_zero
    rw [(hsign φ hφ v hvφ).2.2.1 (interior_subset (s := S) hvS :)] at hv
    simp at hv
  have hoff : ∀ y ∉ S, (∀ᶠ w in 𝓝 y, (w ∈ D ↔ 0 < h w) ↔ (y ∈ D ↔ 0 < h y)) := fun y hy ↦ by
    have h1 : ∀ᶠ w in 𝓝 y, 0 < h w ↔ 0 < h y := by
      rcases lt_or_gt_of_ne hy with hy0 | hy0
      · filter_upwards [(isOpen_Iio.preimage hh).mem_nhds hy0] with w hw
        exact iff_of_false (not_lt.2 (mem_Iio.1 hw).le) (not_lt.2 hy0.le)
      · filter_upwards [(isOpen_Ioi.preimage hh).mem_nhds hy0] with w hw
        exact iff_of_true hw hy0
    filter_upwards [e.continuous.continuousAt.eventually
      (hloc' (e y) fun ⟨z, hz, hzy⟩ ↦ hy (e.injective hzy ▸ hz)), h1] with w hw hw1
    exact iff_congr hw hw1
  have hconst : ∀ (y : Y) {p : Y → Prop} (q : Prop), (∀ᶠ w in 𝓝 y, w ∉ S → (p w ↔ q)) →
      (∀ᶠ w in 𝓝 y, w ∉ S → p w) ∨ ∀ᶠ w in 𝓝 y, w ∉ S → ¬ p w := fun y p q hq ↦ by
    by_cases hq' : q
    · exact .inl (hq.mono fun w h hw ↦ (h hw).2 hq')
    · exact .inr (hq.mono fun w h hw hp ↦ hq' ((h hw).1 hp))
  have hflatp : ∀ z, h z = 0 → z ∉ G → (∀ᶠ w in 𝓝 z, w ∉ S → (w ∈ D ↔ 0 < h w)) ∨
      ∀ᶠ w in 𝓝 z, w ∉ S → ¬(w ∈ D ↔ 0 < h w) := fun z hz hzG ↦ by
    obtain ⟨φ, hφz, hφ⟩ := hflat z hz hzG
    have hφS : ∀ w ∈ (e.symm.toOpenPartialHomeomorph.trans φ).source,
        w ∈ e '' S ↔ (e.symm.toOpenPartialHomeomorph.trans φ) w 0 = 0 := fun w hw ↦ by
      obtain ⟨x, rfl⟩ := e.surjective w
      have hx : x ∈ φ.source := by simpa using hw
      simpa [e.injective.mem_set_image, S] using (hsign φ hφ x hx).2.2
    obtain ⟨U, hU, hflip⟩ := hflip' _ hφS (e z) ⟨by simpa using hφz, mem_image_of_mem e hz⟩
    have hU' : e ⁻¹' U ∩ φ.source ∈ 𝓝 z :=
      inter_mem (e.continuous.continuousAt.preimage_mem_nhds hU) (φ.open_source.mem_nhds hφz)
    have hz0 := (hsign φ hφ z hφz).2.2.1 hz
    obtain ⟨v₀, ⟨⟨hv₀, -⟩, hv₀φ⟩, hv₀p⟩ := hside φ z hφz hz0 _ hU' 1 one_ne_zero
    obtain ⟨w₀, ⟨⟨hw₀, -⟩, hw₀φ⟩, hw₀n⟩ := hside φ z hφz hz0 _ hU' (-1) (by norm_num)
    rw [one_mul] at hv₀p
    rw [neg_one_mul, neg_pos] at hw₀n
    have key : ∀ v ∈ e ⁻¹' U, ∀ w ∈ e ⁻¹' U, 0 < φ v 0 → φ w 0 < 0 → (v ∈ D ↔ w ∉ D) :=
      fun v hv w hw h1 h2 ↦ hflip (e v) hv (e w) hw (by simpa using h1) (by simpa using h2)
    refine hconst z (v₀ ∈ D) ?_
    filter_upwards [hU'] with w hw hwS
    obtain ⟨hs1, hs2, -⟩ := hsign φ hφ w hw.2
    rcases lt_or_gt_of_ne (show h w ≠ 0 from hwS) with hw0 | hw0
    · rw [key v₀ hv₀ w hw.1 hv₀p (hs2.1 hw0)]
      simp [not_lt.2 hw0.le]
    · rw [key v₀ hv₀ w₀ hw₀ hv₀p hw₀n, ← key w hw.1 w₀ hw₀ (hs1.1 hw0) hw₀n]
      simp [hw0]
  have hall : (∀ w ∉ S, w ∈ D ↔ 0 < h w) ∨ ∀ w ∉ S, ¬(w ∈ D ↔ 0 < h w) := by
    refine forall_or_forall_of_eventually (interior_eq_empty_iff_dense_compl.1 hSint) fun y ↦ ?_
    by_cases hy : h y = 0
    swap
    · exact hconst y _ ((hoff y hy).mono fun w hw _ ↦ hw)
    by_cases hyG : y ∈ G
    swap
    · exact hflatp y hy hyG
    obtain ⟨B, hB, hyB, hBG⟩ := hGloc y hyG
    have := Subtype.preconnectedSpace hBG
    have hBGo : IsOpen (B \ G) := hB.sdiff hGc
    have hd : Dense ((↑) ⁻¹' Sᶜ : Set (↥(B \ G))) :=
      (interior_eq_empty_iff_dense_compl.1 hSint).preimage hBGo.isOpenMap_subtype_val
    have hd' : Dense ((Subtype.val ⁻¹' S : Set (↥(B \ G))))ᶜ := by rwa [← preimage_compl]
    rcases forall_or_forall_of_eventually (p := fun w : ↥(B \ G) ↦ (w : Y) ∈ D ↔ 0 < h w) hd'
      (fun w ↦ by
        by_cases hw : h w = 0
        · exact (hflatp w hw w.2.2).imp (fun h ↦ continuous_subtype_val.continuousAt.eventually h)
            fun h ↦ continuous_subtype_val.continuousAt.eventually h
        · exact (hconst (w : Y) _ ((hoff w hw).mono fun v hv _ ↦ hv)).imp
            (fun h ↦ continuous_subtype_val.continuousAt.eventually h)
            fun h ↦ continuous_subtype_val.continuousAt.eventually h) with h' | h'
    · refine .inl (mem_of_superset (hB.mem_nhds hyB) fun w hw hwS ↦ ?_)
      by_cases hwG : w ∈ G
      · exact absurd (hG hwG) hwS
      · exact h' ⟨w, hw, hwG⟩ hwS
    · refine .inr (mem_of_superset (hB.mem_nhds hyB) fun w hw hwS ↦ ?_)
      by_cases hwG : w ∈ G
      · exact absurd (hG hwG) hwS
      · exact h' ⟨w, hw, hwG⟩ hwS
  have hsub : ∀ T : Set Y, IsClosed T → (∀ y ∈ T, y ∉ S → y ∈ D) → IsCompact T ∧
      ∀ y ∈ T, y ∉ S → y ∉ manifoldBoundary 3 Y := fun T hT hTD ↦ by
    have hSc : IsCompact S :=
      hFS ▸ ((isCompact_sphere _ _).isClosed.preimage continuous_subtype_val).isCompact.image
        F.continuous
    refine ⟨((e.isCompact_preimage.2 hC').union hSc).of_isClosed_subset hT fun y hy ↦ ?_,
      fun y hy hyS hyB ↦ (hD' (hTD y hy hyS)).2 ?_⟩
    · by_cases hyS : y ∈ S
      · exact .inr hyS
      · exact .inl (hD' (hTD y hy hyS)).1
    · exact image_manifoldBoundary e ▸ mem_image_of_mem e hyB
  rcases hall with hall | hall
  · obtain ⟨h1, h2⟩ := hsub {y | 0 ≤ h y} (isClosed_le continuous_const hh) fun y hy hyS ↦
      (hall y hyS).2 (lt_of_le_of_ne hy (Ne.symm hyS))
    exact .inl ⟨h1, fun y hy ↦ h2 y hy.le hy.ne'⟩
  · obtain ⟨h1, h2⟩ := hsub {y | h y ≤ 0} (isClosed_le hh continuous_const) fun y hy hyS ↦ by
      by_contra hyD
      exact hall y hyS (iff_of_false hyD (not_lt.2 hy))
    exact .inr ⟨h1, fun y hy ↦ h2 y hy.le hy.ne⟩

end Canon
