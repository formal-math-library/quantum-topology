/-
The link of a vertex depends only on the space near the vertex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LinkCone
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Invariance of links

Two finite complexes with a common vertex whose spaces agree near it have piecewise-linearly
homeomorphic links there.  The homeomorphism is the radial projection made affine on the simplices
of a small subdivided copy of one link: a vertex goes to the point of the other link on its ray.

## Main results

* `HandleCalculus.exists_radial_bijOn`: radial projection made piecewise affine;
  `HandleCalculus.exists_radial_bijOn_ray` keeps the open face of each ray.
* `HandleCalculus.exists_link_bijOn`: invariance of the link.
-/

noncomputable section

open Set Filter Topology Geometry Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Each ray from `v` meets the set `B` in at most one point, and `v` is not in `B`. -/
def IsRadialBase (v : E) (B : Set E) : Prop :=
  v ∉ B ∧ ∀ b ∈ B, ∀ b' ∈ B, ∀ t : ℝ, 0 < t → b' - v = t • (b - v) → b' = b

/-- Radial projection of a polyhedron onto a radial base, made affine on the simplices, is a
piecewise-affine bijection when each simplex is seen inside a convex part of the base; a point
goes to the ray of a point of its own open face. -/
theorem exists_radial_bijOn_ray [FiniteDimensional ℝ E] {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) {B : Set E} {v : E} (hTr : IsRadialBase v T.space)
    (hBr : IsRadialBase v B)
    (hin : ∀ s ∈ T.faces, ∃ C ⊆ B, Convex ℝ C ∧ ∀ u ∈ s, ∃ t : ℝ, 0 < t ∧ v + t • (u - v) ∈ C)
    (hout : ∀ b ∈ B, ∃ t : ℝ, 0 < t ∧ v + t • (b - v) ∈ T.space) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q T.space B ∧ ∀ s ∈ T.faces, ∀ x ∈ openFace s,
      ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x - v = t • (x' - v) := by
  classical
  have hex : ∀ u : E, ∃ t : ℝ, 0 < t ∧
      ((∃ t' : ℝ, 0 < t' ∧ v + t' • (u - v) ∈ B) → v + t • (u - v) ∈ B) := fun u ↦ by
    by_cases h : ∃ t' : ℝ, 0 < t' ∧ v + t' • (u - v) ∈ B
    · exact ⟨h.choose, h.choose_spec.1, fun _ ↦ h.choose_spec.2⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  choose τ hτ hτB using hex
  let q : E → E := vertexMap T fun u ↦ v + τ u • (u - v)
  -- the image of a point lies in the base, on the ray of a point of the same simplex
  have key : ∀ s ∈ T.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      q x ∈ B ∧ q x - v = ∑ u ∈ s, (bary T u x * τ u) • (u - v) := fun s hs x hx ↦ by
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec hs hx
    have hq : q x = ∑ u ∈ s, bary T u x • (v + τ u • (u - v)) := vertexMap_eq_sum hs hx _
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hCB, hC, hCs⟩ := hin s hs
      refine hCB (hq ▸ hC.sum_mem (fun u _ ↦ hnn u) hsum fun u hu ↦ ?_)
      obtain ⟨t, ht, htC⟩ := hCs u hu
      have hB₁ := hτB u ⟨t, ht, hCB htC⟩
      have he : v + τ u • (u - v) = v + t • (u - v) :=
        hBr.2 _ (hCB htC) _ hB₁ (τ u / t) (div_pos (hτ u) ht) (by
          simp [smul_smul, div_mul_cancel₀ _ ht.ne'])
      exact he ▸ htC
    · rw [hq]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul,
        add_sub_cancel_left, smul_smul]
  -- that point, with its coordinates
  have mid : ∀ s ∈ T.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∃ S : ℝ, 0 < S ∧ ∃ x' ∈
      convexHull ℝ (s : Set E), q x - v = S • (x' - v) ∧
        ∀ u, S * bary T u x' = bary T u x * τ u := fun s hs x hx ↦ by
    obtain ⟨hnn, hzero, hsum, -⟩ := bary_spec hs hx
    set S := ∑ u ∈ s, bary T u x * τ u with hS
    have hSpos : 0 < S := by
      refine Finset.sum_pos' (fun u _ ↦ mul_nonneg (hnn u) (hτ u).le) ?_
      by_contra! h
      have : ∑ u ∈ s, bary T u x = 0 := Finset.sum_eq_zero fun u hu ↦
        le_antisymm (not_lt.1 fun hlt ↦ (h u hu).not_gt (mul_pos hlt (hτ u))) (hnn u)
      linarith
    let w : E → ℝ := fun u ↦ S⁻¹ * (bary T u x * τ u)
    have hw : ∀ u ∈ s, 0 ≤ w u := fun u _ ↦
      mul_nonneg (inv_nonneg.2 hSpos.le) (mul_nonneg (hnn u) (hτ u).le)
    have hw₁ : ∑ u ∈ s, w u = 1 := by
      simp only [w, ← Finset.mul_sum, ← hS, inv_mul_cancel₀ hSpos.ne']
    refine ⟨S, hSpos, ∑ u ∈ s, w u • u, (convex_convexHull ℝ _).sum_mem hw hw₁
      fun u hu ↦ subset_convexHull ℝ _ hu, ?_, fun u ↦ ?_⟩
    · rw [(key s hs x hx).2, show (∑ u ∈ s, w u • u) - v = ∑ u ∈ s, w u • (u - v) by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul],
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [smul_smul]
        congr 1
        simp only [w]
        field_simp
    · rw [bary_eq hs hw hw₁]
      split_ifs with hu
      · simp only [w]
        field_simp
      · simp [hzero u hu]
  refine ⟨q, ⟨isPiecewiseAffineOn_vertexMap hT _, fun x hx ↦ ?_, fun x hx y hy he ↦ ?_,
    fun b hb ↦ ?_⟩, fun s hs x hx ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact (key s hs x hxs).1
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨r, hr, hyr⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨S, hS, x', hx', hqx, hbx⟩ := mid s hs x hxs
    obtain ⟨R, hR, y', hy', hqy, hby⟩ := mid r hr y hyr
    rw [he, hqy] at hqx
    have hray : x' - v = (R / S) • (y' - v) := by
      rw [div_eq_inv_mul, mul_smul, hqx, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    have hxy : x' = y' := hTr.2 y' (T.convexHull_subset_space hr hy') x'
      (T.convexHull_subset_space hs hx') _ (div_pos hR hS) hray
    have hyv : y' - v ≠ 0 := sub_ne_zero.2 fun h ↦
      hTr.1 (h ▸ T.convexHull_subset_space hr hy')
    rw [hxy] at hqx hbx
    have hRS : R = S := by
      by_contra hne
      have hsub : (R - S) • (y' - v) = 0 := by rw [sub_smul, hqx, sub_self]
      exact hyv ((smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne))
    have hb : ∀ u, bary T u x = bary T u y := fun u ↦ by
      have h1 := hbx u
      have h2 := hby u
      rw [hRS] at h2
      exact mul_right_cancel₀ (hτ u).ne' (h1.symm.trans h2)
    obtain ⟨-, hzx, -, hxe⟩ := bary_spec hs hxs
    obtain ⟨-, hzy, -, hye⟩ := bary_spec hr hyr
    rw [← hxe, ← hye]
    calc ∑ u ∈ s, bary T u x • u = ∑ u ∈ s ∪ r, bary T u x • u :=
          Finset.sum_subset Finset.subset_union_left fun u _ hu ↦ by rw [hzx u hu, zero_smul]
      _ = ∑ u ∈ s ∪ r, bary T u y • u := Finset.sum_congr rfl fun u _ ↦ by rw [hb u]
      _ = ∑ u ∈ r, bary T u y • u :=
          (Finset.sum_subset Finset.subset_union_right fun u _ hu ↦ by
            rw [hzy u hu, zero_smul]).symm
  · obtain ⟨t, ht, htT⟩ := hout b hb
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 htT
    obtain ⟨hnn, -, hsum, hrep⟩ := bary_spec hs hxs
    set x' := v + t • (b - v)
    set Z := ∑ u ∈ s, bary T u x' / τ u with hZ
    have hZpos : 0 < Z := by
      refine Finset.sum_pos' (fun u _ ↦ div_nonneg (hnn u) (hτ u).le) ?_
      by_contra! h
      have : ∑ u ∈ s, bary T u x' = 0 := Finset.sum_eq_zero fun u hu ↦
        le_antisymm (not_lt.1 fun hlt ↦ (h u hu).not_gt (div_pos hlt (hτ u))) (hnn u)
      linarith
    let w : E → ℝ := fun u ↦ Z⁻¹ * (bary T u x' / τ u)
    have hw : ∀ u ∈ s, 0 ≤ w u := fun u _ ↦
      mul_nonneg (inv_nonneg.2 hZpos.le) (div_nonneg (hnn u) (hτ u).le)
    have hw₁ : ∑ u ∈ s, w u = 1 := by
      simp only [w, ← Finset.mul_sum, ← hZ, inv_mul_cancel₀ hZpos.ne']
    set x := ∑ u ∈ s, w u • u
    have hx : x ∈ convexHull ℝ (s : Set E) := (convex_convexHull ℝ _).sum_mem hw hw₁
      fun u hu ↦ subset_convexHull ℝ _ hu
    obtain ⟨hqB, hq⟩ := key s hs x hx
    refine ⟨x, T.convexHull_subset_space hs hx,
      hBr.2 b hb (q x) hqB (Z⁻¹ * t) (mul_pos (inv_pos.2 hZpos) ht) ?_⟩
    have hx'v : x' - v = ∑ u ∈ s, bary T u x' • (u - v) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hrep]
    rw [hq, mul_smul, show t • (b - v) = x' - v by simp [x'], hx'v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [bary_eq hs hw hw₁, if_pos hu, smul_smul]
    congr 1
    simp only [w]
    have := (hτ u).ne'
    field_simp
  · obtain ⟨S, hS, x', hx', hqx, hbx⟩ := mid s hs x (openFace_subset_convexHull s hx)
    obtain ⟨-, -, hsum, hrep⟩ := bary_spec hs hx'
    refine ⟨x', ⟨fun u ↦ bary T u x', fun u hu ↦ ?_, hsum, hrep⟩, S, hS, hqx⟩
    have h := mul_pos ((bary_pos_iff hs hx u).2 hu) (hτ u)
    rw [← hbx u] at h
    exact pos_of_mul_pos_right h hS.le

/-- Radial projection of a polyhedron onto a radial base, made affine on the simplices, is a
piecewise-affine bijection when each simplex is seen inside a convex part of the base. -/
theorem exists_radial_bijOn [FiniteDimensional ℝ E] {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) {B : Set E} {v : E} (hTr : IsRadialBase v T.space)
    (hBr : IsRadialBase v B)
    (hin : ∀ s ∈ T.faces, ∃ C ⊆ B, Convex ℝ C ∧ ∀ u ∈ s, ∃ t : ℝ, 0 < t ∧ v + t • (u - v) ∈ C)
    (hout : ∀ b ∈ B, ∃ t : ℝ, 0 < t ∧ v + t • (b - v) ∈ T.space) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q T.space B :=
  let ⟨q, hq, _⟩ := exists_radial_bijOn_ray hT hTr hBr hin hout
  ⟨q, hq⟩

/-- An injective affine map carries open faces onto open faces. -/
theorem image_openFace_affine [DecidableEq F] {η : E →ᴬ[ℝ] F} (hη : Function.Injective η)
    (s : Finset E) : η '' openFace s = openFace (s.image η) := by
  ext y
  constructor
  · rintro ⟨x, ⟨w, hw, hw₁, rfl⟩, rfl⟩
    refine ⟨Function.extend η w 0, fun z hz ↦ ?_, ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      rw [hη.extend_apply]
      exact hw u hu
    · simpa [Finset.sum_image hη.injOn, hη.extend_apply] using hw₁
    · rw [Finset.sum_image hη.injOn, affine_sum_smul η hw₁]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hη.extend_apply]
  · rintro ⟨w, hw, hw₁, rfl⟩
    rw [Finset.sum_image hη.injOn] at hw₁
    refine ⟨∑ u ∈ s, w (η u) • u, ⟨fun u ↦ w (η u), fun u hu ↦
      hw _ (Finset.mem_image_of_mem η hu), hw₁, rfl⟩, ?_⟩
    rw [Finset.sum_image hη.injOn, affine_sum_smul η hw₁]

variable [DecidableEq E] {K L : SimplicialComplex ℝ E} {v : E}

/-- The link of a vertex is a radial base. -/
theorem isRadialBase_space_link (hv : {v} ∈ K.faces) : IsRadialBase v (K.link {v}).space := by
  rw [GluingSpines.space_link_eq_baseSet]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := (starComplex_baseSet.subset h).2
    rw [bary_self hv] at h0
    exact one_ne_zero h0
  · suffices H : ∀ b ∈ baseSet (starComplex K v) v, ∀ b' ∈ baseSet (starComplex K v) v,
        ∀ t : ℝ, 0 < t → t ≤ 1 → b' - v = t • (b - v) → b' = b by
      intro b hb b' hb' t ht he
      rcases le_total t 1 with h | h
      · exact H b hb b' hb' t ht h he
      · exact (H b' hb' b hb t⁻¹ (inv_pos.2 ht) (inv_le_one_of_one_le₀ h)
          (by rw [he, smul_smul, inv_mul_cancel₀ ht.ne', one_smul])).symm
    intro b hb b' hb' t ht ht1 he
    have h2 := (add_smul_mem_starComplex hb ⟨ht.le, ht1⟩).2
    rw [← he, add_sub_cancel, (starComplex_baseSet.subset hb').2] at h2
    obtain rfl : t = 1 := by linarith
    rw [one_smul] at he
    simpa using he

/-- A point near a vertex, different from it, is on the ray of a point of the link. -/
theorem exists_mem_link_of_bary_pos {x : E} (hx : x ∈ K.space)
    (hpos : 0 < bary K v x) (hne : x ≠ v) :
    ∃ t : ℝ, 0 < t ∧ v + t • (x - v) ∈ (K.link {v}).space := by
  rw [GluingSpines.space_link_eq_baseSet]
  have hlt : bary K v x < 1 := (bary_le_one hx).lt_of_ne fun h ↦ hne (eq_of_bary_eq_one hx h)
  exact ⟨_, inv_pos.2 (sub_pos.2 hlt),
    exists_base_of_bary (mem_starComplex_of_bary_pos hx hpos) hlt⟩

variable [FiniteDimensional ℝ E]

/-- The links at a common vertex of two finite complexes with the same space near it are
piecewise-linearly homeomorphic, a point going to the ray of a point of its own open face. -/
theorem exists_link_bijOn_ray (hK : K.faces.Finite) (hL : L.faces.Finite) (hvK : {v} ∈ K.faces)
    (hvL : {v} ∈ L.faces) (h : ∀ᶠ x in 𝓝 v, x ∈ K.space ↔ x ∈ L.space) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q (L.link {v}).space (K.link {v}).space ∧
      ∀ s ∈ (L.link {v}).faces, ∀ x ∈ openFace s,
        ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x - v = t • (x' - v) := by
  classical
  obtain ⟨UK, hUK, hvUK, hstK⟩ :=
    exists_star_nhds hK hvK (x := v) (by rw [openFace_singleton]; rfl)
  obtain ⟨UL, hUL, hvUL, hstL⟩ :=
    exists_star_nhds hL hvL (x := v) (by rw [openFace_singleton]; rfl)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem h (inter_mem (hUK.mem_nhds hvUK) (hUL.mem_nhds hvUL)))
  obtain ⟨M, hM, hlinkM⟩ := ((hL.subset fun s hs ↦ hs.1).isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ) :
      IsCompact (L.link {v}).space).isBounded.subset_ball_lt 0 v
  obtain ⟨M', hM', hlinkM'⟩ := ((hK.subset fun s hs ↦ hs.1).isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ) :
      IsCompact (K.link {v}).space).isBounded.subset_ball_lt 0 v
  -- points close enough to the vertex
  have hsmall : ∀ (N : ℝ) (c : ℝ), 0 ≤ c → ∀ b, dist b v < N → c * N ≤ r →
      v + c • (b - v) ∈ Metric.ball v r := fun N c hc b hb hcN ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc]
    rcases hc.eq_or_lt with rfl | hc
    · simpa using hr
    · rw [dist_eq_norm] at hb
      exact lt_of_lt_of_le ((mul_lt_mul_iff_right₀ hc).2 hb) hcN
  have hposL : ∀ x ∈ L.space, x ∈ Metric.ball v r → 0 < bary L v x := fun x hx hxr ↦ by
    obtain ⟨s, hs, hsub, hxs⟩ := hstL x ⟨hx, (hball hxr).2.2⟩
    exact (bary_pos_iff hs hxs v).2 (Finset.singleton_subset_iff.1 hsub)
  have hposK : ∀ x ∈ K.space, x ∈ Metric.ball v r → 0 < bary K v x := fun x hx hxr ↦ by
    obtain ⟨s, hs, hsub, hxs⟩ := hstK x ⟨hx, (hball hxr).2.1⟩
    exact (bary_pos_iff hs hxs v).2 (Finset.singleton_subset_iff.1 hsub)
  -- the small copy of the link
  set ε := min (1 / 2) (r / M) with hε
  have hε0 : 0 < ε := lt_min one_half_pos (div_pos hr hM)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let η : E →ᴬ[ℝ] E := ε • ContinuousAffineMap.id ℝ E + ContinuousAffineMap.const ℝ E ((1 - ε) • v)
  have hη : ∀ b, η b = v + ε • (b - v) := fun b ↦ by
    simp [η, smul_sub, sub_smul]
    abel
  have hηi : Function.Injective η := fun a b hab ↦ by
    simpa [hη, hε0.ne'] using hab
  obtain ⟨T₀, hT₀f, hT₀, hT₀s⟩ := exists_imageComplex (K := L.link {v}) (f := η)
    (hL.subset fun s hs ↦ hs.1) (fun s _ ↦ ⟨η, eqOn_refl _ _⟩) (fun s _ ↦ hηi.injOn)
    fun s _ t ht x _ y hy he ↦ ⟨t, ht, rfl, (hηi he) ▸ hy⟩
  have hT₀L : ∀ y ∈ T₀.space, y ∈ L.space ∧ y ∈ Metric.ball v r ∧
      ∃ b ∈ (L.link {v}).space, y - v = ε • (b - v) := fun y hy ↦ by
    obtain ⟨b, hb, rfl⟩ := hT₀s.subset hy
    refine ⟨?_, ?_, b, hb, by rw [hη, add_sub_cancel_left]⟩
    · rw [hη]
      exact starComplex_space_subset (add_smul_mem_starComplex
        (GluingSpines.space_link_eq_baseSet.subset hb) ⟨hε0.le, hε1⟩).1
    · rw [hη]
      exact hsmall M ε hε0.le b (Metric.mem_ball.1 (hlinkM hb))
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
          (div_mul_cancel₀ _ hM.ne'))
  have hT₀r : IsRadialBase v T₀.space := by
    obtain ⟨hvn, hray⟩ := isRadialBase_space_link hvL
    refine ⟨fun hv' ↦ ?_, fun b hb b' hb' t ht he ↦ ?_⟩
    · obtain ⟨-, -, b, hb, he⟩ := hT₀L v hv'
      rw [sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at he
      exact hvn (he.resolve_left hε0.ne' ▸ hb)
    · obtain ⟨-, -, a, ha, hea⟩ := hT₀L b hb
      obtain ⟨-, -, a', ha', hea'⟩ := hT₀L b' hb'
      rw [hea, hea', smul_comm] at he
      have := hray a ha a' ha' t ht ((smul_right_inj hε0.ne').1 he)
      subst this
      rw [← hea] at hea'
      simpa using hea'
  -- subdivide it by the simplices of the star
  set S := (starComplex K v).faces
  have hS : S.Finite := hK.subset fun s hs ↦ hs.1
  obtain ⟨T, hT, hsub, -, hfull⟩ := exists_subdivision hT₀ ∅ hS
  suffices hbij : ∃ q : E → E, IsPiecewiseAffineBijOn q T.space (K.link {v}).space ∧
      ∀ s ∈ T.faces, ∀ x ∈ openFace s,
        ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x - v = t • (x' - v) by
    obtain ⟨q, hq, hray⟩ := hbij
    have hψ : IsPiecewiseAffineBijOn η (L.link {v}).space T.space :=
      IsPiecewiseAffineBijOn.of_affine η (hsub.space_eq.trans hT₀s ▸ hηi.injOn.bijOn_image)
    refine ⟨q ∘ η, hq.comp hψ, fun s hs x hx ↦ ?_⟩
    have hs₀ : s.image η ∈ T₀.faces := hT₀f.symm ▸ mem_image_of_mem _ hs
    obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace T
      (hψ.bijOn.mapsTo (openFace_subset_space hs hx))
    obtain ⟨ρ, hρ, hrρ⟩ := hsub.exists_openFace_subset hr
    obtain rfl : ρ = s.image η := face_eq_of_mem_openFace hρ hs₀ (hrρ hxr)
      (image_openFace_affine hηi s ▸ mem_image_of_mem η hx)
    obtain ⟨y, hy, t, ht, hty⟩ := hray r hr (η x) hxr
    obtain ⟨x', hx', rfl⟩ := (image_openFace_affine hηi s).superset (hrρ hy)
    exact ⟨x', hx', t * ε, mul_pos ht hε0, by
      rw [Function.comp_apply, hty, hη, add_sub_cancel_left, smul_smul]⟩
  refine exists_radial_bijOn_ray hT (hsub.space_eq.symm ▸ hT₀r) (isRadialBase_space_link hvK) ?_ ?_
  · intro s hs
    obtain ⟨x, hx⟩ := openFace_nonempty (T.nonempty_of_mem_faces hs)
    obtain ⟨hxL, hxr, -⟩ := hT₀L x (hsub.space_eq ▸ openFace_subset_space hs hx)
    have hxK : x ∈ K.space := (hball hxr).1.2 hxL
    have hxS : x ∈ (starComplex K v).space :=
      mem_starComplex_of_bary_pos hxK (hposK x hxK hxr)
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hxS
    have hst : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      simpa using hfull {t} (singleton_subset_iff.2 ht) s hs
        (.inr ⟨x, hx, by simpa using hxt⟩)
    refine ⟨convexHull ℝ ((t.erase v : Finset E) : Set E), ?_, convex_convexHull ℝ _,
      fun u hu ↦ ?_⟩
    · intro y hy
      rw [GluingSpines.space_link_eq_baseSet]
      refine mem_biUnion (show t.erase v ∈ {a ∈ (starComplex K v).faces | v ∉ a} from
        ⟨(starComplex K v).down_closed ht (Finset.erase_subset v t) ?_,
          Finset.notMem_erase v t⟩) hy
      exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy⟩)
    have hut : u ∈ convexHull ℝ (t : Set E) := hst (subset_convexHull ℝ _ hu)
    have huv : u ≠ v := fun h' ↦ hT₀r.1 (hsub.space_eq ▸
      T.convexHull_subset_space hs (subset_convexHull ℝ _ (h' ▸ hu)))
    obtain ⟨hnn, hzero, hsum, hrep⟩ := bary_spec ht.1 hut
    have huK : u ∈ K.space := K.convexHull_subset_space ht.1 hut
    have hlt : bary K v u < 1 := (bary_le_one huK).lt_of_ne fun h' ↦
      huv (eq_of_bary_eq_one huK h')
    set d := (1 - bary K v u)⁻¹ with hd
    have hd0 : 0 < d := inv_pos.2 (sub_pos.2 hlt)
    have h1 : ∑ z ∈ t.erase v, bary K z u = 1 - bary K v u ∧
        ∑ z ∈ t.erase v, bary K z u • z = u - bary K v u • v := by
      by_cases hvt : v ∈ t
      · rw [← Finset.add_sum_erase t _ hvt] at hsum hrep
        exact ⟨by linarith, eq_sub_of_add_eq' hrep⟩
      · rw [Finset.erase_eq_of_notMem hvt, hsum, hrep, hzero v hvt]
        simp
    refine ⟨d, hd0, Finset.mem_convexHull'.2 ⟨fun z ↦ d * bary K z u,
      fun z _ ↦ mul_nonneg hd0.le (hnn z), ?_, ?_⟩⟩
    · rw [← Finset.mul_sum, h1.1, hd, inv_mul_cancel₀ (by linarith)]
    · rw [Finset.sum_congr rfl fun z _ ↦ mul_smul d (bary K z u) z, ← Finset.smul_sum, h1.2]
      have hdc : d * (1 - bary K v u) = 1 := inv_mul_cancel₀ (by linarith)
      linear_combination (norm := module) hdc • v
  · intro b hb
    set δ := min (1 / 2) (r / M') with hδ
    have hδ0 : 0 < δ := lt_min one_half_pos (div_pos hr hM')
    set x := v + δ • (b - v) with hx
    have hxK : x ∈ K.space := starComplex_space_subset (add_smul_mem_starComplex
      (GluingSpines.space_link_eq_baseSet.subset hb)
      ⟨hδ0.le, (min_le_left _ _).trans (by norm_num)⟩).1
    have hxr : x ∈ Metric.ball v r := hsmall M' δ hδ0.le b (Metric.mem_ball.1 (hlinkM' hb))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hM'.le).trans_eq
        (div_mul_cancel₀ _ hM'.ne'))
    have hxv : x ≠ v := fun h' ↦ by
      have h0 : δ • (b - v) = 0 := by simpa [hx] using h'
      have hbv : b = v := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hδ0.ne')
      exact (isRadialBase_space_link hvK).1 (hbv ▸ hb)
    have hxL : x ∈ L.space := (hball hxr).1.1 hxK
    obtain ⟨c, hc, hcL⟩ := exists_mem_link_of_bary_pos hxL (hposL x hxL hxr) hxv
    refine ⟨ε * c * δ, by positivity, hsub.space_eq ▸ hT₀s.superset ⟨_, hcL, ?_⟩⟩
    rw [hη, add_sub_cancel_left, hx, add_sub_cancel_left, smul_smul, smul_smul, mul_assoc]

/-- The links at a common vertex of two finite complexes with the same space near it are
piecewise-linearly homeomorphic. -/
theorem exists_link_bijOn (hK : K.faces.Finite) (hL : L.faces.Finite) (hvK : {v} ∈ K.faces)
    (hvL : {v} ∈ L.faces) (h : ∀ᶠ x in 𝓝 v, x ∈ K.space ↔ x ∈ L.space) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q (L.link {v}).space (K.link {v}).space :=
  let ⟨q, hq, _⟩ := exists_link_bijOn_ray hK hL hvK hvL h
  ⟨q, hq⟩

end HandleCalculus
