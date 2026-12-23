/-
A bijection of a two-sphere at a marked point.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Complement
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Germ

/-!
# A bijection of a two-sphere at a marked point

Moves of a disc act on the sphere by isotopies.  Near a marked point a bijection is affine on some
open set; carrying the point there and back along short paths makes it linear about the point,
and when the determinant is positive a further move makes it the identity there.  Short paths also
carry every point of the sphere to every other.

## Main results

* `Canon.MarkedSphere.exists_linear_germ`: the linear germ.
* `Canon.MarkedSphere.exists_identity_germ`: the identity germ, for positive determinant.
* `Canon.MarkedSphere.exists_carry_to`: homogeneity.
-/

noncomputable section

open Set Topology Metric Filter Matrix

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S P D : Set E}
  {φ : (Fin 3 → ℝ) → E} (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S)
  {j : (Fin 2 → ℝ) → E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S)

include hφ hj hD

/-- **A family on a disc acts on the sphere.** -/
theorem exists_family_supported {K : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ}
    (hK : IsFamily (closedBall 0 1) K)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 1 ≤ ‖x‖ → K (x, t) = x) :
    ∃ T, IsFamily S T ∧ (∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, T (j x, t) = j (K (x, t))) ∧
      ∀ y ∈ S \ j '' ball 0 1, ∀ t ∈ Icc (0 : ℝ) 1, T (y, t) = y := by
  have hball : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  obtain ⟨p, hp, hpj⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  have hC := isClosed_sdiff_image hφ isOpen_ball (hj.isPiecewiseAffineOn.1.mono hball)
    (hj.bijOn.injOn.mono hball) fun x hx ↦ hD (hj.bijOn.mapsTo (hball hx))
  have hDc : IsCompact D := hj.bijOn.image_eq ▸
    (isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1
  rw [← plBall_eq_closedBall] at hK
  obtain ⟨T, hT, hTD, hTC⟩ := (hK.transport hj hp).exists_extend (S' := S) hDc.isClosed hC
    (Subset.antisymm (union_subset hD sdiff_subset) fun y hy ↦ (em (y ∈ j '' ball 0 1)).imp
      (fun ⟨x, hx, e⟩ ↦ e ▸ hj.bijOn.mapsTo (hball hx)) fun h ↦ ⟨hy, h⟩)
    fun y hy t ht ↦ by
      have h1 : 1 ≤ ‖p y‖ := not_lt.1 fun hlt ↦
        hy.2.2 ⟨p y, mem_ball_zero_iff.2 hlt, hpj.2 hy.1⟩
      simp only [hfix t ht _ h1]
      exact hpj.2 hy.1
  refine ⟨T, hT, fun x hx t ht ↦ ?_, hTC⟩
  rw [hTD (mk_mem_prod (hj.bijOn.mapsTo hx) ht)]
  simp only [hpj.1 hx]

/-- **An isotopy of a disc acts on the sphere.** -/
theorem exists_isotopy_supported {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {A : Set (Fin 2 → ℝ)}
    (hu : IsotopicToId (closedBall 0 1) (A ∪ {x | 1 ≤ ‖x‖}) u) :
    ∃ v, IsotopicToId S (j '' (A ∩ plBall 2) ∪ (S \ j '' ball 0 1)) v ∧
      ∀ x ∈ plBall 2, v (j x) = j (u x) := by
  classical
  obtain ⟨H, hH, h0, h1, hA⟩ := hu
  set K : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ if 1 < ‖z.1‖ then z.1 else H z
  have hKH : EqOn K H (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun z hz ↦
    if_neg (not_lt.2 (mem_closedBall_zero_iff.1 hz.1))
  have hK : IsFamily (closedBall 0 1) K :=
    IsPiecewiseAffineBijOn.congr hH fun z hz ↦ Prod.ext (hKH hz) rfl
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 1 ≤ ‖x‖ → K (x, t) = x := fun t ht x hx ↦ by
    rcases hx.eq_or_lt with h | h
    · have hx' : x ∈ closedBall (0 : Fin 2 → ℝ) 1 := mem_closedBall_zero_iff.2 h.ge
      rw [hKH (mk_mem_prod hx' ht)]
      exact hA x ⟨.inr hx, hx'⟩ t ht
    · exact if_pos h
  obtain ⟨T, hT, hTj, hTout⟩ := exists_family_supported hφ hj hD hK hfix
  have hmem : ∀ {x : Fin 2 → ℝ}, x ∈ plBall 2 → x ∈ closedBall (0 : Fin 2 → ℝ) 1 := fun h ↦
    plBall_eq_closedBall 2 ▸ h
  have hcases : ∀ y ∈ S, (∃ x ∈ plBall 2, j x = y) ∨ y ∈ S \ j '' ball 0 1 := fun y hy ↦
    (em (y ∈ j '' ball 0 1)).imp (fun ⟨x, hx, e⟩ ↦
      ⟨x, plBall_eq_closedBall 2 ▸ ball_subset_closedBall hx, e⟩) fun h ↦ ⟨hy, h⟩
  refine ⟨fun y ↦ T (y, 1), ⟨T, hT, fun y hy ↦ ?_, fun y _ ↦ rfl, fun y hy t ht ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rcases hcases y hy with ⟨x, hx, rfl⟩ | h
    · rw [hTj x hx 0 (left_mem_Icc.2 zero_le_one),
        hKH (mk_mem_prod (hmem hx) (left_mem_Icc.2 zero_le_one)), h0 x (hmem hx)]
    · exact hTout y h 0 (left_mem_Icc.2 zero_le_one)
  · rcases hy.1 with ⟨x, ⟨hxA, hx⟩, rfl⟩ | h
    · rw [hTj x hx t ht, hKH (mk_mem_prod (hmem hx) ht), hA x ⟨.inl hxA, hmem hx⟩ t ht]
    · exact hTout y h t ht
  · show T (j x, 1) = _
    rw [hTj x hx 1 (right_mem_Icc.2 zero_le_one),
      hKH (mk_mem_prod (hmem hx) (right_mem_Icc.2 zero_le_one)), h1 x (hmem hx)]

/-- **The linear germ at a marked point.** -/
theorem exists_linear_germ {h : E → E} (hh : IsPiecewiseAffineBijOn h S S)
    (hP : ∀ a ∈ P ∩ S, h a = a) (hr : h (j 0) = j 0) (hout : ∀ a ∈ P, a ∈ D → a = j 0) :
    ∃ (h₁ u : E → E) (M : Matrix (Fin 2) (Fin 2) ℝ), M.det ≠ 0 ∧
      IsPiecewiseAffineBijOn h₁ S S ∧ (∀ a ∈ P ∩ S, h₁ a = a) ∧ IsotopicToId S P u ∧
      EqOn h (h₁ ∘ u) S ∧ ∀ᶠ x in 𝓝 0, h₁ (j x) = j (M *ᵥ x) := by
  set hS := isConvexUnion_sphere hφ
  have hball : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hsmall : ∀ {x : Fin 2 → ℝ}, ‖x‖ ≤ 1 → x ∈ plBall 2 := fun h ↦
    (plBall_eq_closedBall 2).ge (mem_closedBall_zero_iff.2 h)
  obtain ⟨p, hp, hpj⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  obtain ⟨h', hh', hhinv⟩ := hS.exists_inverse hh
  -- the map in the coordinates of the disc
  have hjS : MapsTo j (plBall 2) S := fun x hx ↦ hD (hj.bijOn.mapsTo hx)
  have hjc : ContinuousWithinAt (h ∘ j) (ball 0 1) 0 :=
    (hh.isPiecewiseAffineOn.1.comp (hj.isPiecewiseAffineOn.1.mono hball)
      fun x hx ↦ hjS (hball hx)) 0 (mem_ball_self one_pos)
  have hnb : j '' ball 0 1 ∈ 𝓝[S] j 0 := image_mem_nhdsWithin hφ isOpen_ball
    (hj.isPiecewiseAffineOn.1.mono hball) (hj.bijOn.injOn.mono hball)
    (fun x hx ↦ hjS (hball hx)) (mem_ball_self one_pos)
  have hev : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), ‖x‖ ≤ 1 / 16 ∧ h (j x) ∈ j '' ball 0 1 := by
    have h2 : Tendsto (h ∘ j) (𝓝[ball 0 1] 0) (𝓝[S] j 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [hr] using hjc.tendsto, eventually_nhdsWithin_of_forall fun x hx ↦
        hh.bijOn.mapsTo (hjS (hball hx))⟩
    have h3 := h2.eventually hnb
    rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds _ one_pos)] at h3
    exact ((continuous_norm.tendsto' 0 0 norm_zero).eventually_le_const (by norm_num)).and h3
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  set g := p ∘ h ∘ j
  have hgmaps : MapsTo (h ∘ j) (closedBall 0 δ₀) D := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := (hδ₀sub hx).2
    show h (j x) ∈ D
    exact e ▸ hj.bijOn.mapsTo (hball hy)
  have hin : closedBall (0 : Fin 2 → ℝ) δ₀ ⊆ plBall 2 := fun x hx ↦
    hsmall ((hδ₀sub hx).1.trans (by norm_num))
  have hgpl : IsPiecewiseAffineOn g (closedBall 0 δ₀) := hp.isPiecewiseAffineOn.comp
    (hh.isPiecewiseAffineOn.comp (hj.isPiecewiseAffineOn.mono hin) fun x hx ↦ hjS (hin hx)) hgmaps
  have hjg : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) δ₀, j (g x) = h (j x) := fun x hx ↦
    hpj.2 (hgmaps hx)
  have hg0 : g 0 = 0 := by
    simp only [g, Function.comp_apply, hr]
    exact hpj.1 (hsmall (by simp))
  have hginj : InjOn g (closedBall 0 δ₀) := fun x hx y hy e ↦
    hj.bijOn.injOn (hin hx) (hin hy) (hh.bijOn.injOn (hjS (hin hx)) (hjS (hin hy))
      (by rw [← hjg x hx, ← hjg y hy, e]))
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((hgpl.1.continuousAt (closedBall_mem_nhds _ hδ₀)).preimage_mem_nhds
      (show closedBall (0 : Fin 2 → ℝ) (1 / 16) ∈ 𝓝 (g 0) by
        rw [hg0]; exact closedBall_mem_nhds _ (by norm_num)))
  set η := min δ δ₀
  have hη : 0 < η := lt_min hδ hδ₀
  -- an affine piece
  obtain ⟨A, hA, hAg⟩ := hgpl.exists_finite_selection (isCompact_closedBall _ _)
  obtain ⟨a, -, W, hWB, hW, ⟨c, hc⟩, hga⟩ := PL.exists_open_eqOn_of_selection
    (fun a : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ ↦ (a : (Fin 2 → ℝ) → Fin 2 → ℝ)) hA.toFinset
    (fun a _ ↦ a.continuous) (isOpen_ball (x := (0 : Fin 2 → ℝ)) (ε := η))
    ⟨0, mem_ball_self hη⟩ (hgpl.1.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (min_le_right _ _)))) fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := hAg x (closedBall_subset_closedBall (min_le_right _ _)
        (ball_subset_closedBall hx))
      exact ⟨b, hA.mem_toFinset.2 hb, hxb⟩
  set ℓ := a.contLinear.toLinearMap
  have hℓ : ∀ x, c + x ∈ W → g (c + x) = g c + ℓ x := fun x hx ↦ by
    rw [hga hx, hga hc, congrFun a.decomp (c + x), congrFun a.decomp c]
    simp only [Pi.add_apply, Function.const_apply, map_add, ℓ, ContinuousLinearMap.coe_coe]
    abel
  have hℓinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hw0
    have ht : Tendsto (fun t : ℝ ↦ c + t • w) (𝓝[≠] 0) (𝓝 c) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 c
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((ht.eventually (hW.mem_nhds hc)).and self_mem_nhdsWithin).exists
    have hsub := hWB.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (min_le_right δ δ₀)))
    have := hginj (hsub ht) (hsub hc) (by rw [hℓ _ ht, map_smul, hw, smul_zero, add_zero])
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim ht0 hw0
  set M := LinearMap.toMatrix' ℓ
  have hM : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.ofInjectiveEndo ℓ hℓinj).isUnit_det'.ne_zero
  -- the two paths
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • c ∈ closedBall (0 : Fin 2 → ℝ) η := fun t ht ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_ball_zero_iff.1 (hWB hc)).le
  have hγ₁ : IsPiecewiseAffineOn (fun t : ℝ ↦ t • c) (Icc 0 1) :=
    (isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.id ℝ ℝ).smulRight c).toContinuousAffineMap _).congr fun t _ ↦ by simp
  have hγ₂ : IsPiecewiseAffineOn (fun t : ℝ ↦ g (t • c)) (Icc 0 1) := hgpl.comp hγ₁ fun t ht ↦
    closedBall_subset_closedBall (min_le_right _ _) (hseg t ht)
  obtain ⟨K₁, hK₁, hK₁0, hK₁out, hK₁c⟩ := exists_carry (ρ := 1 / 8) (R := 1) hγ₁ (zero_smul _ _)
    (fun t ht ↦ ((hδ₀sub (closedBall_subset_closedBall (min_le_right _ _) (hseg t ht))).1).trans
      (by norm_num)) (by norm_num)
  obtain ⟨K₂, hK₂, hK₂0, hK₂out, hK₂c⟩ := exists_carry (ρ := 1 / 8) (R := 1) hγ₂
    (by simp [hg0]) (fun t ht ↦ (mem_closedBall_zero_iff.1
      (hδsub (closedBall_subset_closedBall (min_le_left _ _) (hseg t ht)))).trans (by norm_num))
    (by norm_num)
  obtain ⟨T₁, hT₁, hT₁j, hT₁out⟩ := exists_family_supported hφ hj hD hK₁ hK₁out
  obtain ⟨T₂, hT₂, hT₂j, hT₂out⟩ := exists_family_supported hφ hj hD hK₂ hK₂out
  obtain ⟨T₂', hT₂', hT₂inv⟩ := hT₂.exists_inverse hS
  set G : E × ℝ → E := fun z ↦ T₂' (h (T₁ z), z.2)
  have hG : IsFamily S G := hT₂'.comp ((IsFamily.const hh).comp hT₁)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT0 : ∀ (T : E × ℝ → E) (K : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ), (∀ x, K (x, 0) = x) →
      (∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, T (j x, t) = j (K (x, t))) →
      (∀ y ∈ S \ j '' ball 0 1, ∀ t ∈ Icc (0 : ℝ) 1, T (y, t) = y) →
      ∀ y ∈ S, T (y, 0) = y := fun T K hK0 hTj hTout y hy ↦ by
    by_cases hy' : y ∈ j '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [hTj x (hball hx) 0 h0I, hK0]
    · exact hTout y ⟨hy, hy'⟩ 0 h0I
  have hG0 : ∀ y ∈ S, G (y, 0) = h y := fun y hy ↦ by
    simp only [G]
    rw [hT0 T₁ K₁ hK₁0 hT₁j hT₁out y hy]
    have := (hT₂inv (h y) (hh.bijOn.mapsTo hy) 0 h0I).1
    rwa [hT0 T₂ K₂ hK₂0 hT₂j hT₂out _ (hh.bijOn.mapsTo hy)] at this
  have hGA : ∀ y ∈ P ∩ S, ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) = y := fun y hy t ht ↦ by
    simp only [G]
    by_cases hy' : y = j 0
    · subst hy'
      have htc := closedBall_subset_closedBall (min_le_right δ δ₀) (hseg t ht)
      rw [hT₁j 0 (hsmall (by simp)) t ht, hK₁c t ht 0 (by simp), zero_add,
        ← hjg _ htc]
      have := (hT₂inv (j 0) hy.2 t ht).1
      rwa [hT₂j 0 (hsmall (by simp)) t ht, hK₂c t ht 0 (by simp), zero_add] at this
    · have hyC : y ∈ S \ j '' ball 0 1 := ⟨hy.2, fun ⟨x, hx, e⟩ ↦
        hy' (hout y hy.1 (e ▸ hj.bijOn.mapsTo (hball hx)))⟩
      rw [hT₁out y hyC t ht, hP y hy]
      have := (hT₂inv y hy.2 t ht).1
      rwa [hT₂out y hyC t ht] at this
  set h₁ := fun y ↦ G (y, 1)
  have hh₁ : IsPiecewiseAffineBijOn h₁ S S := hG.isPiecewiseAffineBijOn_level h1I
  obtain ⟨h₁', hh₁', hh₁inv⟩ := hS.exists_inverse hh₁
  have hu' : IsotopicToId S P fun y ↦ h' (h₁ y) :=
    hG.isotopicToId hh' (fun y hy ↦ by rw [hG0 y hy]; exact hhinv.1 hy)
      fun y hy t ht ↦ by rw [hGA y hy t ht, hGA y hy 0 h0I]
  refine ⟨h₁, fun y ↦ h₁' (h y), M, hM, hh₁, fun y hy ↦ hGA y hy 1 h1I,
    hu'.symm hS fun y hy ↦ ?_, fun y hy ↦ (hh₁inv.2 (hh.bijOn.mapsTo hy)).symm, ?_⟩
  · show h₁' (h (h' (h₁ y))) = y
    rw [hhinv.2 (hh₁.bijOn.mapsTo hy)]
    exact hh₁inv.1 hy
  · have h1 : Tendsto (fun x ↦ ‖ℓ x‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.comp ℓ.continuous_of_finiteDimensional).tendsto' 0 0 (by simp)
    filter_upwards [((continuous_const.add continuous_id).tendsto' (0 : Fin 2 → ℝ) c
      (add_zero c)).eventually (hW.mem_nhds hc),
      h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
      (continuous_norm.tendsto' (0 : Fin 2 → ℝ) 0 norm_zero).eventually_le_const
        (show (0 : ℝ) < 1 / 2 by norm_num)] with x hxW hxℓ hx
    have hcx : c + x ∈ closedBall (0 : Fin 2 → ℝ) δ₀ :=
      closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall (hWB hxW))
    show T₂' (h (T₁ (j x, 1)), 1) = _
    rw [hT₁j x (hsmall (by linarith)) 1 h1I, hK₁c 1 h1I x (by linarith), one_smul, add_comm x,
      ← hjg _ hcx, hℓ x hxW, LinearMap.toMatrix'_mulVec]
    have hℓb : ℓ x ∈ plBall 2 := hsmall (by linarith)
    have := (hT₂inv (j (ℓ x)) (hjS hℓb) 1 h1I).1
    rwa [hT₂j _ hℓb 1 h1I, hK₂c 1 h1I _ (by linarith), one_smul, add_comm] at this

/-- **The identity germ**, for positive determinant. -/
theorem exists_identity_germ {h₁ : E → E} (hh₁ : IsPiecewiseAffineBijOn h₁ S S)
    (hP : ∀ a ∈ P ∩ S, h₁ a = a) (hout : ∀ a ∈ P, a ∈ D → a = j 0)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : 0 < M.det)
    (hgerm : ∀ᶠ x in 𝓝 0, h₁ (j x) = j (M *ᵥ x)) :
    ∃ h₂ v : E → E, IsPiecewiseAffineBijOn h₂ S S ∧ (∀ a ∈ P ∩ S, h₂ a = a) ∧
      IsotopicToId S P v ∧ EqOn h₁ (v ∘ h₂) S ∧ ∀ᶠ x in 𝓝 0, h₂ (j x) = j x := by
  set hS := isConvexUnion_sphere hφ
  obtain ⟨f, hf, hfM⟩ := isGermMove_of_det_pos hM 1 one_pos
  obtain ⟨v, hv, hvj⟩ := exists_isotopy_supported hφ hj hD hf
  have h0b : (0 : Fin 2 → ℝ) ∈ plBall 2 := (Ends.zero_mem_plBall_sdiff 1).1
  have hvP : IsotopicToId S P v := hv.mono fun a ha ↦ by
    by_cases he : a = j 0
    · exact .inl ⟨0, ⟨rfl, h0b⟩, he.symm⟩
    · exact .inr ⟨ha.2, fun ⟨x, hx, e⟩ ↦ he (hout a ha.1 (e ▸ hj.bijOn.mapsTo
        ((plBall_eq_closedBall 2).ge (ball_subset_closedBall hx))))⟩
  obtain ⟨v', hv', hvinv⟩ := hS.exists_inverse hvP.isPiecewiseAffineBijOn
  refine ⟨v' ∘ h₁, v, hv'.comp hh₁, fun a ha ↦ ?_, hvP,
    fun y hy ↦ (hvinv.2 (hh₁.bijOn.mapsTo hy)).symm, ?_⟩
  · rw [Function.comp_apply, hP a ha]
    have := hvinv.1 ha.2
    rwa [hvP.eq_self ha.1 ha.2] at this
  · filter_upwards [hgerm, hfM, (continuous_norm.tendsto' (0 : Fin 2 → ℝ) 0
      norm_zero).eventually_le_const one_pos] with x hx hfx hx1
    have hxb : x ∈ plBall 2 := (plBall_eq_closedBall 2).ge (mem_closedBall_zero_iff.2 hx1)
    rw [Function.comp_apply, hx, ← hfx, ← hvj x hxb]
    exact hvinv.1 (hD (hj.bijOn.mapsTo hxb))

omit hj hD in
/-- **Homogeneity.**  Any point is carried to any other by an isotopy. -/
theorem exists_carry_to {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ u, IsotopicToId S ∅ u ∧ u x = y := by
  set hS := isConvexUnion_sphere hφ
  refine (isPreconnected_sphere_image hφ).induction₂
    (fun x y ↦ ∃ u, IsotopicToId S ∅ u ∧ u x = y) (fun a ha ↦ ?_) (fun a b c _ _ _ hab hbc ↦ ?_)
    (fun a b ha _ hab ↦ ?_) hx hy
  · obtain ⟨j, D, hj, hDV, hja⟩ := exists_disc hφ ha isOpen_univ (mem_univ a)
    have hD : D ⊆ S := fun z hz ↦ (hDV hz).1
    have hball : ball (0 : Fin 2 → ℝ) (1 / 16) ⊆ plBall 2 := fun z hz ↦
      (plBall_eq_closedBall 2).ge (mem_closedBall_zero_iff.2
        ((mem_ball_zero_iff.1 hz).le.trans (by norm_num)))
    refine Filter.mem_of_superset (hja ▸ image_mem_nhdsWithin hφ isOpen_ball
      (hj.isPiecewiseAffineOn.1.mono hball) (hj.bijOn.injOn.mono hball)
      (fun z hz ↦ hD (hj.bijOn.mapsTo (hball hz))) (mem_ball_self (by norm_num))) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨K, hK, hK0, hKout, hKc⟩ := exists_carry (γ := fun t : ℝ ↦ t • z) (ρ := 1 / 8) (R := 1)
      ((isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.id ℝ ℝ).smulRight z).toContinuousAffineMap _).congr
          fun t _ ↦ by simp) (zero_smul _ _) (fun t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
          (mem_ball_zero_iff.1 hz).le).trans (by norm_num)) (by norm_num)
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hu : IsotopicToId (closedBall 0 1) (∅ ∪ {w | 1 ≤ ‖w‖}) fun w ↦ K (w, 1) :=
      ⟨K, hK, fun w _ ↦ hK0 w, fun w _ ↦ rfl, fun w hw t ht ↦
        hKout t ht w (hw.1.resolve_left id)⟩
    obtain ⟨v, hv, hvj⟩ := exists_isotopy_supported hφ hj hD hu
    refine ⟨v, hv.mono fun w hw ↦ hw.1.elim, ?_⟩
    rw [← hja, hvj 0 (Ends.zero_mem_plBall_sdiff 1).1, hKc 1 h1I 0 (by simp), one_smul, zero_add]
  · obtain ⟨u, hu, rfl⟩ := hab
    obtain ⟨u', hu', rfl⟩ := hbc
    exact ⟨u' ∘ u, hu'.comp hu, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hab
    obtain ⟨u', hu', hinv⟩ := hS.exists_inverse hu.isPiecewiseAffineBijOn
    exact ⟨u', hu.symm hS hinv.1, hinv.1 ha⟩

end Canon.MarkedSphere
