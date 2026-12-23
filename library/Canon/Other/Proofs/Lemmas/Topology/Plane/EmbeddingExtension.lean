import Canon.Other.Proofs.Lemmas.Topology.MovePoint
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# Embedded discs of the plane extend to embeddings of the plane

By the Jordan–Schoenflies theorem, applied to the inverted curve, an embedding of a closed disc in
the plane continues beyond the disc. The same then holds for every plane convex body.

## Main results

* `Canon.exists_isOpenEmbedding_eqOn_closedBall`: the closed disc.
* `Canon.exists_isOpenEmbedding_eqOn_convex`: a convex body.
-/

noncomputable section

open Complex Set Metric Function Filter Topology Bornology

namespace Canon

/-- An injective continuous map of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_plane {f : ℂ → ℂ} (hf : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hi fun _ hU =>
    isOpen_image_of_continuousOn_injOn hU hf.continuousOn hi.injOn

/-- An embedding of the closed unit disc in the plane extends to an open embedding of the
plane. -/
theorem exists_isOpenEmbedding_eqOn_closedBall {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGi : InjOn G (closedBall 0 1)) :
    ∃ Ψ : ℂ → ℂ, IsOpenEmbedding Ψ ∧ EqOn Ψ G (closedBall 0 1) := by
  classical
  have hsub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set σ : ℂ → ℂ := fun x => (x - G 0)⁻¹ with hσ
  have hcirc : ∀ u : Circle, (u : ℂ)⁻¹ ∈ sphere (0 : ℂ) 1 := fun u => by simp [Circle.norm_coe]
  have hne : ∀ x ∈ sphere (0 : ℂ) 1, G x ≠ G 0 := fun x hx e => by
    rw [hGi (hsub hx) (mem_closedBall_self zero_le_one) e] at hx
    simp at hx
  -- the inverted curve and the disc it bounds
  set γ : Circle → ℂ := fun u => σ (G (u : ℂ)⁻¹) with hγ
  have hγc : Continuous γ :=
    ((hG.comp_continuous (continuous_subtype_val.inv₀ Circle.coe_ne_zero) fun u =>
      hsub (hcirc u)).sub continuous_const).inv₀ fun u => sub_ne_zero.2 (hne _ (hcirc u))
  have hγi : Injective γ := fun u v h => Subtype.ext (inv_injective
    (hGi (hsub (hcirc u)) (hsub (hcirc v)) (sub_left_injective (inv_injective h))))
  obtain ⟨F, hF, hFi, hFγ, hFo, -, -⟩ := exists_jordan_disc_param hγc hγi
  -- the centre of the inversion is inside
  obtain ⟨q, hq, hq0⟩ : (0 : ℂ) ∈ F '' ball 0 1 := by
    by_contra h0
    have h0' : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0 := fun z hz e => by
      rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact h0 ⟨z, hz, e⟩
      · have := hFγ ⟨z, hz⟩
        rw [e] at this
        exact hne _ (hcirc _) (sub_eq_zero.1 (inv_eq_zero.1 this.symm))
    set H : ℂ → ℂ := fun z => G 0 + (F z)⁻¹
    have hH : ContinuousOn H (closedBall 0 1) := continuousOn_const.add (hF.inv₀ h0')
    have hHi : InjOn H (closedBall 0 1) := fun z hz w hw e =>
      hFi hz hw (inv_injective (add_left_cancel e))
    have hedge : H '' sphere 0 1 = G '' sphere 0 1 := by
      have key : ∀ u : Circle, H u = G (u : ℂ)⁻¹ := fun u => by
        simp [H, hFγ u, hγ, hσ]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hcirc ⟨z, hz⟩, (key ⟨z, hz⟩).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hcirc ⟨z, hz⟩, (key ⟨z⁻¹, hcirc ⟨z, hz⟩⟩).trans (by simp)⟩
    obtain ⟨z, hz, hz0⟩ := (image_ball_eq_of_image_sphere hH hHi hG hGi hedge).symm.le
      (mem_image_of_mem G (mem_ball_self one_pos))
    exact h0' z (ball_subset_closedBall hz) (by simpa [H] using hz0)
  -- put it at the origin
  obtain ⟨r, hr0, hr⟩ := exists_homeomorph_move_zero (mem_ball_zero_iff.1 hq)
  have hrb : MapsTo r (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    by_contra h
    exact h (by rwa [r.injective (hr _ h)])
  have hrs : ∀ z ∈ sphere (0 : ℂ) 1, r z = z := by
    intro z hz
    have : Tendsto (fun t : ℝ => r ((t : ℂ) * z) - (t : ℂ) * z) (𝓝[>] 1) (𝓝 (r z - z)) :=
      ((by fun_prop : Continuous fun t : ℝ => r ((t : ℂ) * z) - (t : ℂ) * z).tendsto' 1 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine sub_eq_zero.1 (tendsto_nhds_unique (this.congr' ?_) tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
    rw [hr _ (by simp [mem_sphere_zero_iff_norm.1 hz, abs_of_pos (zero_lt_one.trans ht), ht]),
      sub_self]
  set P : ℂ → ℂ := F ∘ r
  have hP : ContinuousOn P (closedBall 0 1) := hF.comp r.continuous.continuousOn hrb
  have hPi : InjOn P (closedBall 0 1) := hFi.comp r.injective.injOn hrb
  have hP0 : P 0 = 0 := by simp [P, hr0, hq0]
  have hPs : ∀ z ∈ sphere (0 : ℂ) 1, P z = σ (G z⁻¹) := fun z hz => by
    simpa [P, hrs z hz, hγ] using hFγ ⟨z, hz⟩
  -- the punctured disc avoids the inverted disc
  have hmem : ∀ z : ℂ, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
  have hout : ∀ z, 1 < ‖z‖ → G 0 + (P z⁻¹)⁻¹ ∉ G '' closedBall 0 1 := by
    rintro z hz ⟨x, hx, e⟩
    have hzi : z⁻¹ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
    have hP' : P z⁻¹ ≠ 0 := fun h => by
      have := hPi (ball_subset_closedBall hzi) (mem_closedBall_self zero_le_one) (h.trans hP0.symm)
      norm_num [inv_eq_zero.1 this] at hz
    have hx0 : x ≠ 0 := fun h => hP' (inv_eq_zero.1 (by simpa [h] using e.symm))
    have hxσ : σ (G x) = P z⁻¹ := by simp [hσ, e]
    rw [← ball_union_sphere] at hx
    rcases hx with hx | hx
    swap
    · have hxs : x⁻¹ ∈ sphere (0 : ℂ) 1 := hcirc ⟨x, hx⟩
      have := hPi (ball_subset_closedBall hzi) (hsub hxs)
        (hxσ.symm.trans (by rw [hPs _ hxs, inv_inv]))
      rw [inv_inj.1 this] at hz
      exact hz.ne' (mem_sphere_zero_iff_norm.1 hx)
    set T : Set ℂ := σ ∘ G '' (ball 0 1 \ {0})
    have hT0 : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, G y ≠ G 0 := fun y hy e' =>
      hy.2 (hGi (ball_subset_closedBall hy.1) (mem_closedBall_self zero_le_one) e')
    have hTc : IsPreconnected T := (Sphere2.isPreconnected_ball_diff 0 1).image _
      (((hG.mono fun y hy => ball_subset_closedBall hy.1).sub continuousOn_const).inv₀
        fun y hy => sub_ne_zero.2 (hT0 y hy))
    have hTS : Disjoint T (P '' sphere 0 1) := by
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
      rw [hPs w hw] at hwy
      have := hGi (hsub (hcirc ⟨w, hw⟩)) (ball_subset_closedBall hy.1)
        (sub_left_injective (inv_injective hwy))
      have h1 := mem_ball_zero_iff.1 hy.1
      rw [← this, mem_sphere_zero_iff_norm.1 (hcirc ⟨w, hw⟩)] at h1
      exact lt_irrefl _ h1
    have hTP : T ⊆ P '' ball 0 1 := hTc.subset_left_of_subset_union
      (isOpen_image_of_continuousOn_injOn isOpen_ball (hP.mono ball_subset_closedBall)
        (hPi.mono ball_subset_closedBall))
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hP).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => (em (y ∈ P '' closedBall 0 1)).imp (fun h => by
        rw [← ball_union_sphere, image_union] at h
        exact h.resolve_right (disjoint_left.1 hTS hy)) id)
      ⟨σ (G x), ⟨x, ⟨hx, hx0⟩, rfl⟩, z⁻¹, hzi, hxσ.symm⟩
    -- the inverted disc is unbounded
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hP).isBounded
      |>.subset_closedBall 0
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (mem_closedBall_zero_iff.1
      (hM (mem_image_of_mem P (mem_closedBall_self zero_le_one))))
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousWithinAt_iff.1
      (hG 0 (mem_closedBall_self zero_le_one)) (M + 1)⁻¹ (by positivity)
    set y : ℂ := ((min δ 1 / 2 : ℝ) : ℂ)
    have hy : ‖y‖ = min δ 1 / 2 := by simp [y, abs_of_pos (lt_min hδ one_pos)]
    have hy1 : y ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨mem_ball_zero_iff.2 (hy ▸ by linarith [min_le_right δ 1]), fun h => ?_⟩
      rw [mem_singleton_iff.1 h, norm_zero] at hy
      linarith [lt_min hδ one_pos]
    have hd := hδG (ball_subset_closedBall hy1.1)
      (by rw [dist_zero_right, hy]; linarith [min_le_left δ 1, lt_min hδ one_pos])
    have hle := mem_closedBall_zero_iff.1
      (hM (image_mono ball_subset_closedBall (hTP ⟨y, hy1, rfl⟩)))
    have hpos : 0 < ‖G y - G 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hT0 y hy1))
    rw [dist_eq_norm, lt_inv_comm₀ hpos (by positivity)] at hd
    simp only [comp_apply, hσ, norm_inv] at hle
    linarith
  -- the extension
  set Ψ : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then G z else G 0 + (P z⁻¹)⁻¹
  have hP' : ∀ z : ℂ, 1 ≤ ‖z‖ → P z⁻¹ ≠ 0 := fun z hz h => by
    have := hPi (hmem z hz) (mem_closedBall_self zero_le_one) (h.trans hP0.symm)
    norm_num [inv_eq_zero.1 this] at hz
  have hseam : ∀ z : ℂ, ‖z‖ = 1 → G z = G 0 + (P z⁻¹)⁻¹ := fun z hz => by
    simp [hPs z⁻¹ (by simp [hz]), hσ]
  have hΨ : Continuous Ψ := by
    refine continuous_if_le continuous_norm continuous_const
      (hG.mono fun z hz => mem_closedBall_zero_iff.2 hz) ?_ fun z hz => hseam z hz
    have hz0 : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, z ≠ 0 := fun z hz h => by
      norm_num [h] at hz
    exact continuousOn_const.add
      ((hP.comp (continuousOn_id.inv₀ hz0) fun z hz => hmem z hz).inv₀ fun z hz => hP' z hz)
  refine ⟨Ψ, isOpenEmbedding_plane hΨ fun z w e => ?_,
    fun z hz => if_pos (mem_closedBall_zero_iff.1 hz)⟩
  simp only [Ψ] at e
  split_ifs at e with hz hw hw
  · exact hGi (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) e
  · exact absurd ⟨z, mem_closedBall_zero_iff.2 hz, e⟩ (hout w (not_le.1 hw))
  · exact absurd ⟨w, mem_closedBall_zero_iff.2 hw, e.symm⟩ (hout z (not_le.1 hz))
  · exact inv_injective (hPi (hmem z (not_le.1 hz).le) (hmem w (not_le.1 hw).le)
      (inv_injective (add_left_cancel e)))

/-- An embedding of a plane convex body in the plane extends to an open embedding of the plane. -/
theorem exists_isOpenEmbedding_eqOn_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hne : (interior K).Nonempty) {g : ℂ → ℂ} (hg : ContinuousOn g K) (hgi : InjOn g K) :
    ∃ Ψ : ℂ → ℂ, IsOpenEmbedding Ψ ∧ EqOn Ψ g K := by
  obtain ⟨φ, -, hφ, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hne hKc.isBounded
  rw [hKc.isClosed.closure_eq] at hφ
  have hm : MapsTo φ.symm (closedBall 0 1) K := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hφ.symm.le hz
    simpa using hx
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_isOpenEmbedding_eqOn_closedBall
    (hg.comp φ.symm.continuous.continuousOn hm) (hgi.comp φ.symm.injective.injOn hm)
  exact ⟨Ψ ∘ φ, hΨ.comp φ.isOpenEmbedding,
    fun x hx => (hΨe (hφ ▸ mem_image_of_mem φ hx)).trans (by simp)⟩

end Canon
