/-
Tests of surgery along a framed 0-sphere on a link.
-/
import Canon.Lemmas.Links3.Knot.SphereSum
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Published3.Knot.ZeroSphereSurgery

/-!
# Tests of surgery along a framed 0-sphere on a link

* `IsZeroSphereSurgery.isSurgery`: the manifold is the result of surgery along the framed 0-sphere.
* `IsZeroSphereSurgery.exists_tube`: in the tube the new link is `[-1, 1] × {(±1, 0, 0)}`.
* `isZeroSphereSurgery_zeroSphere`: two 3-spheres with a great circle in each, joined at two points
  of the circles, give the 3-sphere with a great circle, in one of its two directions
  (`not_isZeroSphereSurgery_reverse`).
* `not_isFramedZeroSphereAlong_reorient`: with one of the two circles reversed, the same balls do
  not lie along the link.
-/

namespace Published3

open scoped Manifold ContDiff Topology
open Metric Set Knot Knot.SphereSum

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {m : ℕ}
  {S : Manifold.FramedSphere.Embedding o 0 3} {L : Link (𝓡 3) M n}
  {o' : Manifold.Orientation (𝓡 3) N} {i : N → M} {K : Link (𝓡 3) N m}

/-- The manifold of the result is that of surgery along the framed 0-sphere. -/
theorem IsZeroSphereSurgery.isSurgery (h : IsZeroSphereSurgery S L o' i K) : S.IsSurgery o' := by
  obtain ⟨-, B, hB, hi, hinj, hp, himg, -⟩ := h
  exact ⟨i, B, hB, hi, hinj, hp, himg⟩

/-- **The link in the tube.** The new manifold contains the tube `[-1, 1] × S²`, and the new link
consists there of the segments `[-1, 1] × {(±1, 0, 0)}`. -/
theorem IsZeroSphereSurgery.exists_tube (h : IsZeroSphereSurgery S L o' i K) :
    ∃ g : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N,
      InjOn g (closedBall 0 1 ×ˢ univ) ∧
      ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ g (ball 0 1 ×ˢ univ) ∧
      ∀ s ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ v, g (s, v) ∈ K.carrier ↔
        (v : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  obtain ⟨hS, B, ⟨g, hinj, hsm, hbij, hB, hglue⟩, hi, hiinj, hp, himg, hK, -⟩ := h
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  refine ⟨g, hinj, hsm, ?_⟩
  have hBc : IsClosed B := by
    rw [hB]
    exact ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn (hsm.continuousOn.mono
      (prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos)) Subset.rfl))).isClosed
  -- off the belt sphere
  have hoff : ∀ y ∉ B, y ∈ K.carrier ↔ i y ∈ L.carrier := by
    intro y hy
    rw [hK]
    refine ⟨fun h => ?_, fun h => subset_closure ⟨h, hy⟩⟩
    by_contra hyL
    have h1 : i ⁻¹' L.carrierᶜ ∈ 𝓝 y := (hi ⟨y, hy⟩).contMDiffAt.continuousAt.preimage_mem_nhds
      (L.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hyL)
    obtain ⟨z, hz, hz', -⟩ := mem_closure_iff_nhds.1 h _ h1
    exact hz hz'
  have hmem : ∀ s ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, s ≠ 0 → ∀ v, g (s, v) ∉ B ∧
      (i (g (s, v)) ∈ L.carrier ↔
        (v : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (v : EuclideanSpace ℝ (Fin 3)) 2 = 0) := by
    intro s hs hs0 v
    have hθ : 0 < ‖s‖ := norm_pos_iff.2 hs0
    have hs1 : ‖s‖ ≤ 1 := (mem_ball_zero_iff.1 hs).le
    let u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨‖s‖⁻¹ • s, by simp [norm_smul, hθ.ne']⟩
    let w : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨‖s‖ • v, by simpa [norm_smul] using hs1⟩
    have hu : ‖s‖ • (u : EuclideanSpace ℝ (Fin 1)) = s := by
      simp [u, smul_smul, mul_inv_cancel₀ hθ.ne']
    have h1 := hglue u v w ‖s‖ ⟨hθ, hs1⟩ rfl
    rw [hu] at h1
    constructor
    · rw [hB]
      rintro ⟨⟨r, v'⟩, ⟨hr, -⟩, hgq⟩
      obtain rfl : r = 0 := hr
      have h2 : (0, v') = (s, v) := hinj (mk_mem_prod (mem_closedBall_self zero_le_one)
        (mem_univ v')) (mk_mem_prod (ball_subset_closedBall hs) (mem_univ v)) hgq
      exact hs0 (Prod.mk.inj h2).1.symm
    · rw [h1, hS.1]
      simp [w, hs0]
  intro s hs v
  by_cases hs0 : s = 0
  · subst hs0
    constructor
    · intro hv
      by_contra hv'
      have hV : IsOpen {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ¬ ((v : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (v : EuclideanSpace ℝ (Fin 3)) 2 = 0)} := by
        have h2 : ∀ j : Fin 3, Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
            (v : EuclideanSpace ℝ (Fin 3)) j := fun j =>
          (EuclideanSpace.proj j (𝕜 := ℝ)).continuous.comp continuous_subtype_val
        exact ((isClosed_eq (h2 1) continuous_const).inter
          (isClosed_eq (h2 2) continuous_const)).isOpen_compl
      have h1 : g '' (ball 0 1 ×ˢ {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ¬ ((v : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (v : EuclideanSpace ℝ (Fin 3)) 2 = 0)}) ∈
            𝓝 (g (0, v)) := by
        have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
          (BoundarylessManifold.isInteriorPoint' (I := (𝓡 1).prod (𝓡 2)) (0, v)) (f := g)
          (((isOpen_ball.prod isOpen_univ).eventually_mem ⟨hs, mem_univ v⟩).mono fun q hq =>
            hsm.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hq)) (hbij _ ⟨hs, mem_univ v⟩)
        rw [← hloc.map_nhds_eq']
        exact Filter.image_mem_map ((isOpen_ball.prod hV).mem_nhds ⟨hs, hv'⟩)
      rw [hK] at hv
      obtain ⟨z, ⟨⟨s, v'⟩, ⟨hs', hv''⟩, rfl⟩, hz', hzB⟩ := mem_closure_iff_nhds.1 hv _ h1
      have hs0 : s ≠ 0 := fun h => hzB (by
        rw [hB, h]
        exact mem_image_of_mem g (mk_mem_prod rfl (mem_univ v')))
      exact hv'' ((hmem s hs' hs0 v').2.1 hz')
    · intro hv
      rw [hK]
      have h1 : Filter.Tendsto (fun θ : ℝ =>
          g (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), v)) (𝓝[>] 0)
          (𝓝 (g (0, v))) := by
        have h2 : ContinuousAt g (0, v) := hsm.continuousOn.continuousAt
          ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hs, mem_univ v⟩)
        refine h2.tendsto.comp (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds)
        have h3 : Continuous fun θ : ℝ =>
            (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), v) := by fun_prop
        simpa using h3.tendsto 0
      refine mem_closure_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
      have h4 := hmem (θ • EuclideanSpace.single 0 1)
        (by simpa [norm_smul, abs_of_pos hθ.1] using hθ.2) (by simpa using hθ.1.ne') v
      exact ⟨h4.2.2 hv, h4.1⟩
  · rw [hoff _ (hmem s hs hs0 v).1, (hmem s hs hs0 v).2]

/-- The balls about a point of each of two great circles, one in each of two 3-spheres, form a
framed 0-sphere along the link of the two circles. -/
theorem isFramedZeroSphereAlong_zeroSphere : IsFramedZeroSphereAlong zeroSphere poleCircles := by
  refine ⟨fun u w => ?_, fun u => if 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 then 0 else 1,
    fun u y => if 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 then Real.pi + 2 * Real.arctan y
      else Real.pi - 2 * Real.arctan y, fun u w h1 h2 => ?_, Manifold.sphereZeroPos, ?_, ?_⟩
  · have hw : ‖(w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + 1 ≠ 0 := by positivity
    show caps (u, w) ∈ _ ↔ _
    rcases Manifold.coe_sphere_zero_apply_pos_or_neg u with hu | hu
    · rw [caps_of_pos hu, (mem_carrier_poleCircles _).1, mem_carrier_poleCircle, stereoInv_apply]
      simp [hw]
    · rw [caps_of_neg hu, (mem_carrier_poleCircles _).2, mem_carrier_poleCircle, stereoInv_apply]
      simp [hw]
  · refine Eq.trans ?_ (Eq.refl (caps (u, w)))
    rcases Manifold.coe_sphere_zero_apply_pos_or_neg u with hu | hu
    · simp [caps_eq_of_pos hu h1 h2, hu]
    · simp [caps_eq_of_neg hu h1 h2, hu.le.not_gt]
  · intro y _ z _ h
    simpa using h
  · intro y _ z _ h
    have h1 : ¬ (0 : ℝ) <
        (-Manifold.sphereZeroPos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0 := by simp
    beta_reduce
    rw [if_neg h1, if_neg h1]
    linarith [Real.arctan_strictMono h]

/-- **The direction matters.** With the second circle reversed, the link runs through both diameters
in the same direction, and the framed 0-sphere does not lie along it. -/
theorem not_isFramedZeroSphereAlong_reorient :
    ¬ IsFramedZeroSphereAlong zeroSphere (poleCircles.reorient ![false, true]) := by
  rintro ⟨-, l, t, h, u, -, hu⟩
  have hw : ∀ y ∈ Icc (-1 : ℝ) 1, (!₂[y, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_three]
    simpa [abs_le] using hy
  have key : ∀ (j : Fin 2) (f : ℝ → ℝ), StrictMono f → (∀ y ∈ Icc (-1 : ℝ) 1,
      caps (-u, !₂[y, 0, 0]) = poleCircles.reorient ![false, true] j (f y)) → False := by
    intro j f hf hj
    refine not_strictAntiOn_of_sub_eq (hf.strictMonoOn _) (fun y hy => ?_) hu
    have h1 := h (-u) ⟨_, hw y hy⟩ rfl rfl
    exact ((poleCircles.reorient ![false, true]).injective (h1.trans (hj y hy))).2
  rcases Manifold.coe_sphere_zero_apply_pos_or_neg (-u) with h1 | h1
  · exact key 0 (fun y => Real.pi + 2 * Real.arctan y)
      (fun y z hyz => by simpa using hyz) fun y _ => caps_eq_of_pos h1 rfl rfl
  · refine key 1 (fun y => -(Real.pi - 2 * Real.arctan y)) (fun y z hyz => by simpa using hyz)
      fun y _ => (caps_eq_of_neg h1 rfl rfl).trans ?_
    show _ = poleCircles 1 (- -(Real.pi - 2 * Real.arctan y))
    rw [neg_neg]
    rfl

/-- **The sum of two unknots.** Surgery along this framed 0-sphere turns the two 3-spheres with a
great circle in each into the 3-sphere with a great circle. -/
theorem isZeroSphereSurgery_zeroSphere :
    IsZeroSphereSurgery zeroSphere poleCircles (Manifold.sphereOrientation 3) cut poleCircle := by
  refine ⟨isFramedZeroSphereAlong_zeroSphere, equator, ⟨tube, tube_injective.injOn,
    contMDiff_tube.contMDiffOn, fun q _ => bijective_mfderiv_tube q, tube_image_zero.symm, ?_⟩,
    isLocalDiffeomorphOn_cut, injOn_cut, fun y hy => preservesAt_cut hy, cut_image,
    carrier_poleCircle_eq_closure, fun j t ht => ?_⟩
  · intro u v w θ hθ hw
    rw [cut_tube u v hθ.1, ← hw]
    rfl
  · obtain ⟨l, hl⟩ := exists_cut_poleCircle j ht
    exact ⟨l, fun s => 2 * s, fun _ _ h => by simpa using h, hl⟩

/-- **The direction of the sum.** With the same identification of the points the 3-sphere with the
great circle in the other direction is not the result. -/
theorem not_isZeroSphereSurgery_reverse : ¬ IsZeroSphereSurgery zeroSphere poleCircles
    (Manifold.sphereOrientation 3) cut poleCircle.reverse := by
  rintro ⟨-, B, -, -, -, -, himg, hK, hdir⟩
  -- a point of the circle off the belt sphere
  obtain ⟨t, ht⟩ : ∃ t, poleCircle.reverse 0 t ∉ B := by
    have h1 : (closure (cut ⁻¹' poleCircles.carrier \ B)).Nonempty :=
      hK ▸ ⟨_, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 h1
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (hK.ge (subset_closure hy))
    exact ⟨t, Subsingleton.elim j 0 ▸ hy.2⟩
  -- it lies off the equator, which the cut carries to a centre
  have ht' : poleCircle 0 (-t) ∉ equator := fun h =>
    himg.le (mem_image_of_mem cut ht) (cut_mem_core h)
  obtain ⟨l, f, hf, h1⟩ := hdir 0 t ht
  obtain ⟨l', h2⟩ := exists_cut_poleCircle 0 ht'
  have h3 : ∀ᶠ s in 𝓝 t, ∃ k : ℤ, 2 * -s - f s = k * (2 * Real.pi) := by
    filter_upwards [h1, continuous_neg.continuousAt.eventually h2] with s hs hs'
    exact (poleCircles.injective (hs'.symm.trans hs)).2
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine not_strictAntiOn_of_sub_eq (f := fun y => f (t + ε / 2 * y))
    (t := fun y => 2 * -(t + ε / 2 * y)) (fun y _ z _ h => hf (by gcongr))
    (fun y hy => h4 _ ?_) fun y _ z _ h => ?_
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Real.norm_of_nonneg (by positivity)]
    nlinarith [abs_le.2 hy, Real.norm_eq_abs y]
  · beta_reduce
    nlinarith

end Published3
