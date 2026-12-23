import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RoundLoop
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.SupportedMove
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.TangentChart
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus

/-!
# A puncture chart tangent to a peripheral loop

A loop bounding a once-punctured disc has, after a possible change of direction, a puncture chart
in which it runs along the line `re z = 1`, while the half plane on the side of the origin lies in
the disc.
-/

noncomputable section

open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {U : TopologicalSpace.Opens S} {γ : SimpleClosedCurve I U} {v : S}

/-- `f` is a disc in the surface with inverse `g`, centred at `v`, bounded by `γ`, with `v` as
its only point outside `U`. -/
structure IsPuncturedDisc (γ : SimpleClosedCurve I U) (v : S) (f : ℂ → S) (g : S → ℂ) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  apply_zero : f 0 = v
  left_inv : ∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z
  continuousOn_inv : ContinuousOn g (f '' closedBall 0 1)
  image_sphere : f '' sphere 0 1 = Subtype.val '' γ.range
  mem : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → f z ∈ U
  notMem : v ∉ U
  isOpen : IsOpen (f '' ball 0 1)

/-- A peripheral loop bounds a punctured disc with the puncture at the centre. -/
theorem exists_isPuncturedDisc [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2)
    (hv : γ.IsPeripheralAt v) : ∃ f g, IsPuncturedDisc γ v f g := by
  classical
  obtain ⟨f₀, hf₀, hcirc, hdiff⟩ := hv
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, f₀ z₀ = v := (hdiff.ge (mem_singleton v)).1
  have hvU : v ∉ U := (hdiff.ge (mem_singleton v)).2
  set w : ℂ := (z₀ : ℂ) with hw₀
  have hw : ‖w‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z₀.2) fun h1 => ?_
    obtain ⟨x, -, hx⟩ : v ∈ Subtype.val '' γ.range := hcirc ▸ ⟨z₀, h1, hz₀⟩
    exact hvU (hx ▸ x.2)
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, discShift (-w) z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rcases hz.eq_or_lt with h | h
    exacts [(norm_discShift_eq_one hw' h).le, (norm_discShift_lt_one hw' h).le]
  let f : ℂ → S := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f₀ ⟨_, hmaps z h⟩ else v
  have hf : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), f z = f₀ ⟨_, hmaps z h⟩ := fun z h => dif_pos h
  have hfinj : InjOn f (closedBall 0 1) := fun a ha b hb hab => by
    rw [hf a ha, hf b hb] at hab
    have h := congrArg (fun z : closedBall (0 : ℂ) 1 => discShift w z) (hf₀.injective hab)
    have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, discShift w (discShift (-w) z) = z := fun z hz => by
      have := discShift_neg_discShift hw' (mem_closedBall_zero_iff.1 hz)
      rwa [neg_neg] at this
    simpa [h1 a ha, h1 b hb] using h
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hf₀.continuous.comp ((continuousOn_iff_continuous_domRestrict.1
      (continuousOn_discShift hw')).subtype_mk fun z => hmaps z z.2)).congr fun z => ?_
    exact (hf z z.2).symm
  have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hf0 : f 0 = v := by
    rw [hf 0 h0m, ← hz₀]
    exact congrArg f₀ (Subtype.ext (by simp [discShift, hw₀]))
  have hleft : ∀ z ∈ closedBall (0 : ℂ) 1, invFunOn f (closedBall 0 1) (f z) = z :=
    hfinj.leftInvOn_invFunOn
  have hg : ContinuousOn (invFunOn f (closedBall 0 1)) (f '' closedBall 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (closedBall 0 1 ∩ C), ?_, ?_⟩
    · exact ((isCompact_closedBall 0 1).inter_right hC).image_of_continuousOn
        (hfc.mono inter_subset_left) |>.isClosed
    · ext x
      constructor
      · rintro ⟨hx, z, hz, rfl⟩
        rw [mem_preimage, hleft z hz] at hx
        exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
      · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hx⟩
        exact ⟨by rwa [mem_preimage, hleft z hz], hx⟩
  refine ⟨f, invFunOn f (closedBall 0 1), hfc, hf0, hleft, hg, ?_, fun z hz h0 => ?_, hvU, ?_⟩
  · rw [← hcirc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨_, norm_discShift_eq_one hw' hz, (hf z (mem_closedBall_zero_iff.2 hz.le)).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖discShift w z‖ = 1 := norm_discShift_eq_one hw hz
      refine ⟨discShift w z, mem_sphere_zero_iff_norm.2 hz1, ?_⟩
      rw [hf _ (mem_closedBall_zero_iff.2 hz1.le)]
      exact congrArg f₀ (Subtype.ext (discShift_neg_discShift hw (le_of_eq hz)))
  · by_contra hU
    have hmem : f z ∈ range f₀ \ U := ⟨by rw [hf z hz]; exact mem_range_self _, hU⟩
    rw [hdiff, mem_singleton_iff, ← hf0] at hmem
    exact h0 (hfinj hz h0m hmem)
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he, -⟩ := exists_isPlaneChartAt hE I (f z) BoundarylessManifold.isInteriorPoint
      (O := univ) univ_mem
    set V : Set ℂ := ball 0 1 ∩ f ⁻¹' range e with hV
    have hfb : ContinuousOn f (ball 0 1) := hfc.mono ball_subset_closedBall
    have hVo : IsOpen V := hfb.isOpen_inter_preimage isOpen_ball he.isOpenEmbedding.isOpen_range
    have hev : ∀ u ∈ V, e (invFun e (f u)) = f u := fun u hu => invFun_eq hu.2
    have hi : InjOn (fun u => invFun e (f u)) V := fun a ha b hb hab =>
      hfinj (ball_subset_closedBall ha.1) (ball_subset_closedBall hb.1)
        ((hev a ha).symm.trans ((congrArg e hab).trans (hev b hb)))
    have hc : ContinuousOn (fun u => invFun e (f u)) V :=
      he.isOpenEmbedding.isInducing.continuousOn_iff.2
        ((hfb.mono inter_subset_left).congr fun u hu => hev u hu)
    have hop := he.isOpenEmbedding.isOpenMap _ (isOpen_image_of_continuousOn_injOn hVo hc hi)
    rw [image_image] at hop
    refine mem_of_superset (hop.mem_nhds ⟨z, ⟨hz, 0, he.apply_zero⟩, hev z ⟨hz, 0, he.apply_zero⟩⟩)
      ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu.1, (hev u hu).symm⟩

namespace IsPuncturedDisc

variable {f : ℂ → S} {g : S → ℂ} (hD : IsPuncturedDisc γ v f g)

include hD

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The open disc misses the bounding loop. -/
lemma notMem_image_range {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z ∉ Subtype.val '' γ.range := by
  rw [← hD.image_sphere]
  rintro ⟨u, hu, hfu⟩
  have h := congrArg g hfu
  rw [hD.left_inv u (sphere_subset_closedBall hu), hD.left_inv z (ball_subset_closedBall hz)] at h
  rw [mem_sphere_zero_iff_norm, h] at hu
  exact (mem_ball_zero_iff.1 hz).ne hu

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A connected set off the loop which meets the open disc lies in it. -/
lemma subset_image_ball {P : Set S} (hP : IsPreconnected P)
    (hd : Disjoint P (Subtype.val '' γ.range)) (hne : (P ∩ f '' ball 0 1).Nonempty) :
    P ⊆ f '' ball 0 1 := by
  refine hP.subset_left_of_subset_union hD.isOpen
    (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hD.continuousOn).isClosed.isOpen_compl)
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun x hx => ?_) hne
  by_cases hxD : x ∈ f '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := hxD
    rw [← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact .inl ⟨z, hz, rfl⟩
    · exact absurd (hD.image_sphere ▸ mem_image_of_mem f hz) (disjoint_left.1 hd hx)
  · exact .inr hxD

end IsPuncturedDisc

/-- After a possible change of direction a peripheral loop runs along the line `re z = 1` of a
puncture chart at the puncture, the half plane `re z < 1` of which lies in the open disc. -/
theorem IsPuncturedDisc.exists_tangentPunctureChart [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) {f : ℂ → S} {g : S → ℂ} (hD : IsPuncturedDisc γ v f g) :
    ∃ (γ' : SimpleClosedCurve I U) (ε : ℝ) (e : ℂ → S), γ'.range = γ.range ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      IsPunctureChart I U e v ∧
      (∀ x : ℝ, e (1 + x * Complex.I) = γ' (slowParameter ε x)) ∧
      (∀ z : ℂ, z.re < 1 → e z ∈ f '' ball 0 1) ∧
      ∀ z : ℂ, z.re ≤ 1 → e z ∈ f '' closedBall 0 1 := by
  obtain ⟨ε, Ψ, hε, hε2, hΨ, hsub, haxis, hint⟩ := exists_tangentChart hE γ
    BoundarylessManifold.isInteriorPoint
  -- choose the direction for which the upper half plane is in the disc
  obtain ⟨γ', Ψ', hγ', hΨ', hsub', haxis', hint', hup⟩ :
      ∃ (γ' : SimpleClosedCurve I U) (Ψ' : ℂ → S), γ'.range = γ.range ∧
        IsPlaneChartAt I Ψ' (γ 0 : S) ∧ range Ψ' ⊆ U ∧
        (∀ x : ℝ, Ψ' x = γ' (slowParameter ε x)) ∧
        (∀ z : ℂ, Ψ' z ∈ Subtype.val '' γ.range → z.im = 0) ∧
        ∃ z : ℂ, 0 < z.im ∧ Ψ' z ∈ f '' ball 0 1 := by
    have hx : (γ 0 : S) ∈ f '' sphere 0 1 := hD.image_sphere ▸ ⟨γ 0, ⟨0, rfl⟩, rfl⟩
    obtain ⟨u, hu, hfu⟩ := hx
    have hev : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] u, f z ∈ range Ψ :=
      (((hD.continuousOn u (sphere_subset_closedBall hu)).mono ball_subset_closedBall
        ).eventually_mem (hΨ.isOpenEmbedding.isOpen_range.mem_nhds
          ⟨0, by rw [hΨ.apply_zero, hfu]⟩))
    have hne : (𝓝[ball (0 : ℂ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball 0 one_ne_zero]; exact sphere_subset_closedBall hu)
    obtain ⟨z, ⟨q, hq⟩, hz⟩ := (hev.and self_mem_nhdsWithin).exists
    have hq0 : q.im ≠ 0 := fun h0 => hD.notMem_image_range hz
      ⟨γ (slowParameter ε q.re), ⟨_, rfl⟩, by
        rw [← haxis, show (q.re : ℂ) = q from Complex.ext rfl (by simp [h0]), hq]⟩
    rcases hq0.lt_or_gt with hneg | hpos
    · have hrev : SimpleClosedCurve.IsParameterChange fun t : ℝ => -t :=
        ⟨contDiff_neg, fun t => by simp, -1, .inr rfl, fun t => by push_cast; ring⟩
      refine ⟨γ.reparam _ hrev, fun z => Ψ (-z), γ.range_reparam hrev,
        ⟨hΨ.isOpenEmbedding.comp (Homeomorph.neg ℂ).isOpenEmbedding,
          hΨ.contMDiff.comp contDiff_neg.contMDiff, fun z => ?_, by simp [hΨ.apply_zero]⟩,
        (range_comp_subset_range _ Ψ).trans hsub, fun x => ?_, fun z hz => by
          simpa using hint _ hz, -q, by simpa using hneg, z, hz, by simp [hq]⟩
      · rw [show (fun z => Ψ (-z)) = Ψ ∘ fun z => -z from rfl,
          mfderiv_comp z (hΨ.contMDiff.mdifferentiableAt (by simp))
            (show DifferentiableAt ℝ (fun w : ℂ => -w) z
                by fun_prop).mdifferentiableAt, mfderiv_eq_fderiv, fderiv_fun_neg,
          fderiv_fun_id]
        exact (hΨ.injective_mfderiv _).comp neg_injective
      · show Ψ (-x : ℂ) = (γ (-slowParameter ε x) : S)
        rw [← ofReal_neg, haxis, show slowParameter ε (-x) = -slowParameter ε x by
          simp [slowParameter, Real.arctan_neg, neg_div]]
    · exact ⟨γ, Ψ, rfl, hΨ, hsub, haxis, hint, q, hpos, z, hz, hq.symm⟩
  have hhalf : ∀ z : ℂ, 0 < z.im → Ψ' z ∈ f '' ball 0 1 := fun z hz =>
    hD.subset_image_ball (P := Ψ' '' {z : ℂ | 0 < z.im})
      ((convex_halfSpace_im_gt 0).isPreconnected.image _ hΨ'.contMDiff.continuous.continuousOn)
      (disjoint_left.2 fun x ⟨u, hu, hx⟩ hγx => (ne_of_gt hu) (hint' u (hx ▸ hγx)))
      (let ⟨u, hu, hu'⟩ := hup; ⟨_, ⟨u, hu, rfl⟩, hu'⟩) ⟨z, hz, rfl⟩
  have hvD : v ∈ f '' ball 0 1 := ⟨0, by simp, hD.apply_zero⟩
  obtain ⟨Φ, K, -, hKD, hfix, hΦs, hΦd, hΦv⟩ := exists_isMovedIn (I := I) hE hD.isOpen
    ((convex_ball (0 : ℂ) 1).isPreconnected.image f
      (hD.continuousOn.mono ball_subset_closedBall))
    (fun x _ => BoundarylessManifold.isInteriorPoint) (hhalf Complex.I (by simp)) hvD
  set q : ℂ → ℂ := fun z => Complex.I - Complex.I * z with hq
  have hqd : ∀ z, HasFDerivAt q (-(Complex.I • ContinuousLinearMap.id ℝ ℂ)) z := fun z =>
    ((hasFDerivAt_id z).const_smul Complex.I).const_sub Complex.I
  have hΦK : ∀ x, Φ x ∈ f '' ball 0 1 ↔ x ∈ f '' ball 0 1 := fun x => by
    constructor
    · intro h
      by_contra hx
      rw [hfix x fun hxK => hx (hKD hxK)] at h
      exact hx h
    · intro h
      by_contra hx
      have h1 := Φ.injective (hfix (Φ x) fun hxK => hx (hKD hxK))
      exact hx (h1.symm ▸ h)
  refine ⟨γ', ε, Φ ∘ Ψ' ∘ q, hγ', hε, hε2, ⟨⟨?_, ?_, fun z => ?_, ?_⟩, ?_⟩, fun x => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact Φ.isOpenEmbedding.comp (hΨ'.isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).trans
        (Homeomorph.subLeft Complex.I)).isOpenEmbedding)
  · exact hΦs.comp
        (hΨ'.contMDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff)
  · rw [mfderiv_comp z (hΦs.mdifferentiableAt (by simp))
      ((hΨ'.contMDiff.mdifferentiableAt
          (by simp)).comp z (hqd z).differentiableAt.mdifferentiableAt),
      mfderiv_comp z (hΨ'.contMDiff.mdifferentiableAt (by simp))
        (hqd z).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hqd z).fderiv]
    exact (hΦd _).comp ((hΨ'.injective_mfderiv _).comp
      (show Injective fun a : ℂ => -(Complex.I * a) from
        neg_injective.comp (mul_right_injective₀ Complex.I_ne_zero)))
  · show Φ (Ψ' (q 0)) = v
    simp [hq, hΦv]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, ?_⟩, ?_⟩)
    · rintro _ ⟨⟨z, rfl⟩, hzU⟩
      have hxD : Ψ' (q z) ∈ f '' ball 0 1 := by
        by_contra hx
        have hfx := hfix _ fun hxK => hx (hKD hxK)
        exact hzU (show Φ (Ψ' (q z)) ∈ U from hfx.symm ▸ hsub' (mem_range_self _))
      obtain ⟨u, hu, hfu⟩ := (hΦK _).2 hxD
      by_contra hne
      refine hzU ?_
      show Φ (Ψ' (q z)) ∈ U
      rw [← hfu]
      refine hD.mem u (ball_subset_closedBall hu) fun h0 => hne ?_
      show Φ (Ψ' (q z)) = v
      rw [← hfu, h0, hD.apply_zero]
    · show Φ (Ψ' (q 0)) = v
      simp [hq, hΦv]
    · exact hD.notMem
  · show Φ (Ψ' (q _)) = _
    rw [show q (1 + x * Complex.I) = (x : ℂ) by
        show Complex.I - Complex.I * (1 + x * Complex.I) = (x : ℂ)
        linear_combination -(x : ℂ) * Complex.I_mul_I,
      haxis', hfix _ fun hxK => ?_]
    obtain ⟨u, hu, hfu⟩ := hKD hxK
    exact hD.notMem_image_range hu (hfu ▸ mem_image_of_mem _ (hγ' ▸ mem_range_self _))
  · exact (hΦK _).2 (hhalf _ (by simpa [hq] using hz))
  · rcases hz.lt_or_eq with hlt | heq
    · exact image_mono ball_subset_closedBall ((hΦK _).2 (hhalf _ (by simpa [hq] using hlt)))
    · show Φ (Ψ' (q z)) ∈ _
      rw [show q z = (z.im : ℂ) from Complex.ext (by simp [hq]) (by simp [hq, heq]), haxis']
      have hmem : (γ' (slowParameter ε z.im) : S) ∈ f '' sphere 0 1 :=
        hD.image_sphere ▸ mem_image_of_mem _ (hγ' ▸ mem_range_self _)
      rw [hfix _ fun hxK => ?_]
      · exact image_mono sphere_subset_closedBall hmem
      · obtain ⟨u, hu, hfu⟩ := hKD hxK
        exact hD.notMem_image_range hu (hfu ▸ mem_image_of_mem _ (hγ' ▸ mem_range_self _))

end Canon.Skein

end
