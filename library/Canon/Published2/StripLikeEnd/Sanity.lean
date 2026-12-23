/-
Tests for strip-like ends.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.Links2.HalfStrip
import Canon.Published2.StripLikeEnd

/-!
# Tests for strip-like ends

The map `z ↦ e^{iπz}` is a strip-like end of the upper half plane punctured at the origin, and the
coordinates of the strip give strip-like ends of the punctured triangle of
`FloerAnalysis.IsTriangleFamily`.  Maps that miss one of the conditions are not strip-like ends.
-/

namespace Published2.StripLikeEnd.Sanity

open Complex Filter Set Topology Published2.Links

open scoped Real ContDiff

/-- The half strip with time going to `∞`. -/
theorem mem_halfStrip_one {z : ℂ} : z ∈ halfStrip 1 ↔ z.re ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ z.im := by
  simp [halfStrip]

/-- The half strip with time going to `-∞`. -/
theorem mem_halfStrip_neg_one {z : ℂ} :
    z ∈ halfStrip (-1) ↔ z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ≤ 0 := by
  simp [halfStrip]

/-- A differentiable map of the plane is holomorphic on the half strip. -/
theorem mdifferentiableOn {ε : ℂ → ℂ} {S : Set ℂ} (h : DifferentiableOn ℂ ε S) :
    MDifferentiableOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ε S :=
  mdifferentiableOn_iff_differentiableOn.2 h

/-- **The upper half plane.**  The map `z ↦ e^{iπz}` is a strip-like end of the closed upper half
plane punctured at the origin. -/
theorem isStripLikeEnd_halfPlane :
    IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im} \ {0}) 0 fun z => cexp (π * I * z) :=
  { notMem := fun h => h.2 rfl
    mdifferentiableOn := mdifferentiableOn (by fun_prop)
    injOn := HalfStrip.injOn_exp fun z hz => hz.1
    mapsTo := fun z hz => ⟨HalfStrip.im_exp_nonneg hz.1, exp_ne_zero _⟩
    mem_frontier_iff := fun z hz => HalfStrip.mem_frontier_halfPlane_iff.trans
      (HalfStrip.im_exp_eq_zero_iff hz.1)
    tendsto := HalfStrip.tendsto_exp.mono_left (inf_le_left.trans (by simp)) }

/-- Turning the half strip by half a turn exchanges the two kinds of ends. -/
theorem comp_one_sub {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold (modelWithCornersSelf ℂ ℂ) ∞ M] {σ : ℤˣ} {D : Set M} {ζ : M} {ε : ℂ → M}
    (h : IsStripLikeEnd σ D ζ ε) :
    IsStripLikeEnd (-σ) D ζ fun z => ε (1 - z) := by
  have hm : MapsTo (fun z : ℂ => 1 - z) (halfStrip (-σ)) (halfStrip σ) := fun z hz =>
    ⟨⟨by simpa using hz.1.2, by simpa using hz.1.1⟩, by simpa using hz.2⟩
  refine ⟨h.notMem, h.mdifferentiableOn.comp (mdifferentiableOn (by fun_prop)) hm,
    h.injOn.comp (sub_right_injective.injOn) hm, h.mapsTo.comp hm, fun z hz => ?_, ?_⟩
  · rw [h.mem_frontier_iff _ (hm hz)]
    simp only [sub_re, one_re]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  · refine h.tendsto.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, ?_⟩)
    · refine (tendsto_comap.congr fun z => ?_).mono_left inf_le_left
      simp
    · exact (tendsto_principal_principal.2 hm).mono_left inf_le_right

/-- **The triangle.**  The coordinates of the strip, from the time `1` on, are a strip-like end at
the vertex `i` of the triangle of the library, the unit disk without its three vertices. -/
theorem isStripLikeEnd_triangle :
    IsStripLikeEnd 1 FloerAnalysis.puncturedTriangle I fun z =>
      HeegaardFloer.stripMap (z + I) := by
  refine ⟨fun h => h.2 (by simp), mdifferentiableOn fun z hz => ?_, ?_, fun z hz => ?_,
    fun z hz => ?_, ?_⟩
  · exact ((HeegaardFloer.hasDerivAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
      (by simpa using hz.1.1) (by simpa using hz.1.2))).comp_add_const z I).differentiableAt
        |>.differentiableWithinAt
  · exact (HalfStrip.injOn_stripMap (S := {z | z.re ∈ Icc (0 : ℝ) 1}) fun z hz => hz).comp
      (add_left_injective I).injOn fun z hz => by simpa using hz.1
  · have hre : (z + I).re ∈ Icc (0 : ℝ) 1 := by simpa using hz.1
    have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
    have hP := HeegaardFloer.halfPlanePoint_stripMap hE
    refine ⟨mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le hre.1 hre.2), ?_⟩
    rintro (h | h | h)
    · exact HeegaardFloer.stripMap_ne_neg_I hE h
    · have h1 : ‖cexp (π * I * (z + I))‖ = 1 := by
        rw [← hP, show HeegaardFloer.stripMap (z + I) = -1 from h, HeegaardFloer.halfPlanePoint]
        have : ‖(1 : ℂ) + I * -1‖ = ‖(1 : ℂ) - I * -1‖ := by
          rw [← norm_conj]
          simp [sub_eq_add_neg]
        rw [norm_div, norm_mul, norm_I, one_mul, this, div_self]
        intro h0
        have := congrArg re (norm_eq_zero.1 h0)
        simp at this
      have h2 : (π * I * (z + I)).re = -(π * (z.im + 1)) := by simp
      rw [norm_exp, h2, Real.exp_eq_one_iff] at h1
      nlinarith [Real.pi_pos, (mem_halfStrip_one.1 hz).2]
    · rw [show HeegaardFloer.stripMap (z + I) = I from h] at hP
      exact exp_ne_zero _ (hP.symm.trans (by simp [HeegaardFloer.halfPlanePoint]))
  · rw [FloerAnalysis.puncturedTriangle, HalfStrip.mem_frontier_disk_iff (by simp),
      HalfStrip.norm_stripMap_eq_one_iff (by simpa using hz.1)]
    simp
  · refine HalfStrip.tendsto_stripMap.comp (tendsto_comap_iff.2 ?_)
    have : Tendsto (fun z : ℂ => z.im + 1) (comap im atTop) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_comap
    exact (this.congr fun z => by simp).mono_left (inf_le_left.trans (by simp))

/-- **Incoming and outgoing ends.**  Half a turn of the strip gives an end with time going to
`-∞`. -/
theorem isStripLikeEnd_halfPlane_neg :
    IsStripLikeEnd (-1) ({z : ℂ | 0 ≤ z.im} \ {0}) 0 fun z => cexp (π * I * (1 - z)) :=
  comp_one_sub isStripLikeEnd_halfPlane

/-- An end leaves every compact part of the surface. -/
theorem eventually_notMem {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold (modelWithCornersSelf ℂ ℂ) ∞ M] [T2Space M] {σ : ℤˣ} {D K : Set M} {ζ : M}
    {ε : ℂ → M} (h : IsStripLikeEnd σ D ζ ε) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ R : ℝ, ∀ z ∈ halfStrip σ, R ≤ ((σ : ℤ) : ℝ) * z.im → ε z ∉ K := by
  have hζ : Kᶜ ∈ 𝓝 ζ := hK.isClosed.isOpen_compl.mem_nhds fun hm => h.notMem (hKD hm)
  have h1 := h.tendsto hζ
  rw [mem_map, mem_inf_principal, mem_comap] at h1
  obtain ⟨U, hU, hsub⟩ := h1
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hU
  exact ⟨R, fun z hz hRz => hsub (hR _ hRz) hz⟩

/-- The puncture is to be missing from the surface. -/
theorem not_isStripLikeEnd_of_mem :
    ¬ IsStripLikeEnd 1 {z : ℂ | 0 ≤ z.im} 0 fun z => cexp (π * I * z) := fun h =>
  h.notMem (by simp)

/-- A coordinate that reverses the orientation is not a strip-like end. -/
theorem not_isStripLikeEnd_conj :
    ¬ IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im} \ {0}) 0
      fun z => -(starRingEnd ℂ) (cexp (π * I * z)) := by
  intro h
  have hz : halfStrip 1 ∈ 𝓝 (1 / 2 + I : ℂ) := by
    have h1 : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im} :=
      (isOpen_lt continuous_const continuous_re).inter
        ((isOpen_lt continuous_re continuous_const).inter
          (isOpen_lt continuous_const continuous_im))
    refine mem_of_superset (h1.mem_nhds ⟨?_, ?_, ?_⟩) fun z hz =>
      mem_halfStrip_one.2 ⟨⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩ <;> norm_num
  have hd := (mdifferentiableOn_iff_differentiableOn.1 h.mdifferentiableOn).differentiableAt hz
  have h1 := hd.hasFDerivAt.restrictScalars ℝ
  have h2 : HasDerivAt (fun z => cexp (π * I * z)) (cexp (π * I * (1 / 2 + I)) * (π * I))
      (1 / 2 + I) := by
    simpa using ((hasDerivAt_id' (1 / 2 + I : ℂ)).const_mul ((π : ℂ) * I)).cexp
  have h3 := ((conjCLE.hasFDerivAt).comp (1 / 2 + I : ℂ) (h2.hasFDerivAt.restrictScalars ℝ)).neg
  have h4 := h1.unique h3
  have e1 := DFunLike.congr_fun h4 (1 : ℂ)
  have e2 := DFunLike.congr_fun h4 I
  simp only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, neg_apply,
    deriv.fun_neg', ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul, map_mul,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    conj_ofReal, conj_I, map_one] at e1 e2
  have h5 : (starRingEnd ℂ) (cexp (π * I * (1 / 2 + I))) ≠ 0 := by simp
  generalize (starRingEnd ℂ) (cexp (π * I * (1 / 2 + I))) = A at e1 e2 h5
  generalize deriv (fun z => (starRingEnd ℂ) (cexp (π * I * z))) (1 / 2 + I) = d at e1 e2
  have h6 : A * (π * I) = 0 := by
    linear_combination (-1 / 2) * e1 - (1 / 2) * I * e2 + (1 / 2) * (A * π * I - d) * I_mul_I
  simp [h5, Real.pi_ne_zero] at h6

/-- The map is to be injective: a half strip that goes round the disk and meets itself is no
strip-like end. -/
theorem not_isStripLikeEnd_of_overlap :
    ¬ IsStripLikeEnd 1 (Metric.closedBall (0 : ℂ) 1 \ {1}) 1
      fun z => cexp (4 * I * cexp (π * I * z)) := by
  intro h
  obtain ⟨t, ht, hexp⟩ : ∃ t : ℝ, 0 ≤ t ∧ Real.exp (-(π * t)) = π / 4 := by
    refine ⟨Real.log (4 / π) / π, div_nonneg (Real.log_nonneg ?_) Real.pi_pos.le, ?_⟩
    · rw [le_div_iff₀ Real.pi_pos, one_mul]
      exact Real.pi_le_four
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  have e1 : cexp (π * I * (t * I)) = π / 4 := by
    rw [show (π : ℂ) * I * (t * I) = ((-(π * t) : ℝ) : ℂ) by
      push_cast; linear_combination (π * t : ℂ) * I_mul_I, ← ofReal_exp, hexp]
    push_cast
    rfl
  have e2 : cexp (π * I * (1 + t * I)) = -(π / 4) := by
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I, e1]
    ring
  have := h.injOn (x₁ := t * I) (x₂ := 1 + t * I) (mem_halfStrip_one.2 (by simpa using ht))
    (mem_halfStrip_one.2 (by simpa using ht)) (by
      simp only [e1, e2]
      rw [show 4 * I * ((π : ℂ) / 4) = π * I by ring,
        show 4 * I * -((π : ℂ) / 4) = -(π * I) by ring, exp_neg, exp_pi_mul_I]
      norm_num)
  simp at this

/-- The other side of the boundary does not count. -/
theorem not_isStripLikeEnd_neg :
    ¬ IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im} \ {0}) 0 fun z => -cexp (π * I * z) := by
  intro h
  have h1 := (h.mapsTo (x := 1 / 2) (mem_halfStrip_one.2 (by norm_num))).1
  rw [show (π : ℂ) * I * (1 / 2) = π / 2 * I by ring] at h1
  norm_num [exp_pi_div_two_mul_I] at h1

/-- A sector inside the surface is no strip-like end: the edges are to go to the boundary. -/
theorem not_isStripLikeEnd_sector :
    ¬ IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im} \ {0}) 0 fun z => cexp (π * I * ((z + 1) / 3)) := by
  intro h
  have h1 := (h.mem_frontier_iff 0 (mem_halfStrip_one.2 (by norm_num))).2 (by simp)
  rw [HalfStrip.mem_frontier_halfPlane_iff, HalfStrip.im_exp_eq_zero_iff (by norm_num)] at h1
  norm_num at h1

/-- The short edge of the half strip is not to touch the boundary. -/
theorem not_isStripLikeEnd_halfDisk :
    ¬ IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ 1} \ {0}) 0 fun z => cexp (π * I * z) := by
  intro h
  have hmem : (1 / 2 : ℂ) ∈ halfStrip 1 := mem_halfStrip_one.2 (by norm_num)
  have h1 := (h.mem_frontier_iff _ hmem).1 ⟨subset_closure (h.mapsTo hmem), fun hi => ?_⟩
  · norm_num at h1
  · have h2 := interior_mono (t := Metric.closedBall (0 : ℂ) 1)
      (fun z hz => mem_closedBall_zero_iff.2 hz.1.2) hi
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, norm_exp] at h2
    simp at h2

/-- The end goes to the puncture and to no other point. -/
theorem not_isStripLikeEnd_of_ne :
    ¬ IsStripLikeEnd 1 ({z : ℂ | 0 ≤ z.im} \ {0}) (-I) fun z => cexp (π * I * z) := by
  intro h
  have hF : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop
      (comap (fun z => (((1 : ℤˣ) : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip 1)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp), ?_⟩
    exact tendsto_principal.2 ((eventually_ge_atTop 0).mono fun t ht =>
      mem_halfStrip_one.2 (by simpa using ht))
  have h1 := tendsto_nhds_unique (h.tendsto.comp hF) (isStripLikeEnd_halfPlane.tendsto.comp hF)
  simp at h1

/-- **Families that are constant along the end.**  If from some time on the family is a continuous
path in the coordinates of the end, it is asymptotic to this path. -/
theorem isAsymptoticTo_of_eq {M 𝒥 : Type*} [TopologicalSpace 𝒥] {σ : ℤˣ}
    {ε : ℂ → M} {J : M → 𝒥} {J₀ : ℝ → 𝒥} {R : ℝ} (hJ₀ : ContinuousOn J₀ (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, J (ε (s + ((σ : ℤ) : ℝ) * t * I)) = J₀ s) :
    IsAsymptoticTo σ ε J J₀ := fun s hs =>
  (Tendsto.comp (hJ₀ s hs) tendsto_fst).congr' <| by
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (eventually_ge_atTop R)] with p hp
    exact (h p.1 hp.1 p.2 hp.2).symm

/-- A family approaches at most one path. -/
theorem eqOn_of_isAsymptoticTo {M 𝒥 : Type*} [TopologicalSpace 𝒥] [T2Space 𝒥]
    {σ : ℤˣ} {ε : ℂ → M} {J : M → 𝒥} {J₀ J₁ : ℝ → 𝒥} (h₀ : IsAsymptoticTo σ ε J J₀)
    (h₁ : IsAsymptoticTo σ ε J J₁) : EqOn J₀ J₁ (Icc 0 1) := fun s hs => by
  have : (𝓝[Icc 0 1] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hs)
  exact tendsto_nhds_unique (h₀ s hs) (h₁ s hs)

/-- The argument of a point of the upper half plane is `π s` in the coordinates of the end. -/
theorem isAsymptoticTo_arg :
    IsAsymptoticTo 1 (fun z => cexp (π * I * z)) arg fun s => π * s :=
  isAsymptoticTo_of_eq (R := 0) (by fun_prop) fun s hs t _ => by
    rw [HeegaardFloer.arg_exp_pi_I_mul (by simp; linarith [hs.1]) (by simpa using hs.2)]
    simp

/-- The path is followed in the direction of `s`. -/
theorem not_isAsymptoticTo_arg :
    ¬ IsAsymptoticTo 1 (fun z => cexp (π * I * z)) arg fun s => π * (1 - s) := fun h => by
  have := eqOn_of_isAsymptoticTo isAsymptoticTo_arg h (left_mem_Icc.2 zero_le_one)
  simp [Real.pi_ne_zero.symm] at this

/-- At an end with time going to `-∞` the limit is taken there. -/
theorem not_isAsymptoticTo_neg_one :
    ¬ IsAsymptoticTo (-1) (fun z => z) (fun z => Real.exp (-z.im)) fun _ => 0 := fun h => by
  have h1 := (h 0 (left_mem_Icc.2 zero_le_one)).comp
    ((tendsto_const_pure.mono_right (pure_le_nhdsWithin (left_mem_Icc.2 zero_le_one))).prodMk
      tendsto_id)
  refine not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_exp_atTop) 0 (h1.congr fun t => ?_)
  simp

/-- Convergence for each `s` is not enough: here the maximum over `s` stays the same. -/
theorem not_isAsymptoticTo_of_bump :
    ¬ IsAsymptoticTo 1 (fun z => z) (fun z => z.re * z.im * Real.exp (-(z.re * z.im)))
      fun _ => 0 := fun h => by
  have h1 := (h 0 (left_mem_Icc.2 zero_le_one)).comp
    ((tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero, (eventually_ge_atTop (1 : ℝ)).mono
      fun t ht => mem_Icc.2 ⟨by positivity, inv_le_one_of_one_le₀ ht⟩⟩).prodMk tendsto_id)
  have h2 : Tendsto (fun _ : ℝ => Real.exp (-1)) atTop (𝓝 0) :=
    h1.congr' ((eventually_ge_atTop 1).mono fun t ht => by
      have : t ≠ 0 := by positivity
      simp [this])
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique tendsto_const_nhds h2)

end Published2.StripLikeEnd.Sanity
