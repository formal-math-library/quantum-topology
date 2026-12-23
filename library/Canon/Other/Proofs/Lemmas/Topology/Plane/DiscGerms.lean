import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMapFamily

/-!
# Families of discs through the origin

A continuous family of embeddings of the closed disc into the plane fixing the origin, one of
them complex linear, is joined on the open disc to a family of complex linear maps by a homotopy
which is constant at the linear ones and stays in every disc about the origin that contains the
images: the Alexander trick and interpolation of angles on the circle reach the normalised Riemann
maps, which are linearised at the origin. So the loops of germs of discs at a point are those of
the nonzero complex numbers.

## Main definitions

* `Canon.IsDiscFamily`: a continuous family of embedded discs through the origin.
* `Canon.DiscFamiliesHomotopic`: homotopy of such families, constant at the linear maps.

## Main results

* `Canon.exists_discFamiliesHomotopic_linear`: every family with a linear member is homotopic to
  a linear one.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology Real

namespace Canon

variable {T : Type*} [TopologicalSpace T]

/-- A map determined by an injective continuous family on a compact set is continuous. -/
lemma continuousOn_of_injOn_family {F : T → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ContinuousOn (fun p : T × ℂ ↦ F p.1 p.2) (univ ×ˢ K)) (hi : ∀ t, InjOn (F t) K)
    {X : Type*} [TopologicalSpace X] {τ : X → T} {g : X → ℂ} {S : Set X} (hτ : ContinuousOn τ S)
    (hg : MapsTo g S K) (hc : ContinuousOn (fun x ↦ F (τ x) (g x)) S) : ContinuousOn g S := by
  intro x hx
  refine hK.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall hg)
    fun y hy hcl ↦ ?_
  obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have ht : Tendsto (fun z ↦ (τ z, g z)) U (𝓝[univ ×ˢ K] (τ x, y)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hτ x hx).mono_left hU).prodMk_nhds hUy,
      (eventually_nhdsWithin_of_forall fun z hz ↦ ⟨mem_univ _, hg hz⟩).filter_mono hU⟩
  exact hi _ hy (hg hx) (tendsto_nhds_unique ((hF (τ x, y) ⟨mem_univ _, hy⟩).tendsto.comp ht)
    ((hc x hx).mono_left hU))

section Circle

/-- The point of the unit circle in direction `θ` from the point `-1`. -/
def antipodalExp (θ : ℝ) : ℂ := -exp (θ * I)

lemma norm_antipodalExp (θ : ℝ) : ‖antipodalExp θ‖ = 1 := by
  rw [antipodalExp, norm_neg, norm_exp_ofReal_mul_I]

lemma antipodalExp_arg_neg {z : ℂ} (hz : ‖z‖ = 1) : antipodalExp (arg (-z)) = z := by
  have h := norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, ofReal_one, one_mul] at h
  rw [antipodalExp, h, neg_neg]

lemma arg_neg_antipodalExp {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) : arg (-antipodalExp θ) = θ := by
  rw [antipodalExp, neg_neg, arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2]
  exact ⟨hθ.1, by linarith [hθ.2]⟩

lemma antipodalExp_pi : antipodalExp π = 1 := by
  rw [antipodalExp, exp_pi_mul_I, neg_neg]

lemma neg_mem_slitPlane {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : -z ∈ slitPlane := by
  refine mem_slitPlane_iff_arg.2 ⟨fun h ↦ h1 ?_, neg_ne_zero.2 fun h ↦ by simp [h] at hz⟩
  rw [← antipodalExp_arg_neg hz, h, antipodalExp_pi]

lemma arg_neg_mem_Ioo {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : arg (-z) ∈ Ioo (-π) π :=
  ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne (mem_slitPlane_iff_arg.1 (neg_mem_slitPlane hz h1)).1⟩

/-- The change of angle of a map of the circle fixing `1`. -/
def angleShift (g : ℂ → ℂ) (z : ℂ) : ℝ := arg (-g z) - arg (-z)

variable [PreconnectedSpace T] {g : T → ℂ → ℂ}

/-- For a connected family of injective maps of the circle fixing `1`, one of them the identity,
the angle increases. -/
lemma strictMonoOn_angle (hc : ContinuousOn (fun p : T × ℂ ↦ g p.1 p.2) (univ ×ˢ sphere 0 1))
    (hm : ∀ t, MapsTo (g t) (sphere 0 1) (sphere 0 1)) (hi : ∀ t, InjOn (g t) (sphere 0 1))
    (h1 : ∀ t, g t 1 = 1) {t₀ : T} (h0 : EqOn (g t₀) id (sphere 0 1)) (t : T) :
    StrictMonoOn (fun θ ↦ arg (-g t (antipodalExp θ))) (Ioo (-π) π) := by
  have hπ := Real.pi_pos
  set A : T → ℝ → ℝ := fun t θ ↦ arg (-g t (antipodalExp θ)) with hA
  have hS : ∀ θ, antipodalExp θ ∈ sphere (0 : ℂ) 1 := fun θ ↦
    mem_sphere_zero_iff_norm.2 (norm_antipodalExp θ)
  have hne : ∀ t, ∀ θ ∈ Ioo (-π) π, g t (antipodalExp θ) ≠ 1 := fun t θ hθ h ↦ by
    have he : antipodalExp θ = 1 := hi t (hS θ) (by simp) (h.trans (h1 t).symm)
    have := arg_neg_antipodalExp (Ioo_subset_Ioc_self hθ)
    rw [he, ← antipodalExp_pi, arg_neg_antipodalExp ⟨by linarith, le_rfl⟩] at this
    linarith [hθ.2]
  have hcont : ∀ t, ∀ θ ∈ Ioo (-π) π, ContinuousAt (fun p : T × ℝ ↦ A p.1 p.2) (t, θ) := by
    intro t θ hθ
    have h : Continuous fun p : T × ℝ ↦ g p.1 (antipodalExp p.2) :=
      hc.comp_continuous (f := fun p : T × ℝ ↦ (p.1, antipodalExp p.2))
        (by unfold antipodalExp; fun_prop) fun p ↦ ⟨mem_univ _, hS p.2⟩
    exact (continuousAt_arg (neg_mem_slitPlane (mem_sphere_zero_iff_norm.1 (hm t (hS θ)))
      (hne t θ hθ))).comp_of_eq h.neg.continuousAt rfl
  have hinj : ∀ t, InjOn (A t) (Ioo (-π) π) := fun t a ha b hb hab ↦ by
    have he : g t (antipodalExp a) = g t (antipodalExp b) := by
      rw [← antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 (hm t (hS a))),
        ← antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 (hm t (hS b)))]
      exact congrArg antipodalExp hab
    rw [← arg_neg_antipodalExp (Ioo_subset_Ioc_self ha), hi t (hS a) (hS b) he,
      arg_neg_antipodalExp (Ioo_subset_Ioc_self hb)]
  have hcA : ∀ t, ContinuousOn (A t) (Ioo (-π) π) := fun t θ hθ ↦
    ((hcont t θ hθ).comp (f := fun θ ↦ (t, θ)) (by fun_prop)).continuousWithinAt
  have h2 : π / 2 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  have h3 : -π / 2 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  set D : T → ℝ := fun t ↦ A t (π / 2) - A t (-π / 2) with hD
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun t ↦
    ((hcont t _ h2).comp (f := fun t ↦ (t, π / 2)) (by fun_prop)).sub
      ((hcont t _ h3).comp (f := fun t ↦ (t, -π / 2)) (by fun_prop))
  have hD0 : ∀ t, D t ≠ 0 := fun t h ↦ by
    linarith [hinj t h2 h3 (sub_eq_zero.1 h)]
  have hpos : 0 < D t := by
    have hpre := isPreconnected_range hDc
    have hmem : D t₀ = π := by
      simp only [hD, hA, h0 (hS _), id_eq, arg_neg_antipodalExp (Ioo_subset_Ioc_self h2),
        arg_neg_antipodalExp (Ioo_subset_Ioc_self h3)]
      ring
    by_contra! hle
    obtain ⟨s, hs⟩ := hpre.Icc_subset (mem_range_self t) (mem_range_self t₀)
      (show (0 : ℝ) ∈ Icc (D t) (D t₀) from ⟨hle, hmem ▸ hπ.le⟩)
    exact hD0 s hs
  rcases (hcA t).strictMonoOn_of_injOn_Ioo (by linarith) (hinj t) with h | h
  · exact h
  · exact absurd (h h3 h2 (by linarith)) (not_lt.2 (sub_pos.1 hpos).le)

variable (hc : ContinuousOn (fun p : T × ℂ ↦ g p.1 p.2) (univ ×ˢ sphere 0 1))
  (hm : ∀ t, MapsTo (g t) (sphere 0 1) (sphere 0 1)) (hi : ∀ t, InjOn (g t) (sphere 0 1))
  (h1 : ∀ t, g t 1 = 1) {t₀ : T} (h0 : EqOn (g t₀) id (sphere 0 1))

include hc hm hi h1 h0 in
/-- The change of angle is continuous on the circle, jointly in the family. -/
lemma continuousOn_angleShift :
    ContinuousOn (fun p : T × ℂ ↦ angleShift (g p.1) p.2) (univ ×ˢ sphere 0 1) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have hg : ContinuousWithinAt (fun p : T × ℂ ↦ g p.1 p.2) (univ ×ˢ sphere 0 1) (t, z) :=
    hc (t, z) ⟨mem_univ _, hz⟩
  have hzn := mem_sphere_zero_iff_norm.1 hz
  rcases ne_or_eq z 1 with hne | rfl
  · have hgne : g t z ≠ 1 := fun h ↦ hne (hi t hz (by simp) (h.trans (h1 t).symm))
    exact ((continuousAt_arg (neg_mem_slitPlane (mem_sphere_zero_iff_norm.1 (hm t hz))
      hgne)).comp_continuousWithinAt_of_eq hg.neg rfl).sub
      ((continuousAt_arg (neg_mem_slitPlane hzn hne)).comp_continuousWithinAt_of_eq
        continuousWithinAt_snd.neg rfl)
  -- near the fixed point the two angles lie at the same end of the interval
  have hπ := Real.pi_pos
  have hval : angleShift (g t) 1 = 0 := by simp [angleShift, h1]
  rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
  intro ε hε
  set A : T → ℝ → ℝ := fun t θ ↦ arg (-g t (antipodalExp θ)) with hA
  have hS : ∀ θ, antipodalExp θ ∈ sphere (0 : ℂ) 1 := fun θ ↦
    mem_sphere_zero_iff_norm.2 (norm_antipodalExp θ)
  have hmono := strictMonoOn_angle hc hm hi h1 h0
  have hlim : ∀ θe : ℝ, antipodalExp θe = 1 → ∀ η > 0, ∀ᶠ θ in 𝓝 θe,
      θ ∈ Ioo (-π) π → π - η < |A t θ| := by
    intro θe he η hη
    have hgc : Tendsto (fun θ ↦ g t (antipodalExp θ)) (𝓝 θe) (𝓝 1) := by
      have hcc : Continuous fun θ ↦ g t (antipodalExp θ) :=
        hc.comp_continuous (f := fun θ : ℝ ↦ (t, antipodalExp θ))
          (by unfold antipodalExp; fun_prop) fun p ↦ ⟨mem_univ _, hS p⟩
      exact hcc.tendsto' _ _ (by rw [he, h1])
    have hA2 : Tendsto (fun θ ↦ ((A t θ : ℝ) : Real.Angle)) (𝓝 θe) (𝓝 (π : Real.Angle)) := by
      refine ((continuousAt_arg_coe_angle (neg_ne_zero.2 one_ne_zero)).tendsto.comp
        hgc.neg).congr' (Eventually.of_forall fun θ ↦ rfl) |>.trans ?_
      simp
    have hcos := (Real.Angle.continuous_cos.tendsto _).comp hA2
    rw [Real.Angle.cos_coe, Real.cos_pi] at hcos
    filter_upwards [hcos.eventually_lt_const
      (show -1 < Real.cos (max 0 (π - η)) from by
        rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_max_left _ _) le_rfl
          (max_lt hπ (by linarith)))] with θ hθ _
    simp only [Function.comp_apply, Real.Angle.cos_coe] at hθ
    by_contra! hle
    rw [← Real.cos_abs] at hθ
    exact not_le.2 hθ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (max_le hπ.le (by linarith)) (hle.trans (le_max_right _ _)))
  have hbd : ∀ θ ∈ Ioo (-π) π, A t θ ∈ Ioo (-π) π := fun θ hθ ↦
    arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 (hm t (hS θ))) fun h ↦ by
      have he : antipodalExp θ = 1 := hi t (hS θ) (by simp) (h.trans (h1 t).symm)
      have := arg_neg_antipodalExp (Ioo_subset_Ioc_self hθ)
      rw [he, ← antipodalExp_pi, arg_neg_antipodalExp ⟨by linarith, le_rfl⟩] at this
      linarith [hθ.2]
  have h00 : (0 : ℝ) ∈ Ioo (-π) π := ⟨by linarith, hπ⟩
  set η := min (ε / 2) (min (π - A t 0) (π + A t 0)) with hηdef
  have hη : 0 < η := lt_min (half_pos hε)
    (lt_min (by linarith [(hbd 0 h00).2]) (by linarith [(hbd 0 h00).1]))
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ π - A t 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ π + A t 0 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, ha, haA⟩ : ∃ a ∈ Ioo (π - η) π, π - η < A t a := by
    obtain ⟨a, ha, hal⟩ := (Eventually.and (Ioo_mem_nhdsLT (a := max 0 (π - η))
      (max_lt hπ (by linarith))) (nhdsWithin_le_nhds (hlim π antipodalExp_pi η hη))).exists
    have haI : a ∈ Ioo (-π) π := ⟨by linarith [(le_max_left 0 (π - η)).trans_lt ha.1], ha.2⟩
    refine ⟨a, ⟨(le_max_right _ _).trans_lt ha.1, ha.2⟩, ?_⟩
    have hmn := hmono t h00 haI ((le_max_left 0 (π - η)).trans_lt ha.1)
    rcases lt_abs.1 (hal haI) with h | h
    · exact h
    · linarith
  obtain ⟨b, hb, hbA⟩ : ∃ b ∈ Ioo (-π) (-π + η), A t b < -π + η := by
    have hem : antipodalExp (-π) = 1 := by
      rw [antipodalExp, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]
      norm_num
    have hlt : -π < min 0 (-π + η) := lt_min (by linarith) (by linarith)
    obtain ⟨b, hb, hbl⟩ :=
      (Eventually.and (Ioo_mem_nhdsGT hlt) (nhdsWithin_le_nhds (hlim (-π) hem η hη))).exists
    have hbI : b ∈ Ioo (-π) π := ⟨hb.1, by linarith [hb.2.trans_le (min_le_left 0 (-π + η))]⟩
    refine ⟨b, ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩, ?_⟩
    have hmn := hmono t hbI h00 (hb.2.trans_le (min_le_left _ _))
    rcases lt_abs.1 (hbl hbI) with h | h
    · linarith
    · linarith
  have haI : a ∈ Ioo (-π) π := ⟨by linarith [ha.1, hη2, (hbd 0 h00).1], ha.2⟩
  have hbI : b ∈ Ioo (-π) π := ⟨hb.1, by linarith [hb.2, hη3, (hbd 0 h00).2]⟩
  have hcA : ∀ θ ∈ Ioo (-π) π, ContinuousAt (fun s ↦ A s θ) t := fun θ hθ ↦ by
    have hne' : g t (antipodalExp θ) ≠ 1 := fun h ↦ by
      have he : antipodalExp θ = 1 := hi t (hS θ) (by simp) (h.trans (h1 t).symm)
      have := arg_neg_antipodalExp (Ioo_subset_Ioc_self hθ)
      rw [he, ← antipodalExp_pi, arg_neg_antipodalExp ⟨by linarith, le_rfl⟩] at this
      linarith [hθ.2]
    have hcc : Continuous fun s ↦ g s (antipodalExp θ) :=
      hc.comp_continuous (f := fun s : T ↦ (s, antipodalExp θ)) (by fun_prop)
        fun s ↦ ⟨mem_univ _, hS θ⟩
    exact (continuousAt_arg (neg_mem_slitPlane (mem_sphere_zero_iff_norm.1 (hm t (hS θ)))
      hne')).comp_of_eq hcc.neg.continuousAt rfl
  have hev1 : ∀ᶠ s in 𝓝 t, π - η < A s a ∧ A s b < -π + η :=
    ((hcA a haI).eventually (eventually_gt_nhds haA)).and
      ((hcA b hbI).eventually (eventually_lt_nhds hbA))
  have hev2 : ∀ᶠ z in 𝓝[sphere 0 1] (1 : ℂ), z ≠ 1 → arg (-z) < b ∨ a < arg (-z) := by
    have hcos : ∀ x ∈ Ioo (-π) π, -1 < Real.cos x := fun x hx ↦ by
      rw [← Real.cos_pi, ← Real.cos_abs x]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl (abs_lt.2 hx)
    have hlt : -1 < Real.cos a ∧ -1 < Real.cos b := ⟨hcos a haI, hcos b hbI⟩
    have hre : Tendsto (fun z : ℂ ↦ (-z).re) (𝓝 (1 : ℂ)) (𝓝 (-1)) :=
      (continuous_re.comp continuous_neg).tendsto' _ _ (by simp)
    filter_upwards [nhdsWithin_le_nhds (hre.eventually_lt_const
      (lt_min hlt.1 hlt.2)), self_mem_nhdsWithin] with z hz hzS hz1
    have hz0 : -z ≠ 0 := neg_ne_zero.2 (ne_of_mem_sphere hzS one_ne_zero)
    have hcosarg : Real.cos (arg (-z)) = (-z).re := by
      rw [cos_arg hz0, norm_neg, mem_sphere_zero_iff_norm.1 hzS, div_one]
    rw [← hcosarg] at hz
    by_contra! hmid
    rcases le_total 0 (arg (-z)) with h | h
    · exact (hz.trans_le (min_le_left _ _)).not_ge
        (Real.cos_le_cos_of_nonneg_of_le_pi h ha.2.le hmid.2)
    · refine (hz.trans_le (min_le_right _ _)).not_ge ?_
      rw [← Real.cos_neg b, ← Real.cos_neg (arg (-z))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith [hb.1])
        (neg_le_neg hmid.1)
  have hfst : Tendsto Prod.fst (𝓝[univ ×ˢ sphere (0 : ℂ) 1] (t, (1 : ℂ))) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto _)
  have hsnd : Tendsto Prod.snd (𝓝[univ ×ˢ sphere (0 : ℂ) 1] (t, (1 : ℂ)))
      (𝓝[sphere 0 1] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto _),
      eventually_nhdsWithin_of_forall fun p hp ↦ hp.2⟩
  filter_upwards [hfst.eventually hev1, hsnd.eventually hev2, self_mem_nhdsWithin]
    with p hp hp2 hpS
  rcases eq_or_ne p.2 1 with hp1 | hp1
  · rw [hp1]
    simp [angleShift, h1, hε]
  have hθ := arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 hpS.2) hp1
  have hgθ : arg (-g p.1 p.2) = A p.1 (arg (-p.2)) := by
    simp only [hA, antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hpS.2)]
  have hb' : A p.1 (arg (-p.2)) ∈ Ioo (-π) π := by
    rw [← hgθ]
    exact arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 (hm _ hpS.2))
      fun h ↦ hp1 (hi _ hpS.2 (by simp) (h.trans (h1 _).symm))
  rw [Real.dist_eq, sub_zero, angleShift, hgθ, abs_lt]
  rcases hp2 hp1 with h | h
  · have := hmono p.1 hθ hbI h
    constructor <;> linarith [hb.2, hp.2, hθ.1, hb'.1]
  · have := hmono p.1 haI hθ h
    constructor <;> linarith [ha.1, hp.1, hθ.2, hb'.2]

omit hc hm hi h1 h0 in
/-- A map of the circle turned by a multiple of its change of angle. -/
def interpolatedRotation (g : ℂ → ℂ) (v : ℝ) (z : ℂ) : ℂ :=
  z * exp (((1 - v) * angleShift g z : ℝ) * I)

omit hc hm hi h1 h0 in
lemma norm_interpolatedRotation (g : ℂ → ℂ) (v : ℝ) (z : ℂ) :
    ‖interpolatedRotation g v z‖ = ‖z‖ := by
  rw [interpolatedRotation, norm_mul, norm_exp_ofReal_mul_I, mul_one]

omit hc hm hi h1 h0 in
lemma interpolatedRotation_one (g : ℂ → ℂ) (z : ℂ) : interpolatedRotation g 1 z = z := by
  simp [interpolatedRotation]

include hm in
omit [TopologicalSpace T] [PreconnectedSpace T] hc hi h1 h0 in
lemma interpolatedRotation_zero (t : T) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    interpolatedRotation (g t) 0 z = g t z := by
  have hzn := mem_sphere_zero_iff_norm.1 hz
  have e1 := antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 (hm t hz))
  have e2 := antipodalExp_arg_neg hzn
  simp only [antipodalExp] at e1 e2
  simp only [interpolatedRotation, angleShift, sub_zero, one_mul]
  conv_lhs => enter [1]; rw [← e2]
  rw [neg_mul, ← exp_add]
  conv_rhs => rw [← e1]
  push_cast
  ring_nf

include hc hm hi h1 h0 in
lemma injOn_interpolatedRotation (t : T) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    InjOn (interpolatedRotation (g t) v) (sphere 0 1) := by
  have hπ := Real.pi_pos
  have hmono := strictMonoOn_angle hc hm hi h1 h0 t
  set B : ℂ → ℝ := fun z ↦ (1 - v) * arg (-g t z) + v * arg (-z) with hB
  have hkey : ∀ z ∈ sphere (0 : ℂ) 1, interpolatedRotation (g t) v z = antipodalExp (B z) ∧
      B z ∈ Ioc (-π) π := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have e2 := antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hz)
      simp only [antipodalExp] at e2 ⊢
      simp only [interpolatedRotation, angleShift]
      conv_lhs => enter [1]; rw [← e2]
      rw [neg_mul, ← exp_add]
      congr 2
      simp only [hB]
      push_cast
      ring
    · have h1' := arg_mem_Ioc (-g t z)
      have h2' := arg_mem_Ioc (-z)
      exact convex_Ioc _ _ h1' h2' (by linarith [hv.2]) hv.1 (by ring)
  intro x hx y hy hxy
  rw [(hkey x hx).1, (hkey y hy).1] at hxy
  have hBxy : B x = B y := by
    rw [← arg_neg_antipodalExp (hkey x hx).2, hxy, arg_neg_antipodalExp (hkey y hy).2]
  have hlt : ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, arg (-x) < arg (-y) → B x < B y := by
    intro x hx y hy h
    have hx1 : x ≠ 1 := fun e ↦ by
      rw [e, show arg (-(1 : ℂ)) = π from arg_neg_one] at h
      linarith [arg_le_pi (-y)]
    have hax := arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 hx) hx1
    have hgx := arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 (hm t hx))
      fun e ↦ hx1 (hi t hx (by simp) (e.trans (h1 t).symm))
    have hg : arg (-g t x) < arg (-g t y) := by
      rcases eq_or_ne y 1 with rfl | hy1
      · rw [h1, show arg (-(1 : ℂ)) = π from arg_neg_one]
        exact hgx.2
      · have hay := arg_neg_mem_Ioo (mem_sphere_zero_iff_norm.1 hy) hy1
        simpa [antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hx),
          antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hy)] using hmono hax hay h
    simp only [hB]
    rcases hv.1.eq_or_lt with rfl | hv0
    · simpa using hg
    · nlinarith [mul_lt_mul_of_pos_left h hv0, mul_le_mul_of_nonneg_left hg.le
        (sub_nonneg.2 hv.2)]
  rcases lt_trichotomy (arg (-x)) (arg (-y)) with h | h | h
  · exact absurd hBxy (hlt x hx y hy h).ne
  · rw [← antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hx), h,
      antipodalExp_arg_neg (mem_sphere_zero_iff_norm.1 hy)]
  · exact absurd hBxy (hlt y hy x hx h).ne'

end Circle

/-- A continuous family of injective maps of the open disc into the plane fixing the origin. -/
structure IsDiscFamily {X : Type*} [TopologicalSpace X] (f : X → ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : X × ℂ ↦ f p.1 p.2) (univ ×ˢ ball 0 1)
  injOn : ∀ x, InjOn (f x) (ball 0 1)
  apply_zero : ∀ x, f x 0 = 0

/-- The member of a family is complex linear on the disc, of slope `c`. -/
def IsLinearOnDisc (f : ℂ → ℂ) (c : ℂ) : Prop :=
  EqOn f (fun z ↦ c * z) (ball 0 1)

/-- A homotopy from the family `f` of discs to `g`, constant where the reference family `e` is
linear and inside every disc about the origin that contains the closed discs of `e`. -/
def DiscFamiliesHomotopic (e f g : T → ℂ → ℂ) : Prop :=
  ∃ H : ℝ → T → ℂ → ℂ, IsDiscFamily (fun p : Icc (0 : ℝ) 1 × T ↦ H p.1 p.2) ∧
    (∀ t, EqOn (H 0 t) (f t) (ball 0 1)) ∧ (∀ t, EqOn (H 1 t) (g t) (ball 0 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t c, IsLinearOnDisc (e t) c → IsLinearOnDisc (H u t) c) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t R, MapsTo (e t) (closedBall 0 1) (closedBall 0 R) →
      MapsTo (H u t) (ball 0 1) (closedBall 0 R)

/-- Homotopies of families compose. -/
theorem DiscFamiliesHomotopic.trans {e f g k : T → ℂ → ℂ} (h₁ : DiscFamiliesHomotopic e f g)
    (h₂ : DiscFamiliesHomotopic e g k) : DiscFamiliesHomotopic e f k := by
  obtain ⟨H, hH, hH0, hH1, hHl, hHb⟩ := h₁
  obtain ⟨K, hK, hK0, hK1, hKl, hKb⟩ := h₂
  refine ⟨fun u t z ↦ if u ≤ 1 / 2 then H (2 * u) t z else K (2 * u - 1) t z,
    ⟨?_, fun p ↦ ?_, fun p ↦ ?_⟩, fun t z hz ↦ ?_, fun t z hz ↦ ?_, fun u hu t c hl z hz ↦ ?_,
    fun u hu t R hR z hz ↦ ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨⟨u, t⟩, z⟩ ⟨⟨-, hz⟩, hfr⟩
      have hu : (u : ℝ) = 1 / 2 :=
        frontier_le_subset_eq (f := fun p : (Icc (0 : ℝ) 1 × T) × ℂ ↦ (p.1.1 : ℝ))
          (by fun_prop) continuous_const hfr
      norm_num [hu, hH1 t hz, hK0 t hz]
    · refine hH.continuousOn.comp
        (f := fun p : (Icc (0 : ℝ) 1 × T) × ℂ ↦ ((projIcc 0 1 zero_le_one (2 * (p.1.1 : ℝ)),
          p.1.2), p.2)) (by fun_prop) (fun p hp ↦ ⟨mem_univ _, hp.1.2⟩) |>.congr fun p hp ↦ ?_
      have hle : (p.1.1 : ℝ) ≤ 1 / 2 :=
        closure_minimal (fun q hq ↦ hq) (isClosed_le (by fun_prop) continuous_const) hp.2
      simp [projIcc_of_mem, show 2 * (p.1.1 : ℝ) ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [p.1.1.2.1], by linarith⟩]
    · refine hK.continuousOn.comp
        (f := fun p : (Icc (0 : ℝ) 1 × T) × ℂ ↦ ((projIcc 0 1 zero_le_one (2 * (p.1.1 : ℝ) - 1),
          p.1.2), p.2)) (by fun_prop) (fun p hp ↦ ⟨mem_univ _, hp.1.2⟩) |>.congr fun p hp ↦ ?_
      have hle : 1 / 2 ≤ (p.1.1 : ℝ) :=
        closure_minimal (fun q hq ↦ (not_le.1 hq).le)
          (isClosed_le continuous_const (by fun_prop)) hp.2
      simp [projIcc_of_mem, show 2 * (p.1.1 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith, by linarith [p.1.1.2.2]⟩]
  · dsimp only
    by_cases h : (p.1 : ℝ) ≤ 1 / 2
    · simp only [h, if_true]
      exact hH.injOn (⟨2 * p.1, by linarith [p.1.2.1], by linarith⟩, p.2)
    · simp only [h, if_false]
      exact hK.injOn (⟨2 * p.1 - 1, by linarith, by linarith [p.1.2.2]⟩, p.2)
  · dsimp only
    split_ifs with h
    · exact hH.apply_zero (⟨2 * p.1, by linarith [p.1.2.1], by linarith⟩, p.2)
    · exact hK.apply_zero (⟨2 * p.1 - 1, by linarith, by linarith [p.1.2.2]⟩, p.2)
  · simp [hH0 t hz]
  · norm_num [hK1 t hz]
  · dsimp only
    split_ifs with h
    · exact hHl _ ⟨by linarith [hu.1], by linarith⟩ t c hl hz
    · exact hKl _ ⟨by linarith, by linarith [hu.2]⟩ t c hl hz
  · dsimp only
    split_ifs with h
    · exact hHb _ ⟨by linarith [hu.1], by linarith⟩ t R hR hz
    · exact hKb _ ⟨by linarith, by linarith [hu.2]⟩ t R hR hz

/-- Linear maps are their own normalised Riemann maps, and the only ones. -/
lemma eqOn_normalised_of_linear {e F : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hlin : EqOn e (fun z ↦ c * z) (closedBall 0 1)) (hF : IsNormalisedDiscMap e F) :
    EqOn F (fun z ↦ c * z) (closedBall 0 1) := by
  have hec : ContinuousOn e (closedBall 0 1) :=
    (continuousOn_const.mul continuousOn_id).congr hlin
  have hei : InjOn e (closedBall 0 1) := fun x hx y hy h ↦
    mul_left_cancel₀ hc (by rwa [hlin hx, hlin hy] at h)
  have he0 : e 0 = 0 := by simpa using hlin (mem_closedBall_self zero_le_one)
  have hL : IsNormalisedDiscMap e fun z ↦ c * z := by
    refine ⟨by fun_prop, by fun_prop, fun x _ y _ h ↦ mul_left_cancel₀ hc h, mul_zero c,
      (hlin (by simp)).symm, (hlin.mono ball_subset_closedBall).image_eq.symm,
      (hlin.mono sphere_subset_closedBall).image_eq.symm, fun w ↦ c⁻¹ * w, by fun_prop,
      fun z _ ↦ by simp [hc], fun w _ ↦ by simp [hc]⟩
  have h := IsNormalisedDiscMap.tendstoUniformlyOn (e := fun _ : Unit ↦ e)
    (F := fun _ ↦ F) (l := ⊤) (fun _ ↦ hec) (fun _ ↦ hei) (fun _ ↦ he0) hec hei he0
    (fun u hu ↦ Eventually.of_forall fun _ x _ ↦ refl_mem_uniformity hu) (fun _ ↦ hF) hL
  exact fun z hz ↦ tendsto_nhds_unique tendsto_const_nhds (h.tendsto_at hz)

variable [PreconnectedSpace T]

/-- Families on the closed disc with a linear member are homotopic to their normalised Riemann
maps, through the Alexander trick and interpolation of angles on the circle. -/
theorem homotopic_normalised {e F : T → ℂ → ℂ}
    (hc : ContinuousOn (fun p : T × ℂ ↦ e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hi : ∀ t, InjOn (e t) (closedBall 0 1)) (h0 : ∀ t, e t 0 = 0)
    (hF : ∀ t, IsNormalisedDiscMap (e t) (F t)) {t₀ : T} {c₀ : ℂ}
    (hl₀ : IsLinearOnDisc (e t₀) c₀) : DiscFamiliesHomotopic e e F := by
  have hec : ∀ t, ContinuousOn (e t) (closedBall 0 1) := fun t ↦
    hc.comp (f := fun x ↦ (t, x)) (by fun_prop) fun x hx ↦ ⟨mem_univ t, hx⟩
  have hFc := IsNormalisedDiscMap.continuousOn_uncurry hc hi h0 hF
  have hlin : ∀ t c, IsLinearOnDisc (e t) c → c ≠ 0 ∧
      EqOn (e t) (fun z ↦ c * z) (closedBall 0 1) ∧
        EqOn (F t) (fun z ↦ c * z) (closedBall 0 1) := by
    intro t c hl
    have hcl : EqOn (e t) (fun z ↦ c * z) (closedBall 0 1) :=
      EqOn.of_subset_closure hl (hec t) (by fun_prop) ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
    have hne : c ≠ 0 := fun h ↦ by
      have := hi t (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1) (mem_closedBall_self zero_le_one)
        (by rw [hcl (by simp), h0, h]; simp)
      simp at this
    exact ⟨hne, hcl, eqOn_normalised_of_linear hne hcl (hF t)⟩
  set h : T → ℂ → ℂ := fun t z ↦ invFunOn (F t) (closedBall 0 1) (e t z) with hh
  have himg : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, e t z ∈ F t '' closedBall 0 1 := fun t z hz ↦ by
    rw [← ball_union_sphere, image_union, (hF t).image_ball, (hF t).image_sphere, ← image_union,
      ball_union_sphere]
    exact mem_image_of_mem _ hz
  have hFh : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, F t (h t z) = e t z := fun t z hz ↦
    invFunOn_eq (himg t z hz)
  have hhK : ∀ t, MapsTo (h t) (closedBall 0 1) (closedBall 0 1) := fun t z hz ↦
    invFunOn_mem (himg t z hz)
  have hhc : ContinuousOn (fun p : T × ℂ ↦ h p.1 p.2) (univ ×ˢ closedBall 0 1) :=
    continuousOn_of_injOn_family (isCompact_closedBall _ _) hFc (fun t ↦ (hF t).injOn)
      continuousOn_fst (fun p hp ↦ hhK _ hp.2) (hc.congr fun p hp ↦ hFh _ _ hp.2)
  have hhi : ∀ t, InjOn (h t) (closedBall 0 1) := fun t x hx y hy hxy ↦
    hi t hx hy (by rw [← hFh t x hx, hxy, hFh t y hy])
  have hhS : ∀ t, MapsTo (h t) (sphere 0 1) (sphere 0 1) := fun t z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := (hF t).image_sphere.symm.subset (mem_image_of_mem (e t) hz)
    rwa [show h t z = w from (hF t).injOn (hhK t (sphere_subset_closedBall hz))
      (sphere_subset_closedBall hw) ((hFh t z (sphere_subset_closedBall hz)).trans hwz.symm)]
  have hhB : ∀ t, MapsTo (h t) (ball 0 1) (ball 0 1) := fun t z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := (hF t).image_ball.symm.subset (mem_image_of_mem (e t) hz)
    rwa [show h t z = w from (hF t).injOn (hhK t (ball_subset_closedBall hz))
      (ball_subset_closedBall hw) ((hFh t z (ball_subset_closedBall hz)).trans hwz.symm)]
  have h00 : ∀ t, h t 0 = 0 := fun t ↦ (hF t).injOn (hhK t (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one)
    ((hFh t 0 (mem_closedBall_self zero_le_one)).trans ((h0 t).trans (hF t).apply_zero.symm))
  have h1 : ∀ t, h t 1 = 1 := fun t ↦ (hF t).injOn (hhK t (by simp)) (by simp)
    ((hFh t 1 (by simp)).trans (hF t).apply_one.symm)
  have hlinh : ∀ t c, IsLinearOnDisc (e t) c → EqOn (h t) id (closedBall 0 1) := by
    intro t c hl z hz
    obtain ⟨hne, hcl, hFl⟩ := hlin t c hl
    have := hFh t z hz
    rw [hFl (hhK t hz), hcl hz] at this
    exact mul_left_cancel₀ hne this
  have hSc := hhc.mono (prod_mono Subset.rfl (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1)))
  have hSi : ∀ t, InjOn (h t) (sphere 0 1) := fun t ↦ (hhi t).mono sphere_subset_closedBall
  have hS0 := (hlinh t₀ c₀ hl₀).mono sphere_subset_closedBall
  have hshift := continuousOn_angleShift hSc hhS hSi h1 hS0
  -- the angle of `z` is defined away from the origin
  have hdir : ∀ z : ℂ, z ≠ 0 → z / ‖z‖ ∈ sphere (0 : ℂ) 1 := fun z hz ↦ by
    simp [norm_ne_zero_iff.2 hz]
  set rot : T → ℝ → ℂ → ℂ := fun t v z ↦
    (‖z‖ : ℂ) * interpolatedRotation (h t) v (z / ‖z‖) with hrot
  have hnrot : ∀ t v z, ‖rot t v z‖ = ‖z‖ := fun t v z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hrot]
    · rw [hrot, norm_mul, norm_interpolatedRotation, mem_sphere_zero_iff_norm.1 (hdir z hz),
        mul_one, norm_real, norm_norm]
  have hrotc : ContinuousOn (fun q : (ℝ × T) × ℂ ↦ rot q.1.2 q.1.1 q.2)
      (univ : Set ((ℝ × T) × ℂ)) := by
    rintro ⟨⟨v, t⟩, z⟩ -
    rw [continuousWithinAt_univ]
    rcases eq_or_ne z 0 with rfl | hz
    · have hr0 : rot t v 0 = 0 := by simp [hrot]
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      simp only [hr0, sub_zero, hnrot]
      exact (continuous_norm.comp continuous_snd).tendsto' _ _ norm_zero
    · have hopen : IsOpen {q : (ℝ × T) × ℂ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      have hd : ContinuousOn (fun q : (ℝ × T) × ℂ ↦ q.2 / ‖q.2‖) {q | q.2 ≠ 0} :=
        continuousOn_snd.div (continuous_ofReal.comp_continuousOn continuousOn_snd.norm)
          fun q hq ↦ ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)
      have hs : ContinuousOn (fun q : (ℝ × T) × ℂ ↦ angleShift (h q.1.2) (q.2 / ‖q.2‖))
          {q | q.2 ≠ 0} :=
        hshift.comp (f := fun q : (ℝ × T) × ℂ ↦ (q.1.2, q.2 / ‖q.2‖))
          ((continuousOn_fst.snd).prodMk hd) fun q hq ↦ ⟨mem_univ _, hdir _ hq⟩
      have hall : ContinuousOn (fun q : (ℝ × T) × ℂ ↦ rot q.1.2 q.1.1 q.2) {q | q.2 ≠ 0} := by
        simp only [hrot, interpolatedRotation]
        exact (continuous_ofReal.comp_continuousOn continuousOn_snd.norm).mul (hd.mul
          (continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn
            ((continuousOn_const.sub continuousOn_fst.fst).mul hs)).mul continuousOn_const)))
      exact hall.continuousAt (hopen.mem_nhds hz)
  have hrotin : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, InjOn (rot t v) univ := by
    intro t v hv x _ y _ hxy
    have hn : ‖x‖ = ‖y‖ := by rw [← hnrot t v x, hxy, hnrot t v y]
    rcases eq_or_ne x 0 with rfl | hx
    · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    have hy : y ≠ 0 := fun e ↦ hx (norm_eq_zero.1 (by rw [hn, e, norm_zero]))
    simp only [hrot, ← hn] at hxy
    have hxne : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    have := injOn_interpolatedRotation hSc hhS hSi h1 hS0 t hv (hdir x hx)
      (by simpa [← hn] using hdir y hy) (mul_left_cancel₀ hxne hxy)
    exact (div_left_inj' hxne).1 this
  have hrot0 : ∀ t v, rot t v 0 = 0 := fun t v ↦ by simp [hrot]
  have hrot1 : ∀ t z, rot t 1 z = z := fun t z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hrot0 t 1
    · simp only [hrot, interpolatedRotation_one]
      field_simp [norm_ne_zero_iff.2 hz]
  have hrotl : ∀ t c v z, IsLinearOnDisc (e t) c → rot t v z = z := fun t c v z hl ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hrot0 t v
    · have hfix := hlinh t c hl (sphere_subset_closedBall (hdir z hz))
      simp only [hrot, interpolatedRotation, angleShift, hfix, id_eq, sub_self, mul_zero,
        ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      field_simp [norm_ne_zero_iff.2 hz]
  -- the Alexander trick with radius `u`, then the rotation is interpolated
  set A : T → ℝ → ℂ → ℂ := fun t u z ↦
    if ‖z‖ < u then (u : ℂ) * h t (z / u) else rot t 0 z with hA
  have hnA : ∀ t u z, u ≤ 1 → (‖A t u z‖ < 1 ↔ ‖z‖ < 1) := by
    intro t u z hu
    simp only [hA]
    split_ifs with hlt
    · have hu0 : 0 < u := (norm_nonneg z).trans_lt hlt
      have hzb : z / u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hu0.le, div_lt_one hu0]
        exact hlt
      rw [norm_mul, norm_real, Real.norm_of_nonneg hu0.le]
      exact iff_of_true ((mul_lt_of_lt_one_right hu0
        (mem_ball_zero_iff.1 (hhB t hzb))).trans_le hu) (hlt.trans_le hu)
    · rw [hnrot]
  set P : Set ((Icc (0 : ℝ) 1 × T) × ℂ) := univ ×ˢ closedBall 0 1 with hP
  have hAc : ContinuousOn (fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ A q.1.2 q.1.1 q.2) P := by
    rintro ⟨⟨u, t⟩, z⟩ hq
    have hrotq : ContinuousOn (fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ rot q.1.2 0 q.2) univ :=
      hrotc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ (((0 : ℝ), q.1.2), q.2)) (by fun_prop)
        (mapsTo_univ _ _)
    rcases u.2.1.eq_or_lt with hu | hu
    · -- at radius zero both pieces have norm at most `‖z‖`
      rcases eq_or_ne z 0 with rfl | hz
      · have hA0 : A t u 0 = 0 := by simp [hA, ← hu, hrot0]
        rw [ContinuousWithinAt, hA0]
        refine squeeze_zero_norm (a := fun q ↦ ‖q.2‖ + (q.1.1 : ℝ)) (fun q ↦ ?_) ?_
        · simp only [hA]
          split_ifs with hlt
          · have hu0 : 0 < (q.1.1 : ℝ) := (norm_nonneg _).trans_lt hlt
            have hb : q.2 / ((q.1.1 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hu0.le,
                div_lt_one hu0]
              exact hlt
            rw [norm_mul, norm_real, Real.norm_of_nonneg hu0.le]
            exact (mul_le_of_le_one_right hu0.le (mem_ball_zero_iff.1 (hhB _ hb)).le).trans
              (le_add_of_nonneg_left (norm_nonneg _))
          · rw [hnrot]
            exact le_add_of_nonneg_right q.1.1.2.1
        · exact tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop :
            Continuous fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ ‖q.2‖ + (q.1.1 : ℝ)).tendsto' _ _
              (by simp [← hu]))
      · refine ((hrotq.continuousAt univ_mem).continuousWithinAt).congr_of_eventuallyEq ?_
          (if_neg (by linarith [norm_nonneg z]))
        have hopen : IsOpen {q : (Icc (0 : ℝ) 1 × T) × ℂ | (q.1.1 : ℝ) < ‖q.2‖} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds
          (by simpa [← hu] using norm_pos_iff.2 hz))] with q hq'
        exact if_neg hq'.le.not_gt
    · set W : Set ((Icc (0 : ℝ) 1 × T) × ℂ) := {q | 0 < (q.1.1 : ℝ)} with hW
      have hWo : IsOpen W := isOpen_lt continuous_const (by fun_prop)
      have hAW : ContinuousOn (fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ A q.1.2 q.1.1 q.2) (P ∩ W) := by
        refine ContinuousOn.if ?_ ?_ (hrotq.mono (subset_univ _))
        · rintro q ⟨⟨-, hqW⟩, hfr⟩
          have heq : ‖q.2‖ = q.1.1 := frontier_lt_subset_eq
            (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ ‖q.2‖) (by fun_prop) (by fun_prop) hfr
          have hq0 : q.2 ≠ 0 := fun e ↦ by
            rw [e, norm_zero] at heq
            exact hqW.ne' heq.symm
          simp only [hrot]
          rw [interpolatedRotation_zero hhS _ (hdir _ hq0), heq]
        · have hsub : ∀ q ∈ P ∩ W ∩ closure {q | ‖q.2‖ < (q.1.1 : ℝ)},
              q.2 / ((q.1.1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q hq ↦ by
            have hle : ‖q.2‖ ≤ q.1.1 := closure_minimal
              (t := {q : (Icc (0 : ℝ) 1 × T) × ℂ | ‖q.2‖ ≤ (q.1.1 : ℝ)})
              (fun q hq ↦ show ‖q.2‖ ≤ (q.1.1 : ℝ) from le_of_lt hq)
              (isClosed_le (by fun_prop) (by fun_prop)) hq.2
            rw [mem_closedBall_zero_iff, norm_div, norm_real, Real.norm_of_nonneg q.1.1.2.1,
              div_le_one hq.1.2]
            exact hle
          refine ((by fun_prop : Continuous fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦
            ((q.1.1 : ℝ) : ℂ)).continuousOn).mul
            (hhc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ (q.1.2, q.2 / ((q.1.1 : ℝ) : ℂ)))
              ((continuousOn_fst.snd).prodMk (continuousOn_snd.div
                (by fun_prop : Continuous fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦
                  ((q.1.1 : ℝ) : ℂ)).continuousOn fun q hq ↦ ofReal_ne_zero.2 hq.1.2.ne'))
              fun q hq ↦ ⟨mem_univ _, hsub q hq⟩)
      exact (hAW _ ⟨hq, hu⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hWo.mem_nhds hu)))
  have hAi : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, InjOn (A t u) (closedBall 0 1) := by
    intro t u hu x hx y hy hxy
    have hlt : ∀ z, ‖z‖ < u → ‖A t u z‖ < u ∧ z / u ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
      have hu0 : 0 < u := (norm_nonneg z).trans_lt hz
      have hb : z / u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hu0.le, div_lt_one hu0]
        exact hz
      refine ⟨?_, hb⟩
      simp only [hA, if_pos hz, norm_mul, norm_real, Real.norm_of_nonneg hu0.le]
      exact mul_lt_of_lt_one_right hu0 (mem_ball_zero_iff.1 (hhB t hb))
    have hge : ∀ z, ¬‖z‖ < u → ‖A t u z‖ = ‖z‖ := fun z hz ↦ by
      simp only [hA, if_neg hz, hnrot]
    by_cases h1 : ‖x‖ < u <;> by_cases h2 : ‖y‖ < u
    · have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 ((norm_nonneg x).trans_lt h1).ne'
      simp only [hA, if_pos h1, if_pos h2] at hxy
      exact (div_left_inj' hu0).1 (hhi t (ball_subset_closedBall (hlt x h1).2)
        (ball_subset_closedBall (hlt y h2).2) (mul_left_cancel₀ hu0 hxy))
    · exact absurd ((hlt x h1).1.trans_le (not_lt.1 h2)) (by rw [hxy, hge y h2]; exact lt_irrefl _)
    · exact absurd ((hlt y h2).1.trans_le (not_lt.1 h1))
        (by rw [← hxy, hge x h1]; exact lt_irrefl _)
    · simp only [hA, if_neg h1, if_neg h2] at hxy
      exact hrotin t 0 (by simp) (mem_univ x) (mem_univ y) hxy
  have hA0 : ∀ t u, A t u 0 = 0 := fun t u ↦ by
    simp only [hA]
    split_ifs with hlt
    · simp [h00]
    · exact hrot0 t 0
  have hA1 : ∀ t, EqOn (A t 1) (h t) (ball 0 1) := fun t z hz ↦ by
    simp [hA, mem_ball_zero_iff.1 hz]
  have hAl : ∀ t c u z, IsLinearOnDisc (e t) c → z ∈ ball (0 : ℂ) 1 → A t u z = z := by
    intro t c u z hl _
    simp only [hA]
    split_ifs with hlt
    · have hu0 : 0 < u := (norm_nonneg z).trans_lt hlt
      have hb : z / u ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hu0.le,
          div_le_one hu0]
        exact hlt.le
      rw [hlinh t c hl hb, id_eq, mul_div_cancel₀ _ (ofReal_ne_zero.2 hu0.ne')]
    · exact hrotl t c 0 z hl
  have hAball : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (A t u) (ball 0 1) (ball 0 1) := fun t u hu z hz ↦
    mem_ball_zero_iff.2 ((hnA t u z hu.2).2 (mem_ball_zero_iff.1 hz))
  have hbound : ∀ t R, MapsTo (e t) (closedBall 0 1) (closedBall 0 R) →
      MapsTo (F t) (closedBall 0 1) (closedBall 0 R) := fun t R hR ↦ by
    rw [mapsTo_iff_image_subset, ← ball_union_sphere, image_union, (hF t).image_ball,
      (hF t).image_sphere, ← image_union, ball_union_sphere]
    exact hR.image_subset
  -- the first homotopy shrinks the radius, the second interpolates the angle
  set mid : T → ℂ → ℂ := fun t z ↦ F t (rot t 0 z) with hmid
  have hfirst : DiscFamiliesHomotopic e e mid := by
    refine ⟨fun u t z ↦ F t (A t (1 - u) z), ⟨?_, fun p ↦ ?_, fun p ↦ ?_⟩, fun t z hz ↦ ?_,
      fun t z _ ↦ ?_, fun u hu t c hl z hz ↦ ?_, fun u hu t R hR z hz ↦ hbound t R hR
        (ball_subset_closedBall (hAball t _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ hz))⟩
    · refine hFc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ (q.1.2, A q.1.2 (1 - q.1.1) q.2))
        ((continuousOn_fst.snd).prodMk (hAc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦
          ((unitInterval.symm q.1.1, q.1.2), q.2)) (by fun_prop)
          fun q hq ↦ ⟨mem_univ _, ball_subset_closedBall hq.2⟩))
        fun q hq ↦ ⟨mem_univ _, ball_subset_closedBall
          (hAball _ _ (unitInterval.symm q.1.1).2 hq.2)⟩
    · intro x hx y hy hxy
      exact hAi p.2 _ (unitInterval.symm p.1).2 (ball_subset_closedBall hx)
        (ball_subset_closedBall hy) ((hF _).injOn
          (ball_subset_closedBall (hAball _ _ (unitInterval.symm p.1).2 hx))
          (ball_subset_closedBall (hAball _ _ (unitInterval.symm p.1).2 hy)) hxy)
    · simp [hA0, (hF _).apply_zero]
    · simp only [sub_zero, hA1 t hz]
      exact hFh t z (ball_subset_closedBall hz)
    · simp [hmid, hA, not_lt.2 (norm_nonneg z)]
    · simp only [hAl t c (1 - u) z hl hz]
      exact (hlin t c hl).2.2 (ball_subset_closedBall hz)
  refine hfirst.trans ⟨fun u t z ↦ F t (rot t u z), ⟨?_, fun p ↦ ?_, fun p ↦ ?_⟩,
    fun t z _ ↦ rfl, fun t z _ ↦ by simp [hrot1], fun u hu t c hl z hz ↦ ?_,
    fun u hu t R hR z hz ↦ hbound t R hR (by simpa [hnrot] using (mem_ball_zero_iff.1 hz).le)⟩
  · refine hFc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦ (q.1.2, rot q.1.2 q.1.1 q.2))
      ((continuousOn_fst.snd).prodMk (hrotc.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦
        (((q.1.1 : ℝ), q.1.2), q.2)) (by fun_prop) (mapsTo_univ _ _)))
      fun q hq ↦ ⟨mem_univ _, by simpa [hnrot] using (mem_ball_zero_iff.1 hq.2).le⟩
  · intro x hx y hy hxy
    exact hrotin p.2 _ p.1.2 (mem_univ x) (mem_univ y) ((hF _).injOn
      (by simpa [hnrot] using (mem_ball_zero_iff.1 hx).le)
      (by simpa [hnrot] using (mem_ball_zero_iff.1 hy).le) hxy)
  · simp [hrot0, (hF _).apply_zero]
  · simp only [hrotl t c u z hl]
    exact (hlin t c hl).2.2 (ball_subset_closedBall hz)

omit [PreconnectedSpace T] in
/-- The slopes at the origin of a continuous family of normalised Riemann maps are jointly
continuous. -/
lemma continuousOn_dslope_family {F : T → ℂ → ℂ}
    (hFd : ∀ t, DifferentiableOn ℂ (F t) (ball 0 1)) (hF0 : ∀ t, F t 0 = 0)
    (hFc : ContinuousOn (fun p : T × ℂ ↦ F p.1 p.2) (univ ×ˢ closedBall 0 1)) :
    ContinuousOn (fun p : T × ℂ ↦ dslope (F p.1) 0 p.2) (univ ×ˢ ball 0 1) := by
  rintro ⟨t₀, z₀⟩ ⟨-, hz₀⟩
  have h0b : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hlim : TendstoUniformlyOn (fun t ↦ dslope (F t) 0) (dslope (F t₀) 0) (𝓝 t₀) (ball 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have hev : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ closedBall (0 : ℂ) 1, x ∈ closedBall (0 : ℂ) 1 →
        dist (F t₀ x) (F t x) < ε / 2 := by
      refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
        (P := fun t x ↦ x ∈ closedBall (0 : ℂ) 1 → dist (F t₀ x) (F t x) < ε / 2) fun y hy ↦ ?_
      have h1 := Metric.tendsto_nhds.1 (hFc (t₀, y) ⟨mem_univ _, hy⟩) (ε / 4) (by positivity)
      have h2 := Metric.tendsto_nhds.1 ((hFc.comp (f := fun x ↦ (t₀, x)) (by fun_prop)
        fun x hx ↦ ⟨mem_univ t₀, hx⟩) y hy) (ε / 4) (by positivity)
      rw [eventually_nhdsWithin_iff] at h1 h2
      filter_upwards [h1, (continuous_snd.tendsto (t₀, y)).eventually h2] with p hp hp' hpy
      linarith [dist_triangle_right (F t₀ p.2) (F p.1 p.2) (F t₀ y), hp ⟨mem_univ _, hpy⟩,
        (show dist (F t₀ p.2) (F t₀ y) < ε / 4 from hp' hpy)]
    filter_upwards [hev] with t ht z hz
    have hsub : dslope (fun x ↦ F t₀ x - F t x) 0 z = dslope (F t₀) 0 z - dslope (F t) 0 z := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp only [dslope_same]
        exact deriv_fun_sub ((hFd t₀).differentiableAt h0b) ((hFd t).differentiableAt h0b)
      · simp only [dslope_of_ne _ hz0, slope_def_field]
        ring
    have hb := Complex.norm_dslope_le_div_of_mapsTo_ball (f := fun x ↦ F t₀ x - F t x)
      (R₂ := ε / 2) ((hFd t₀).sub (hFd t)) (fun x hx ↦ by
        simp only [hF0, sub_self, mem_closedBall, dist_eq_norm, sub_zero]
        simpa [dist_eq_norm] using
          (ht x (ball_subset_closedBall hx) (ball_subset_closedBall hx)).le) hz
    rw [hsub, div_one, ← dist_eq_norm] at hb
    linarith
  have ht : Tendsto Prod.fst (𝓝[univ ×ˢ ball (0 : ℂ) 1] (t₀, z₀)) (𝓝 t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto _)
  refine (show TendstoUniformlyOn (fun p : T × ℂ ↦ dslope (F p.1) 0) (dslope (F t₀) 0) _
    (ball 0 1) from fun u hu ↦ ht.eventually (hlim u hu)).tendsto_comp
      (((continuousOn_dslope h0b).2 ⟨(hFd t₀).continuousOn, (hFd t₀).differentiableAt h0b⟩)
        z₀ hz₀) ?_
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto _),
    eventually_nhdsWithin_of_forall fun p hp ↦ hp.2⟩

omit [PreconnectedSpace T] in
/-- Normalised Riemann maps of a continuous family are homotopic to their derivatives at the
origin. -/
theorem homotopic_deriv {e e' F : T → ℂ → ℂ}
    (hFc : ContinuousOn (fun p : T × ℂ ↦ F p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hF : ∀ t, IsNormalisedDiscMap (e' t) (F t))
    (hl : ∀ t c, IsLinearOnDisc (e t) c → IsLinearOnDisc (F t) c)
    (hb : ∀ t R, MapsTo (e t) (closedBall 0 1) (closedBall 0 R) →
      MapsTo (F t) (closedBall 0 1) (closedBall 0 R)) :
    (∀ t, deriv (F t) 0 ≠ 0) ∧ Continuous (fun t ↦ deriv (F t) 0) ∧
      DiscFamiliesHomotopic e F fun t z ↦ deriv (F t) 0 * z := by
  have hds := continuousOn_dslope_family (fun t ↦ (hF t).differentiableOn)
    (fun t ↦ (hF t).apply_zero) hFc
  have h0b : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hne : ∀ t, deriv (F t) 0 ≠ 0 := fun t h ↦ by
    obtain ⟨g, hg, hgF⟩ := (hF t).exists_inverse
    have hmem : F t 0 ∈ e' t '' ball 0 1 :=
      (hF t).image_ball.subset (mem_image_of_mem _ (mem_ball_self one_pos))
    have hopen : IsOpen (e' t '' ball 0 1) := by
      rw [← (hF t).image_ball]
      exact isOpen_image_of_continuousOn_injOn isOpen_ball
        ((hF t).continuousOn.mono ball_subset_closedBall) ((hF t).injOn.mono ball_subset_closedBall)
    have h1 := ((hg.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt.comp (0 : ℂ)
      ((hF t).differentiableOn.differentiableAt h0b).hasDerivAt).congr_of_eventuallyEq
        (f₁ := id) (eventually_of_mem h0b fun x hx ↦ (hgF.1 hx).symm)
    simpa [h] using h1.unique (hasDerivAt_id 0)
  refine ⟨hne, ?_, fun u t z ↦ dslope (F t) 0 ((1 - u : ℝ) * z) * z,
    ⟨?_, fun p x hx y hy h ↦ ?_, fun p ↦ mul_zero _⟩, fun t z _ ↦ ?_, fun t z _ ↦ ?_,
    fun u hu t c hc z hz ↦ ?_, fun u hu t R hR z hz ↦ ?_⟩
  · refine (hds.comp_continuous (f := fun t : T ↦ (t, (0 : ℂ))) (by fun_prop)
      fun t ↦ ⟨mem_univ _, mem_ball_self one_pos⟩).congr fun t ↦ ?_
    simp [dslope_same]
  · have hin : ∀ q ∈ (univ : Set (Icc (0 : ℝ) 1 × T)) ×ˢ ball (0 : ℂ) 1,
        ((1 - q.1.1 : ℝ) : ℂ) * q.2 ∈ ball (0 : ℂ) 1 := fun q hq ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (by linarith [q.1.1.2.2] : (0 : ℝ) ≤ 1 - q.1.1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [q.1.1.2.1])).trans_lt
        (mem_ball_zero_iff.1 hq.2)
    exact (hds.comp (f := fun q : (Icc (0 : ℝ) 1 × T) × ℂ ↦
      (q.1.2, ((1 - q.1.1 : ℝ) : ℂ) * q.2)) (by fun_prop)
      fun q hq ↦ ⟨mem_univ _, hin q hq⟩).mul continuousOn_snd
  · rcases (show 0 ≤ 1 - (p.1 : ℝ) by linarith [p.1.2.2]).eq_or_lt with hu | hu
    · simp only [← hu, ofReal_zero, zero_mul, dslope_same] at h
      exact mul_left_cancel₀ (hne p.2) h
    · have hs : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
      have hval : ∀ z : ℂ, dslope (F p.2) 0 ((1 - p.1 : ℝ) * z) * z =
          F p.2 ((1 - p.1 : ℝ) * z) / (1 - p.1 : ℝ) := fun z ↦ by
        rcases eq_or_ne z 0 with rfl | hz
        · simp [(hF p.2).apply_zero]
        · rw [dslope_of_ne _ (mul_ne_zero hs hz), slope_def_field, (hF p.2).apply_zero, sub_zero,
            sub_zero, div_mul_eq_mul_div, mul_div_mul_right _ _ hz]
      have hin : ∀ z ∈ ball (0 : ℂ) 1, ((1 - p.1 : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
        fun z hz ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.le]
          exact mul_le_one₀ (by linarith [p.1.2.1]) (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
      simp only [hval] at h
      rw [div_left_inj' hs] at h
      exact mul_left_cancel₀ hs ((hF p.2).injOn (hin x hx) (hin y hy) h)
  · rcases eq_or_ne z 0 with rfl | hz
    · simp [(hF t).apply_zero]
    · simp [dslope_of_ne _ hz, slope_def_field, (hF t).apply_zero, hz]
  · simp [dslope_same]
  · have hlin := hl t c hc
    have hb : ((1 - u : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])).trans_lt
        (mem_ball_zero_iff.1 hz)
    rcases eq_or_ne (((1 - u : ℝ) : ℂ) * z) 0 with he | he
    · have hd : deriv (F t) 0 = c := by
        rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem h0b hlin)]
        simp
      simp only [he, dslope_same, hd]
    · simp only [dslope_of_ne _ he, slope_def_field, (hF t).apply_zero, hlin hb]
      field_simp
      ring
  · have hb' : ((1 - u : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])).trans_lt
        (mem_ball_zero_iff.1 hz)
    have hslope := Complex.norm_dslope_le_div_of_mapsTo_ball (hF t).differentiableOn (R₂ := R)
      (by rw [(hF t).apply_zero]; exact (hb t R hR).mono_left ball_subset_closedBall) hb'
    rw [div_one] at hslope
    rw [mem_closedBall_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hz).le).trans hslope

/-- A family of embedded closed discs through the origin over a connected space, one of them
linear, is homotopic on the open disc to a family of linear maps, by a homotopy constant at the
linear members and inside every disc about the origin that contains the images. -/
theorem exists_discFamiliesHomotopic_linear {e : T → ℂ → ℂ}
    (hc : ContinuousOn (fun p : T × ℂ ↦ e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hi : ∀ t, InjOn (e t) (closedBall 0 1)) (h0 : ∀ t, e t 0 = 0) {t₀ : T} {c₀ : ℂ}
    (hl₀ : IsLinearOnDisc (e t₀) c₀) :
    ∃ a : T → ℂ, Continuous a ∧ (∀ t, a t ≠ 0) ∧
      DiscFamiliesHomotopic e e fun t z ↦ a t * z := by
  have hec : ∀ t, ContinuousOn (e t) (closedBall 0 1) := fun t ↦
    hc.comp (f := fun x ↦ (t, x)) (by fun_prop) fun x hx ↦ ⟨mem_univ t, hx⟩
  choose F hF using fun t ↦ IsNormalisedDiscMap.exists_of_injOn (hec t) (hi t) (h0 t)
  have hFc := IsNormalisedDiscMap.continuousOn_uncurry hc hi h0 hF
  obtain ⟨H, hH, hH0, hH1, hHl, hHb⟩ := homotopic_normalised hc hi h0 hF hl₀
  have hb : ∀ t R, MapsTo (e t) (closedBall 0 1) (closedBall 0 R) →
      MapsTo (F t) (closedBall 0 1) (closedBall 0 R) := fun t R hR ↦ by
    rw [mapsTo_iff_image_subset, ← ball_union_sphere, image_union, (hF t).image_ball,
      (hF t).image_sphere, ← image_union, ball_union_sphere]
    exact hR.image_subset
  obtain ⟨hne, hac, hlast⟩ := homotopic_deriv hFc hF
    (fun t c hl z hz ↦ by rw [← hH1 t hz]; exact hHl 1 (by simp) t c hl hz) hb
  exact ⟨_, hac, hne,
    DiscFamiliesHomotopic.trans ⟨H, hH, hH0, hH1, hHl, hHb⟩ hlast⟩

end Canon

end
