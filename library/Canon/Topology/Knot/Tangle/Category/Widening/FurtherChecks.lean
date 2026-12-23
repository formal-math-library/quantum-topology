import Canon.Topology.Knot.Tangle.Category
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set Topology Filter
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TangleCategoryChecks

/-- The map `(x, y, z) ↦ (x - a, c y, z)` sends a curve with velocity `v` to a curve with velocity
`(v₀, c v₁, v₂)`. -/
theorem hasDerivAt_rescale (a c : ℝ) {g : ℝ → ℝ³} {v : ℝ³} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun t => (!₂[g t 0 - a, c * g t 1, g t 2] : ℝ³)) !₂[v 0, c * v 1, v 2] t := by
  have hi : ∀ i, HasDerivAt (fun t => g t i) (v i) t := fun i =>
    (PiLp.hasFDerivAt_apply 2 (g t) i).comp_hasDerivAt t h
  have e : (fun t => (!₂[g t 0 - a, c * g t 1, g t 2] : ℝ³)) = fun t =>
      (g t 0 - a) • (!₂[1, 0, 0] : ℝ³) + (c * g t 1) • (!₂[0, 1, 0] : ℝ³) +
        g t 2 • (!₂[0, 0, 1] : ℝ³) := by
    funext t; ext i; fin_cases i <;> simp
  have ev : (!₂[v 0, c * v 1, v 2] : ℝ³) =
      v 0 • (!₂[1, 0, 0] : ℝ³) + (c * v 1) • (!₂[0, 1, 0] : ℝ³) + v 2 • (!₂[0, 0, 1] : ℝ³) := by
    ext i; fin_cases i <;> simp
  rw [e, ev]
  exact ((((hi 0).sub_const a).smul_const _).add (((hi 1).const_mul c).smul_const _)).add
    ((hi 2).smul_const _)

/-- The map `(x, y, z) ↦ (x - a, c y, z)` keeps a curve smooth. -/
theorem contDiff_rescale (a c : ℝ) {g : ℝ → ℝ³} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => (!₂[g t 0 - a, c * g t 1, g t 2] : ℝ³)) := by
  have hi : ∀ i, ContDiff ℝ ∞ (fun t => g t i) := fun i => contDiff_euclidean.1 h i
  have e : (fun t => (!₂[g t 0 - a, c * g t 1, g t 2] : ℝ³)) = fun t =>
      (g t 0 - a) • (!₂[1, 0, 0] : ℝ³) + (c * g t 1) • (!₂[0, 1, 0] : ℝ³) +
        g t 2 • (!₂[0, 0, 1] : ℝ³) := by
    funext t; ext i; fin_cases i <;> simp
  rw [e]
  exact ((((hi 0).sub contDiff_const).smul contDiff_const).add
    ((contDiff_const.mul (hi 1)).smul contDiff_const)).add ((hi 2).smul contDiff_const)

/-- The map `v ↦ (v₀, c v₁, v₂)`, `c ≠ 0`, sends only `0` to `0`. -/
theorem eq_zero_of_rescale {c : ℝ} (hc : c ≠ 0) {v : ℝ³} (h : (!₂[v 0, c * v 1, v 2] : ℝ³) = 0) :
    v = 0 := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [hc] at h0 h1 h2
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- A map on a circle is continuous when it is continuous read through `Circle.exp`. -/
theorem continuous_of_comp_exp {Y : Type*} [TopologicalSpace Y] {f : Circle → Y}
    (h : Continuous fun t => f (Circle.exp t)) : Continuous f :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 h

/-- The embedding of a tangle is continuous. -/
theorem continuous_toFun {X : TangleSkeleton} (T : Tangle X) : Continuous T.toFun := by
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact continuous_of_comp_exp (T.circ_contDiff i).continuous
  · refine continuous_prod_of_discrete_left.2 fun j => ?_
    exact (T.arc_contDiff j).continuous.comp continuous_subtype_val

/-- One end of a real function `h` smooth on `[0, 1]` with `h' > 0` on `(0, ε]`: the blend
`W = (1 - β) (h 0 + κ s) + β h`, `β` a smooth step from `0` at `ε / 3` to `1` at `2ε / 3` and
`κ = (h (ε / 3) - h 0) / ε`, is smooth on `(-∞, 1)`, equals `h` from `2ε / 3` on, has `W 0 = h 0`,
and has `W' > 0` on `[0, ε]`. -/
theorem exists_end_blend {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (hd : ∀ s ∈ Ioc 0 ε, 0 < deriv h s) :
    ∃ W : ℝ → ℝ, (∀ s < 1, ContDiffAt ℝ ∞ W s) ∧ (∀ s, 2 * ε / 3 ≤ s → W s = h s) ∧
      W 0 = h 0 ∧ (∀ s ∈ Icc 0 ε, 0 < deriv W s) ∧ StrictMonoOn W (Icc 0 ε) := by
  obtain ⟨a, ha, ha0⟩ : ∃ a, a = ε / 3 ∧ 0 < a := ⟨ε / 3, rfl, by positivity⟩
  let β : ℝ → ℝ := fun s => Real.smoothTransition ((s - a) / a)
  have hβc : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const a)
  have hβ0 : ∀ s ≤ a, β s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le)
  have hβ1 : ∀ s, 2 * a ≤ s → β s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ ha0]; linarith)
  have hβm : Monotone β := Real.smoothTransition.monotone.comp
    (fun x y hxy => div_le_div_of_nonneg_right (by linarith) ha0.le)
  have hβ01 : ∀ s, 0 ≤ β s ∧ β s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hhc : ContinuousOn h (Icc 0 ε) := hh.continuousOn.mono (Icc_subset_Icc le_rfl hε1.le)
  have hmono : StrictMonoOn h (Icc 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ε) hhc (fun x hx => by
      rw [interior_Icc] at hx
      exact hd x ⟨hx.1, hx.2.le⟩)
  have hah : h 0 < h a := hmono (left_mem_Icc.2 hε.le) ⟨ha0.le, by linarith⟩ ha0
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ, κ = (h a - h 0) / ε ∧ 0 < κ :=
    ⟨_, rfl, div_pos (sub_pos.2 hah) hε⟩
  let W : ℝ → ℝ := fun s => (1 - β s) * (h 0 + κ * s) + β s * h s
  have hA : ContDiff ℝ ∞ (fun s => (1 - β s) * (h 0 + κ * s)) :=
    (contDiff_const.sub hβc).mul (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hWc : ∀ s < 1, ContDiffAt ℝ ∞ W s := by
    intro s hs
    have hB : ContDiffAt ℝ ∞ (fun s => β s * h s) s := by
      rcases lt_or_ge s a with hs' | hs'
      · have : (fun s => β s * h s) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hs'] with x hx
          simp [hβ0 x (le_of_lt hx)]
        exact contDiffAt_const.congr_of_eventuallyEq this
      · have : ContDiffAt ℝ ∞ h s := hh.contDiffAt (Icc_mem_nhds (by linarith) hs)
        exact hβc.contDiffAt.mul this
    exact hA.contDiffAt.add hB
  have hWd : ∀ s ∈ Icc 0 ε, 0 < deriv W s := by
    intro s hs
    rcases lt_or_ge s a with hs' | hs'
    · have heq : W =ᶠ[𝓝 s] fun x => h 0 + κ * x := by
        filter_upwards [Iio_mem_nhds hs'] with x hx
        simp [W, hβ0 x (le_of_lt hx)]
      have hd' : HasDerivAt (fun x => h 0 + κ * x) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).const_add (h 0)
      rw [(hd'.congr_of_eventuallyEq heq).deriv]
      exact hκ0
    · have hs0 : 0 < s := by linarith
      have hs1 : s < 1 := by linarith [hs.2]
      have hhd : HasDerivAt h (deriv h s) s :=
        ((hh.contDiffAt (Icc_mem_nhds hs0 hs1)).differentiableAt (by decide)).hasDerivAt
      have hβd : HasDerivAt β (deriv β s) s :=
        (hβc.differentiable (by decide) s).hasDerivAt
      have hℓ : HasDerivAt (fun x => h 0 + κ * x) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).const_add (h 0)
      have hW : HasDerivAt W ((-deriv β s) * (h 0 + κ * s) + (1 - β s) * κ +
          (deriv β s * h s + β s * deriv h s)) s :=
        ((hβd.const_sub 1).mul hℓ).add (hβd.mul hhd)
      rw [hW.deriv]
      have hβ' : 0 ≤ deriv β s := hβm.deriv_nonneg
      have hhs : 0 < deriv h s := hd s ⟨hs0, hs.2⟩
      have hgap : 0 ≤ h s - h 0 - κ * s := by
        have h1 : h a ≤ h s := hmono.monotoneOn ⟨ha0.le, by linarith⟩ hs hs'
        have h2 : κ * s ≤ κ * ε := mul_le_mul_of_nonneg_left hs.2 hκ0.le
        have h3 : κ * ε = h a - h 0 := by rw [hκ]; field_simp
        linarith
      obtain ⟨hb0, hb1⟩ := hβ01 s
      have hpos : 0 < (1 - β s) * κ + β s * deriv h s := by
        rcases le_or_gt (β s) (1 / 2) with hb | hb <;> nlinarith
      nlinarith [mul_nonneg hβ' hgap]
  refine ⟨W, hWc, fun s hs => ?_, ?_, hWd, ?_⟩
  · simp [W, hβ1 s (by linarith)]
  · simp [W, hβ0 0 ha0.le]
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε) (fun x hx => ?_) (fun x hx => ?_)
    · exact (hWc x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · exact hWd x (interior_subset hx)

/-- Two strictly increasing continuous functions on `[0, ε]` with the same values at `0` and `ε`
differ by a bijection `τ` of `[0, ε]`: `W = h ∘ τ` there. -/
theorem exists_bijOn_Icc {W h : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hW : StrictMonoOn W (Icc 0 ε))
    (hh : StrictMonoOn h (Icc 0 ε)) (hWc : ContinuousOn W (Icc 0 ε))
    (hhc : ContinuousOn h (Icc 0 ε)) (h0 : W 0 = h 0) (h1 : W ε = h ε) :
    ∃ τ : ℝ → ℝ, BijOn τ (Icc 0 ε) (Icc 0 ε) ∧ ∀ s ∈ Icc 0 ε, W s = h (τ s) := by
  have himg : ∀ {f : ℝ → ℝ}, StrictMonoOn f (Icc 0 ε) → ContinuousOn f (Icc 0 ε) →
      f '' Icc 0 ε = Icc (f 0) (f ε) := fun hf hfc =>
    Subset.antisymm hf.monotoneOn.image_Icc_subset (intermediate_value_Icc hε hfc)
  have hJ : W '' Icc 0 ε = h '' Icc 0 ε := by rw [himg hW hWc, himg hh hhc, h0, h1]
  have hbW : BijOn W (Icc 0 ε) (h '' Icc 0 ε) := hJ ▸ hW.injOn.bijOn_image
  have hbh : BijOn h (Icc 0 ε) (h '' Icc 0 ε) := hh.injOn.bijOn_image
  refine ⟨Function.invFunOn h (Icc 0 ε) ∘ W, (hbh.symm hbh.invOn_invFunOn.symm).comp hbW,
    fun s hs => ?_⟩
  exact (Function.invFunOn_eq (hbW.mapsTo hs)).symm

/-- One end of a real function `h` smooth on `[0, 1]` with `h' ≠ 0` on `(0, ε]`: a function `W`
smooth on `(-∞, 1)`, equal to `h` from `2ε / 3` on, with `W 0 = h 0`, `W' ≠ 0` on `[0, ε]`, and
`W = h ∘ τ` on `[0, ε]` for a bijection `τ` of `[0, ε]`. -/
theorem exists_end_blend' {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (hd : ∀ s ∈ Ioc 0 ε, deriv h s ≠ 0) :
    ∃ W : ℝ → ℝ, (∀ s < 1, ContDiffAt ℝ ∞ W s) ∧ (∀ s, 2 * ε / 3 ≤ s → W s = h s) ∧
      W 0 = h 0 ∧ (∀ s ∈ Icc 0 ε, deriv W s ≠ 0) ∧
      ∃ τ : ℝ → ℝ, BijOn τ (Icc 0 ε) (Icc 0 ε) ∧ ∀ s ∈ Icc 0 ε, W s = h (τ s) := by
  have hsub : Ioc 0 ε ⊆ Ioo 0 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hε1⟩
  have hdc : ContinuousOn (deriv h) (Ioc 0 ε) :=
    ((hh.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo
      (by simp)).mono hsub
  have hhc : ContinuousOn h (Icc 0 ε) := hh.continuousOn.mono (Icc_subset_Icc le_rfl hε1.le)
  have hsign : (∀ s ∈ Ioc 0 ε, 0 < deriv h s) ∨ (∀ s ∈ Ioc 0 ε, deriv h s < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩ := hcon
    have h1' : deriv h s1 < 0 := lt_of_le_of_ne h1 (hd s1 hs1)
    have h2' : 0 < deriv h s2 := lt_of_le_of_ne h2 (hd s2 hs2).symm
    have hu : uIcc s1 s2 ⊆ Ioc 0 ε := ordConnected_Ioc.uIcc_subset hs1 hs2
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (hdc.mono hu)
      (mem_uIcc.2 (Or.inl ⟨h1'.le, h2'.le⟩) : (0 : ℝ) ∈ uIcc (deriv h s1) (deriv h s2))
    exact hd t (hu ht) hft
  rcases hsign with hpos | hneg
  · obtain ⟨W, hWc, hWh, hW0, hWd, hWm⟩ := exists_end_blend hε hε1 hh hpos
    have hmono : StrictMonoOn h (Icc 0 ε) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 ε) hhc (fun x hx => by
        rw [interior_Icc] at hx
        exact hpos x ⟨hx.1, hx.2.le⟩)
    refine ⟨W, hWc, hWh, hW0, fun s hs => (hWd s hs).ne', ?_⟩
    exact exists_bijOn_Icc hε.le hWm hmono
      (fun x hx => (hWc x (by linarith [hx.2])).continuousAt.continuousWithinAt) hhc hW0
      (hWh ε (by linarith))
  · have hpos : ∀ s ∈ Ioc 0 ε, 0 < deriv (fun s => -h s) s := fun s hs => by
      rw [deriv.fun_neg]; linarith [hneg s hs]
    obtain ⟨W, hWc, hWh, hW0, hWd, hWm⟩ := exists_end_blend hε hε1 hh.neg hpos
    have hmono : StrictMonoOn (fun s => -h s) (Icc 0 ε) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 ε) hhc.neg (fun x hx => by
        rw [interior_Icc] at hx
        exact hpos x ⟨hx.1, hx.2.le⟩)
    obtain ⟨τ, hτ, hτW⟩ := exists_bijOn_Icc hε.le hWm hmono
      (fun x hx => (hWc x (by linarith [hx.2])).continuousAt.continuousWithinAt) hhc.neg hW0
      (hWh ε (by linarith))
    refine ⟨fun s => -W s, fun s hs => (hWc s hs).neg, fun s hs => by simp [hWh s hs],
      by simp [hW0], fun s hs => ?_, τ, hτ, fun s hs => by simp [hτW s hs]⟩
    rw [deriv.fun_neg]
    exact neg_ne_zero.2 (hWd s hs).ne'

/-- A curve in `ℝ³` given componentwise has the componentwise velocity. -/
theorem hasDerivAt_vec3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ} (h0 : HasDerivAt f0 d0 t)
    (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun t => (!₂[f0 t, f1 t, f2 t] : ℝ³)) (!₂[d0, d1, d2] : ℝ³) t := by
  have e : (fun t => (!₂[f0 t, f1 t, f2 t] : ℝ³)) = fun t =>
      f0 t • (!₂[1, 0, 0] : ℝ³) + f1 t • (!₂[0, 1, 0] : ℝ³) + f2 t • (!₂[0, 0, 1] : ℝ³) := by
    funext t; ext i; fin_cases i <;> simp
  have ev : (!₂[d0, d1, d2] : ℝ³) =
      d0 • (!₂[1, 0, 0] : ℝ³) + d1 • (!₂[0, 1, 0] : ℝ³) + d2 • (!₂[0, 0, 1] : ℝ³) := by
    ext i; fin_cases i <;> simp
  rw [e, ev]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

/-- A coordinate of a curve smooth on `[0, 1]` that is constant on `[0, ε]` and on `[1 - ε, 1]`
extends, through the clamp `s ↦ max 0 (min 1 s)`, to a smooth function on `ℝ`, constant near
each `s < ε` and each `s > 1 - ε`. -/
theorem clamp_coord {x : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hx : ContDiffOn ℝ ∞ x (Icc 0 1)) (h0 : ∀ s ∈ Icc 0 ε, x s = x 0)
    (h1 : ∀ s ∈ Icc (1 - ε) 1, x s = x 1) :
    ContDiff ℝ ∞ (fun s => x (max 0 (min 1 s))) ∧
      (∀ s < ε, (fun s => x (max 0 (min 1 s))) =ᶠ[𝓝 s] fun _ => x 0) ∧
      (∀ s, 1 - ε < s → (fun s => x (max 0 (min 1 s))) =ᶠ[𝓝 s] fun _ => x 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, x (max 0 (min 1 s)) = x s := by
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, max 0 (min 1 s) = s := fun s hs => by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hl : ∀ s < ε, (fun s => x (max 0 (min 1 s))) =ᶠ[𝓝 s] fun _ => x 0 := by
    intro s hs
    filter_upwards [Iio_mem_nhds hs] with y hy
    apply h0
    refine ⟨le_max_left _ _, max_le hε.le ((min_le_right _ _).trans hy.le)⟩
  have hr : ∀ s, 1 - ε < s → (fun s => x (max 0 (min 1 s))) =ᶠ[𝓝 s] fun _ => x 1 := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with y hy
    apply h1
    refine ⟨le_max_of_le_right (le_min (by linarith) hy.le), max_le (by norm_num)
      (min_le_left _ _)⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, hl, hr, fun s hs => by rw [hc s hs]⟩
  rcases lt_or_ge s ε with hs | hs
  · exact contDiffAt_const.congr_of_eventuallyEq (hl s hs)
  rcases lt_or_ge (1 - ε) s with hs' | hs'
  · exact contDiffAt_const.congr_of_eventuallyEq (hr s hs')
  have hs0 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have heq : (fun s => x (max 0 (min 1 s))) =ᶠ[𝓝 s] x := by
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with y hy
    rw [hc y (Ioo_subset_Icc_self hy)]
  exact (hx.contDiffAt (Icc_mem_nhds hs0.1 hs0.2)).congr_of_eventuallyEq heq

/-- The smooth extension of an arc (a re-parametrization): a curve `γ` smooth on `[0, 1]` only,
with nonzero velocity within `[0, 1]` and vertical on `[0, ε] ∪ [1 - ε, 1]`, is `Γ ∘ τ⁻¹` on
`[0, 1]` for a curve `Γ` smooth on all of `ℝ` with nonzero velocity on `[0, 1]`, vertical on
`[0, ε / 2] ∪ [1 - ε / 2, 1]`, with the same ends, and a bijection `τ` of `[0, 1]`. Near the ends
the height of `Γ` is a smooth blend of `γ`'s height with a linear one. -/
theorem exists_smooth_arc {γ : ℝ → ℝ³} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) s ≠ 0)
    (hv : ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      derivWithin γ (Icc 0 1) s 0 = 0 ∧ derivWithin γ (Icc 0 1) s 1 = 0) :
    ∃ (Γ : ℝ → ℝ³) (τ : ℝ → ℝ), ContDiff ℝ ∞ Γ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, deriv Γ s ≠ 0) ∧ BijOn τ (Icc 0 1) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Γ s = γ (τ s)) ∧ Γ 0 = γ 0 ∧ Γ 1 = γ 1 ∧
      ∀ s ∈ Icc 0 (ε / 2) ∪ Icc (1 - ε / 2) 1, deriv Γ s 0 = 0 ∧ deriv Γ s 1 = 0 := by
  have hcomp : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun s => γ s i) (Icc 0 1) := fun i =>
    contDiffOn_euclidean.1 hγ i
  have hdw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3,
      HasDerivWithinAt (fun s => γ s i) (derivWithin γ (Icc 0 1) s i) (Icc 0 1) s :=
    fun s hs i => (PiLp.hasFDerivAt_apply 2 (γ s) i).comp_hasDerivWithinAt s
      ((hγ.differentiableOn (by decide) s hs).hasDerivWithinAt)
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (derivWithin γ (Icc 0 1) s) s := by
    intro s hs
    have hda : DifferentiableAt ℝ γ s :=
      (hγ.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by decide)
    rw [hda.derivWithin (uniqueDiffOn_Icc zero_lt_one s (Ioo_subset_Icc_self hs))]
    exact hda.hasDerivAt
  have hintc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      HasDerivAt (fun s => γ s i) (derivWithin γ (Icc 0 1) s i) s :=
    fun s hs i => (PiLp.hasFDerivAt_apply 2 (γ s) i).comp_hasDerivAt s (hint s hs)
  have hsub0 : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsub1 : Icc (1 - ε) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hconst : ∀ i : Fin 3, i ≠ 2 →
      (∀ s ∈ Icc 0 ε, γ s i = γ 0 i) ∧ ∀ s ∈ Icc (1 - ε) 1, γ s i = γ 1 i := by
    intro i hi
    have hvi : ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1, derivWithin γ (Icc 0 1) s i = 0 := by
      intro s hs
      obtain ⟨h0, h1⟩ := hv s hs
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd rfl hi
    constructor
    · refine constant_of_derivWithin_zero (((hcomp i).differentiableOn (by decide)).mono hsub0)
        (fun x hx => ?_)
      have hx' : x ∈ Icc 0 ε := Ico_subset_Icc_self hx
      rw [((hdw x (hsub0 hx') i).mono hsub0).derivWithin (uniqueDiffOn_Icc hε x hx')]
      exact hvi x (Or.inl hx')
    · have key := constant_of_derivWithin_zero
        (((hcomp i).differentiableOn (by decide)).mono hsub1) (fun x hx => by
          have hx' : x ∈ Icc (1 - ε) 1 := Ico_subset_Icc_self hx
          rw [((hdw x (hsub1 hx') i).mono hsub1).derivWithin
            (uniqueDiffOn_Icc (by linarith) x hx')]
          exact hvi x (Or.inr hx'))
      intro s hs
      rw [key s hs, key 1 ⟨by linarith, le_rfl⟩]
  let zc : ℝ → ℝ := fun s => γ s 2
  have hzc : ContDiffOn ℝ ∞ zc (Icc 0 1) := hcomp 2
  have hz : ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1, derivWithin γ (Icc 0 1) s 2 ≠ 0 := by
    intro s hs h2
    obtain ⟨h0, h1⟩ := hv s hs
    apply hd s (hs.elim (fun h => hsub0 h) (fun h => hsub1 h))
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hdzc : ∀ s ∈ Ioo (0 : ℝ) 1, deriv zc s = derivWithin γ (Icc 0 1) s 2 :=
    fun s hs => (hintc s hs 2).deriv
  have hd0 : ∀ s ∈ Ioc 0 ε, deriv zc s ≠ 0 := fun s hs => by
    rw [hdzc s ⟨hs.1, by linarith [hs.2]⟩]
    exact hz s (Or.inl (Ioc_subset_Icc_self hs))
  obtain ⟨W₀, hW₀c, hW₀h, hW₀0, hW₀d, τ₀, hτ₀, hτ₀W⟩ :=
    exists_end_blend' hε (by linarith) hzc hd0
  let zr : ℝ → ℝ := fun s => zc (1 - s)
  have hzr : ContDiffOn ℝ ∞ zr (Icc 0 1) :=
    hzc.comp (contDiff_const.sub contDiff_id).contDiffOn
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hd1 : ∀ s ∈ Ioc 0 ε, deriv zr s ≠ 0 := by
    intro s hs
    show deriv (fun x => zc (1 - x)) s ≠ 0
    rw [deriv_comp_const_sub, neg_ne_zero,
      hdzc (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    exact hz (1 - s) (Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  obtain ⟨W₁, hW₁c, hW₁h, hW₁0, hW₁d, τ₁, hτ₁, hτ₁W⟩ :=
    exists_end_blend' hε (by linarith) hzr hd1
  let W : ℝ → ℝ := fun s => if s ≤ 1 / 2 then W₀ s else W₁ (1 - s)
  have hWl : ∀ s < 1 / 2, W =ᶠ[𝓝 s] W₀ := fun s hs => by
    filter_upwards [Iio_mem_nhds hs] with y hy
    have hy' : y ≤ 1 / 2 := le_of_lt hy
    simp only [W, if_pos hy']
  have hWr : ∀ s, 1 / 2 < s → W =ᶠ[𝓝 s] fun x => W₁ (1 - x) := fun s hs => by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hy' : ¬ (y ≤ 1 / 2) := not_le.2 hy
    simp only [W, if_neg hy']
  have hWm : ∀ s ∈ Icc (2 * ε / 3) (1 - 2 * ε / 3), W s = zc s := by
    intro s hs
    by_cases hs2 : s ≤ 1 / 2
    · simp only [W, if_pos hs2]
      exact hW₀h s hs.1
    · simp only [W, if_neg hs2]
      rw [hW₁h (1 - s) (by linarith [hs.2])]
      simp [zr]
  have hWc : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
    · exact (hW₀c s (by linarith)).congr_of_eventuallyEq (hWl s hs)
    · have heq : W =ᶠ[𝓝 (1 / 2 : ℝ)] zc := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 6 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 5 / 6)] with y hy
        exact hWm y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact (hzc.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).congr_of_eventuallyEq
        heq
    · exact ((hW₁c (1 - s) (by linarith)).comp s
        (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq (hWr s hs)
  obtain ⟨hX0c, hX0l, hX0r, hX0e⟩ :=
    clamp_coord hε (hcomp 0) (hconst 0 (by decide)).1 (hconst 0 (by decide)).2
  obtain ⟨hX1c, hX1l, hX1r, hX1e⟩ :=
    clamp_coord hε (hcomp 1) (hconst 1 (by decide)).1 (hconst 1 (by decide)).2
  let Γ : ℝ → ℝ³ := fun s => !₂[γ (max 0 (min 1 s)) 0, γ (max 0 (min 1 s)) 1, W s]
  have hΓd : ∀ s, HasDerivAt Γ !₂[deriv (fun s => γ (max 0 (min 1 s)) 0) s,
      deriv (fun s => γ (max 0 (min 1 s)) 1) s, deriv W s] s := fun s =>
    hasDerivAt_vec3 (hX0c.differentiable (by decide) s).hasDerivAt
      (hX1c.differentiable (by decide) s).hasDerivAt (hWc.differentiable (by decide) s).hasDerivAt
  have hΓm : ∀ s ∈ Icc (2 * ε / 3) (1 - 2 * ε / 3), Γ s = γ s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ext i; fin_cases i
    · exact hX0e s hs01
    · exact hX1e s hs01
    · exact hWm s hs
  let τ : ℝ → ℝ := fun s => if s ≤ ε then τ₀ s else if s < 1 - ε then s else 1 - τ₁ (1 - s)
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      (s ≤ ε ∧ τ s = τ₀ s ∧ τ s ∈ Icc 0 ε) ∨ (ε < s ∧ s < 1 - ε ∧ τ s = s) ∨
        (1 - ε ≤ s ∧ 1 - s ∈ Icc 0 ε ∧ τ s = 1 - τ₁ (1 - s) ∧ τ₁ (1 - s) ∈ Icc 0 ε) := by
    intro s hs
    by_cases h1 : s ≤ ε
    · left
      have e : τ s = τ₀ s := if_pos h1
      exact ⟨h1, e, e ▸ hτ₀.mapsTo ⟨hs.1, h1⟩⟩
    · by_cases h2 : s < 1 - ε
      · right; left
        exact ⟨not_le.1 h1, h2, by simp only [τ, if_neg h1, if_pos h2]⟩
      · right; right
        have hm : 1 - s ∈ Icc 0 ε := ⟨by linarith [hs.2], by linarith [not_lt.1 h2]⟩
        exact ⟨not_lt.1 h2, hm, by simp only [τ, if_neg h1, if_neg h2], hτ₁.mapsTo hm⟩
  refine ⟨Γ, τ, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hX0c
    · exact hX1c
    · exact hWc
  · intro s hs
    rcases le_or_gt s ε with hs1 | hs1
    · rw [(hΓd s).deriv]
      intro h0
      have h2 : deriv W s = 0 := by simpa using congrArg (· 2) h0
      rw [(hWl s (by linarith)).deriv_eq] at h2
      exact hW₀d s ⟨hs.1, hs1⟩ h2
    rcases le_or_gt (1 - ε) s with hs2 | hs2
    · rw [(hΓd s).deriv]
      intro h0
      have h2 : deriv W s = 0 := by simpa using congrArg (· 2) h0
      rw [(hWr s (by linarith)).deriv_eq, deriv_comp_const_sub, neg_eq_zero] at h2
      exact hW₁d (1 - s) ⟨by linarith [hs.2], by linarith⟩ h2
    · have heq : Γ =ᶠ[𝓝 s] γ := by
        filter_upwards [Ioo_mem_nhds hs1 hs2] with y hy
        exact hΓm y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [heq.deriv_eq, (hint s ⟨by linarith, by linarith⟩).deriv]
      exact hd s hs
  · intro s hs
    rcases key s hs with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h, h'⟩
    · exact hsub0 h
    · rw [h]; exact hs
    · rw [h]; exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · intro s hs t ht hst
    rcases key s hs with ⟨hs1, e1, m1⟩ | ⟨hs1, hs2, e1⟩ | ⟨hs1, hm1, e1, m1⟩ <;>
    rcases key t ht with ⟨ht1, f1, n1⟩ | ⟨ht1, ht2, f1⟩ | ⟨ht1, hn1, f1, n1⟩
    · rw [e1, f1] at hst
      exact hτ₀.injOn ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst
    · rw [hst, f1] at m1; linarith [m1.2]
    · exfalso; linarith [m1.2, n1.2]
    · rw [← hst, e1] at n1; linarith [n1.2]
    · rw [e1, f1] at hst; exact hst
    · rw [e1, f1] at hst; linarith [n1.2]
    · exfalso; linarith [n1.2, m1.2]
    · rw [e1, f1] at hst; linarith [m1.2]
    · rw [e1, f1] at hst
      have := hτ₁.injOn hm1 hn1 (by linarith)
      linarith
  · intro t ht
    rcases le_or_gt t ε with ht1 | ht1
    · obtain ⟨s, hs, rfl⟩ := hτ₀.surjOn ⟨ht.1, ht1⟩
      exact ⟨s, hsub0 hs, if_pos hs.2⟩
    rcases lt_or_ge t (1 - ε) with ht2 | ht2
    · exact ⟨t, ht, by simp only [τ, if_neg (not_le.2 ht1), if_pos ht2]⟩
    · obtain ⟨u, hu, hut⟩ := hτ₁.surjOn (⟨by linarith [ht.2], by linarith⟩ : 1 - t ∈ Icc 0 ε)
      refine ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      have n1 : ¬ (1 - u ≤ ε) := by linarith [hu.2]
      have n2 : ¬ (1 - u < 1 - ε) := by linarith [hu.2]
      simp only [τ, if_neg n1, if_neg n2, sub_sub_cancel, hut]
  · intro s hs
    rcases key s hs with ⟨hs1, e1, m1⟩ | ⟨hs1, hs2, e1⟩ | ⟨hs1, hm1, e1, m1⟩
    · have m1' : τ₀ s ∈ Icc 0 ε := e1 ▸ m1
      rw [e1]
      ext i; fin_cases i
      · show γ (max 0 (min 1 s)) 0 = γ (τ₀ s) 0
        rw [hX0e s hs, (hconst 0 (by decide)).1 s ⟨hs.1, hs1⟩,
          (hconst 0 (by decide)).1 _ m1']
      · show γ (max 0 (min 1 s)) 1 = γ (τ₀ s) 1
        rw [hX1e s hs, (hconst 1 (by decide)).1 s ⟨hs.1, hs1⟩,
          (hconst 1 (by decide)).1 _ m1']
      · show W s = zc (τ₀ s)
        rw [(hWl s (by linarith)).eq_of_nhds]
        exact hτ₀W s ⟨hs.1, hs1⟩
    · rw [e1]
      exact hΓm s ⟨by linarith, by linarith⟩
    · rw [e1]
      have m2 : 1 - τ₁ (1 - s) ∈ Icc (1 - ε) 1 := ⟨by linarith [m1.2], by linarith [m1.1]⟩
      ext i; fin_cases i
      · show γ (max 0 (min 1 s)) 0 = γ (1 - τ₁ (1 - s)) 0
        rw [hX0e s hs, (hconst 0 (by decide)).2 s ⟨hs1, hs.2⟩, (hconst 0 (by decide)).2 _ m2]
      · show γ (max 0 (min 1 s)) 1 = γ (1 - τ₁ (1 - s)) 1
        rw [hX1e s hs, (hconst 1 (by decide)).2 s ⟨hs1, hs.2⟩, (hconst 1 (by decide)).2 _ m2]
      · show W s = zc (1 - τ₁ (1 - s))
        rw [(hWr s (by linarith)).eq_of_nhds]
        exact hτ₁W (1 - s) hm1
  · ext i; fin_cases i
    · show γ (max 0 (min 1 0)) 0 = γ 0 0
      norm_num
    · show γ (max 0 (min 1 0)) 1 = γ 0 1
      norm_num
    · show W 0 = zc 0
      rw [(hWl 0 (by norm_num)).eq_of_nhds, hW₀0]
  · ext i; fin_cases i
    · show γ (max 0 (min 1 1)) 0 = γ 1 0
      norm_num
    · show γ (max 0 (min 1 1)) 1 = γ 1 1
      norm_num
    · show W 1 = zc 1
      rw [(hWr 1 (by norm_num)).eq_of_nhds]
      simp [hW₁0, zr]
  · intro s hs
    rw [(hΓd s).deriv]
    rcases hs with hs | hs
    · rw [(hX0l s (by linarith [hs.2])).deriv_eq, (hX1l s (by linarith [hs.2])).deriv_eq]
      simp
    · rw [(hX0r s (by linarith [hs.1])).deriv_eq, (hX1r s (by linarith [hs.1])).deriv_eq]
      simp

end TangleCategoryChecks
