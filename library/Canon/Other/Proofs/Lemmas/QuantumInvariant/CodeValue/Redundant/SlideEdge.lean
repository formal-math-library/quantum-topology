import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.SlideAngles
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code

/-!
# The edge of two discs read on two curves

In a plane chart a curve round the union of two discs runs, where it crosses the upper family,
along one of their two circles in the same direction, and takes the crossings of each in order,
those of the near disc in one block.

## Main results

* `CodeValue.exists_slideCurve`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.CodeValue

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Where two curves agree up to an increasing change of parameter, their velocities point the
same way. -/
theorem exists_pos_smul_velocity {C E : SimpleClosedCurve (𝓡 2) F} {φ : ℝ → ℝ} {t : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 t) (h : ∀ u ∈ U, C u = E (φ u)) (hd : DifferentiableAt ℝ φ t)
    (hm : StrictMonoOn φ U) : ∃ l > (0 : ℝ), C.velocity t = l • E.velocity (φ t) := by
  have hv : C.velocity t = deriv φ t • E.velocity (φ t) := by
    have hc := curveVelocity_comp (I := 𝓡 2) (γ := E.toFun)
      (E.contMDiff_toFun.mdifferentiableAt (by simp) (x := φ t)) hd
    have he : C.toFun =ᶠ[𝓝 t] E.toFun ∘ φ := eventually_of_mem hU h
    unfold SimpleClosedCurve.velocity
    rw [he.mfderiv_eq]
    exact hc
  have h0 : 0 ≤ deriv φ t := by
    refine ge_of_tendsto hd.hasDerivAt.tendsto_slope ?_
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show u ≠ t from hne) with hlt | hlt
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hm hu (mem_of_mem_nhds hU) hlt).le)
        (sub_nonpos.2 hlt.le)
    · exact div_nonneg (sub_nonneg.2 (hm (mem_of_mem_nhds hU) hu hlt).le) (sub_nonneg.2 hlt.le)
  refine ⟨deriv φ t, h0.lt_of_ne fun hz => C.immersion t ?_, hv⟩
  show C.velocity t = 0
  rw [hv, ← hz, zero_smul]

/-- For circles `P` and `S` in a chart and the edge `C₀` of the union of their discs there is a
parameter of the edge which splits at the crossings with the upper family as a slide needs. -/
theorem exists_slideCurve (o : ManifoldOrientation (𝓡 2) F) {m : ℕ}
    {b : Fin m → SimpleClosedCurve (𝓡 2) F} {f : EuclideanSpace ℝ (Fin 2) → F}
    {L τ R' ρ κ : ℝ} {r : ℝ → ℝ} {C₀ P S : SimpleClosedCurve (𝓡 2) F} (hτ : 0 < τ)
    (hτR : τ < R') (hτL : τ < L) (hρ : L - τ < ρ) (hρ' : ρ ≤ L + R')
    (hP : ∀ t, P t = f (turnPolar (t, R')))
    (hS : ∀ t, S t = f (turnPolar (0, L) + turnPolar (t + 1 / 2, ρ)))
    (hC₀ : ∀ t, C₀ t = f (starPoint (turnPolar (0, τ)) r t))
    (hlens : closedBall (turnPolar (0, L)) ρ ∩ closedBall 0 R' ⊆ ball (turnPolar (0, τ)) κ)
    (hfree : ∀ x, ‖x - turnPolar (0, τ)‖ ≤ κ → ∀ i, f x ∉ (b i).range)
    (hr₂ : ∀ t, rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t ≤ r t)
    (hrle : ∀ t, r t ≤ max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R' t)
      (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t))
    (hrne : ∀ t, κ < r t → rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R' t ≠
      rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t)
    (hreq : ∀ t, κ ≤ max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R' t)
      (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t) →
      r t = max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) R' t)
        (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t))
    (hfi : InjOn f (sphere (turnPolar (0, L)) ρ)) (hSb : ∀ i, S.IsTransverse (b i))
    (hκ : κ < ρ + (L - τ)) (hfar : R' - τ < ρ + (L - τ)) :
    ∃ (C : SimpleClosedCurve (𝓡 2) F) (hole : ℝ → Prop) (φ ψ : ℝ → ℝ) (θ : ℝ),
      C.range = C₀.range ∧ (∀ i, C 0 ∉ (b i).range) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, C t ∈ (b i).range →
        (hole t → φ t ∈ Ioo (0 : ℝ) 1 ∧ C t = P (φ t) ∧
          ∃ l > (0 : ℝ), C.velocity t = l • P.velocity (φ t)) ∧
        (¬hole t → ψ t ∈ Ioo (0 : ℝ) 1 ∧ C t = S (ψ t) ∧
          ∃ l > (0 : ℝ), C.velocity t = l • S.velocity (ψ t))) ∧
      (∀ i, ∀ v ∈ Ioo (0 : ℝ) 1, P v ∈ (b i).range →
        ∃ t ∈ Ioo (0 : ℝ) 1, hole t ∧ φ t = v ∧ C t = P v) ∧
      (∀ i, ∀ w ∈ Ioo (0 : ℝ) 1, S w ∈ (b i).range →
        ∃ t ∈ Ioo (0 : ℝ) 1, ¬hole t ∧ ψ t = w ∧ C t = S w) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, C t ∈ ⋃ i, (b i).range →
        C t' ∈ ⋃ i, (b i).range →
        (hole t → hole t' → t < t' → φ t < φ t') ∧
        (¬hole t → ¬hole t' → t < t' → (θ ≤ ψ t ↔ θ ≤ ψ t') → ψ t < ψ t') ∧
        (¬hole t → hole t' → (t < t' ↔ θ ≤ ψ t)) ∧
        (¬hole t → ¬hole t' → θ ≤ ψ t → ψ t' < θ → t < t') := by
  classical
  set z := turnPolar ((0 : ℝ), τ) with hzdef
  set c₂ := turnPolar ((0 : ℝ), L) with hc₂
  set r₁ := rayRadius (turnPolar (0, 0)) z R' with hr₁def
  set r₂ := rayRadius c₂ z ρ with hr₂def
  have h00 : turnPolar ((0 : ℝ), (0 : ℝ)) = 0 := by rw [turnPolar_smul, zero_smul]
  have hz₁ : ‖turnPolar ((0 : ℝ), (0 : ℝ)) - z‖ < R' := by
    rwa [hzdef, turnPolar_sub_turnPolar, norm_turnPolar, zero_sub, abs_neg, abs_of_pos hτ]
  have hz₂ : ‖c₂ - z‖ < ρ := by
    rwa [hzdef, hc₂, turnPolar_sub_turnPolar, norm_turnPolar, abs_of_pos (sub_pos.2 hτL)]
  have hr₁p := rayRadius_pos hz₁
  have hr₂p := rayRadius_pos hz₂
  have hR₁ : ∀ u, ‖starPoint z r₁ u‖ = R' := fun u => by
    simpa [r₁, h00] using norm_starPoint_rayRadius_sub hz₁ u
  have hR₂ : ∀ u, ‖starPoint z r₂ u - c₂‖ = ρ := norm_starPoint_rayRadius_sub hz₂
  have hPA : ∀ u, f (starPoint z r₁ u) = P (nearTurn τ R' u) := fun u => by
    rw [hP, turnPolar_nearTurn hτ hτR]
  have hSB : ∀ u, f (starPoint z r₂ u) = S (farTurn L τ ρ u) := fun u => by
    rw [hS, turnPolar_add_half, turnPolar_farTurn hτL hρ]
    congr 1
    abel
  have hbig : ∀ {ρ' : ℝ → ℝ} {u : ℝ}, 0 < ρ' u →
      f (starPoint z ρ' u) ∈ ⋃ i, (b i).range → κ < ρ' u := fun {ρ' u} h0 h => by
    by_contra hle
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    refine hfree _ ?_ i hi
    rw [starPoint, add_sub_cancel_left, norm_turnPolar, abs_of_pos h0]
    exact not_lt.1 hle
  have hhalf := isNearArc_half hτ hτR hτL hρ hρ'
  -- a base point
  obtain ⟨ε, hε, hεn, hεb⟩ : ∃ ε ∈ Ioo (0 : ℝ) (1 / 4), ¬IsNearArc L τ R' ρ ε ∧
      ∀ i, C₀ ε ∉ (b i).range := by
    have h0 : r₁ 0 < r₂ 0 ∧ κ < r₂ 0 := by
      simp only [hr₁def, hr₂def, hzdef, hc₂, rayRadius_axis, mul_zero, Real.cos_zero, mul_one]
      rw [show (L - τ) ^ 2 + (ρ ^ 2 - (L - τ) ^ 2) = ρ ^ 2 by ring,
        show (0 - τ) ^ 2 + (R' ^ 2 - (0 - τ) ^ 2) = R' ^ 2 by ring,
        Real.sqrt_sq (by linarith : 0 ≤ ρ), Real.sqrt_sq (by linarith : 0 ≤ R')]
      constructor <;> linarith
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), r₁ u < r₂ u ∧ κ < r₂ u :=
      (((contDiff_rayRadius hz₁).continuous.prodMk (contDiff_rayRadius hz₂).continuous).tendsto 0
        ).eventually (((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds h0)
    set E : Set ℝ := Icc 0 (1 / 4) ∩ (fun u => f (starPoint z r₂ u)) ⁻¹'
      (⋃ i, S.range ∩ (b i).range)
    have hinj : InjOn (fun u => f (starPoint z r₂ u)) (Icc 0 (1 / 4)) := fun u hu v hv huv => by
      obtain ⟨-, n, hn⟩ := turnPolar_eq (p := (u, r₂ u)) (q := (v, r₂ v)) (hr₂p u) (hr₂p v)
        (add_left_cancel (hfi (mem_sphere_iff_norm.2 (hR₂ u)) (mem_sphere_iff_norm.2 (hR₂ v)) huv))
      simp only at hn
      have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hu.1, hv.2])
      have h2 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hu.2, hv.1])
      obtain rfl : n = 0 := by omega
      simpa using hn.symm
    have hEfin : E.Finite := Finite.of_finite_image
      ((finite_iUnion fun i => finite_inter_range o (hSb i)).subset
        (image_subset_iff.2 inter_subset_right)) (hinj.mono inter_subset_left)
    obtain ⟨u, hu, ⟨h1, h2⟩, hE⟩ := ((eventually_mem_set.2
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).and
      ((eventually_nhdsWithin_of_eventually_nhds hev).and
        (eventually_nhdsWithin_of_eventually_nhds ((hEfin.subset sdiff_subset).isClosed.isOpen_compl
          |>.mem_nhds (show (0 : ℝ) ∈ (E \ {0})ᶜ from fun h => h.2 rfl))))).exists
    refine ⟨u, hu, not_le.2 h1, fun i hi => hE ⟨⟨⟨hu.1.le, hu.2.le⟩, mem_iUnion.2 ⟨i, ?_⟩⟩,
      fun h => hu.1.ne' h⟩⟩
    have hru : r u = r₂ u := by rw [hreq u (h2.le.trans (le_max_right _ _)), max_eq_right h1.le]
    rw [hC₀, starPoint, hru] at hi
    exact ⟨⟨_, (hSB u).symm⟩, hi⟩
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hshift : SimpleClosedCurve.IsParameterChange fun t : ℝ => t + ε :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, 1, .inl rfl, fun t => by push_cast; ring⟩
  -- a crossing of the edge is on one of the circles
  have hcross : ∀ {u : ℝ}, C₀ u ∈ ⋃ i, (b i).range →
      (IsNearArc L τ R' ρ u → ∀ᶠ v in 𝓝 u, C₀ v = P (nearTurn τ R' v)) ∧
      (¬IsNearArc L τ R' ρ u → ∀ᶠ v in 𝓝 u, C₀ v = S (farTurn L τ ρ v)) := fun {u} h => by
    have hκu : κ < r u := hbig ((hr₂p u).trans_le (hr₂ u)) (hC₀ u ▸ h)
    have hc₁ := (contDiff_rayRadius hz₁).continuous
    have hc₂ := (contDiff_rayRadius hz₂).continuous
    have hmax : ∀ᶠ v in 𝓝 u, r v = max (r₁ v) (r₂ v) :=
      (((hc₁.max hc₂).tendsto u).eventually (lt_mem_nhds (hκu.trans_le (hrle u)))).mono
        fun v hv => hreq v hv.le
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · filter_upwards [hmax, (isOpen_lt hc₂ hc₁).mem_nhds (lt_of_le_of_ne hh (hrne u hκu).symm)]
        with v h1 h2
      rw [hC₀, starPoint, h1, max_eq_left (le_of_lt h2), ← hPA]
      rfl
    · filter_upwards [hmax, (isOpen_lt hc₁ hc₂).mem_nhds (not_le.1 hh)] with v h1 h2
      rw [hC₀, starPoint, h1, max_eq_right (le_of_lt h2), ← hSB]
      rfl
  set C := C₀.reparam _ hshift with hCdef
  have hC : ∀ t ∈ Ioo (0 : ℝ) 1, C t = C₀ (periodShift ε t) ∧
      C.velocity t = C₀.velocity (periodShift ε t) := fun t ht => by
    obtain ⟨-, -, n, hn⟩ := periodShift_mem hε1 ht
    refine ⟨?_, ?_⟩
    · show C₀ (t + ε) = _
      rw [hn, apply_add_int]
    · rw [← SimpleClosedCurve.velocity_add_int C₀ (periodShift ε t) n, ← hn]
      show mfderiv 𝓘(ℝ) (𝓡 2) (fun s => C₀ (s + ε)) t (1 : ℝ) = _
      rw [show (fun s : ℝ => C₀ (s + ε)) = fun s => C₀ (1 * s + ε) from
        funext fun s => by rw [one_mul]]
      refine (C₀.mfderiv_affine_comp 1 ε t).trans ?_
      rw [one_smul, one_mul]
  refine ⟨C, fun t => IsNearArc L τ R' ρ (periodShift ε t),
    fun t => nearTurn τ R' (periodShift ε t), fun t => farTurn L τ ρ (periodShift ε t),
    farTurn L τ ρ ε, by rw [hCdef, SimpleClosedCurve.range_reparam], fun i => ?_, ?_, ?_, ?_,
    fun t ht t' ht' _ _ => slideAngles_order hτ hτR hτL hρ hhalf hε hεn ht ht'⟩
  · show C₀ (0 + ε) ∉ _
    rw [zero_add]
    exact hεb i
  · intro i t ht htb
    obtain ⟨hu, -, -⟩ := periodShift_mem hε1 ht
    obtain ⟨hCt, hv⟩ := hC t ht
    rw [hCt] at htb
    obtain ⟨h₁, h₂⟩ := hcross (mem_iUnion.2 ⟨i, htb⟩)
    obtain ⟨hA, hB⟩ := slideAngles_mem hτ hτR hτL hρ hhalf hε hεn hu
    rw [hCt, hv]
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · obtain ⟨hm, hd, W, hW, hWm⟩ := hA hh
      exact ⟨hm, (h₁ hh).self_of_nhds, exists_pos_smul_velocity (Filter.inter_mem (h₁ hh) hW)
        (fun v hv => hv.1) hd (hWm.mono inter_subset_right)⟩
    · obtain ⟨hm, hd, W, hW, hWm⟩ := hB hh
      exact ⟨hm, (h₂ hh).self_of_nhds, exists_pos_smul_velocity (Filter.inter_mem (h₂ hh) hW)
        (fun v hv => hv.1) hd (hWm.mono inter_subset_right)⟩
  · intro i v hv hvb
    rw [hP] at hvb
    set x := turnPolar (v, R') with hxdef
    have hxn : ‖x‖ = R' := by rw [hxdef, norm_turnPolar, abs_of_pos (hτ.trans hτR)]
    have hxc : ρ < ‖x - c₂‖ := by
      by_contra h
      exact hfree x (mem_ball_iff_norm.1 (hlens ⟨mem_closedBall_iff_norm.2 (not_lt.1 h),
        mem_closedBall_zero_iff.2 hxn.le⟩)).le i hvb
    obtain ⟨u₀, hu₀⟩ : x ∈ range (starPoint z r₁) := by
      rw [range_starPoint_rayRadius hz₁, h00, mem_sphere_zero_iff_norm]
      exact hxn
    have hper : Periodic (starPoint z r₁) 1 := fun t => by
      simp only [starPoint, hr₁def]
      rw [periodic_rayRadius t, turnPolar_add_one]
    set u := Int.fract u₀ with hudef
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg u₀, Int.fract_lt_one u₀⟩
    have hxu : starPoint z r₁ u = x := by
      have h := hper.sub_int_mul_eq (x := u₀) ⌊u₀⌋
      rw [mul_one] at h
      exact h.trans hu₀
    have hlt : r₂ u < r₁ u := by
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · exact hxc.not_gt (hxu ▸ (norm_add_turnPolar_sub_lt_iff hz₂ (hr₁p u).le).2 h)
      · exact hxc.ne' (by rw [← hxu, starPoint, h]; exact hR₂ u)
    have hκu : κ < r₁ u := hbig (hr₁p u) (hxu.symm ▸ mem_iUnion.2 ⟨i, hvb⟩)
    have hCu : C₀ u = P v := by
      rw [hC₀, hP, ← hxdef, ← hxu, starPoint, starPoint,
        hreq u (hκu.le.trans (le_max_left _ _)), max_eq_left hlt.le]
    have hεu : u ≠ ε := fun h => hεn (h ▸ hlt.le)
    obtain ⟨t, ht, htu⟩ := exists_periodShift_eq hε1 hu hεu
    refine ⟨t, ht, (show IsNearArc L τ R' ρ (periodShift ε t) by rw [htu]; exact hlt.le), ?_,
      ((hC t ht).1.trans (by rw [htu, hCu]))⟩
    show nearTurn τ R' (periodShift ε t) = v
    rw [htu, nearTurn, hxu, hxdef, planeAngle_turnPolar ⟨hv.1, hv.2.le⟩ (hτ.trans hτR)]
  · intro i w hw hwb
    rw [hS] at hwb
    set x := c₂ + turnPolar (w + 1 / 2, ρ) with hxdef
    have hxn : ‖x - c₂‖ = ρ := by
      rw [hxdef, add_sub_cancel_left, norm_turnPolar, abs_of_pos (by linarith)]
    have hx0 : R' < ‖x‖ := by
      by_contra h
      exact hfree x (mem_ball_iff_norm.1 (hlens ⟨mem_closedBall_iff_norm.2 hxn.le,
        mem_closedBall_zero_iff.2 (not_lt.1 h)⟩)).le i hwb
    obtain ⟨u₀, hu₀⟩ : x ∈ range (starPoint z r₂) := by
      rw [range_starPoint_rayRadius hz₂, mem_sphere_iff_norm]
      exact hxn
    have hper : Periodic (starPoint z r₂) 1 := fun t => by
      simp only [starPoint, hr₂def]
      rw [periodic_rayRadius t, turnPolar_add_one]
    set u := Int.fract u₀ with hudef
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg u₀, Int.fract_lt_one u₀⟩
    have hxu : starPoint z r₂ u = x := by
      have h := hper.sub_int_mul_eq (x := u₀) ⌊u₀⌋
      rw [mul_one] at h
      exact h.trans hu₀
    have hlt : r₁ u < r₂ u := by
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · have := (norm_add_turnPolar_sub_lt_iff hz₁ (hr₂p u).le).2 h
        rw [h00, sub_zero, ← starPoint, hxu] at this
        exact hx0.not_gt this
      · exact hx0.ne' (by rw [← hxu, starPoint, h]; exact hR₁ u)
    have hκu : κ < r₂ u := hbig (hr₂p u) (hxu.symm ▸ mem_iUnion.2 ⟨i, hwb⟩)
    have hCu : C₀ u = S w := by
      rw [hC₀, hS, ← hxdef, ← hxu, starPoint, starPoint,
        hreq u (hκu.le.trans (le_max_right _ _)), max_eq_right hlt.le]
    have hne : u ≠ ε := fun h => hεb i (by rw [← h, hCu, hS]; exact hwb)
    obtain ⟨t, ht, htu⟩ := exists_periodShift_eq hε1 hu hne
    refine ⟨t, ht, (show ¬IsNearArc L τ R' ρ (periodShift ε t) by rw [htu]; exact not_le.2 hlt), ?_,
      ((hC t ht).1.trans (by rw [htu, hCu]))⟩
    show farTurn L τ ρ (periodShift ε t) = w
    rw [htu, farTurn, hxu, hxdef, turnPolar_add_half, sub_add_cancel_left, neg_neg,
      planeAngle_turnPolar ⟨hw.1, hw.2.le⟩ (by linarith)]

end Canon.CodeValue

end
