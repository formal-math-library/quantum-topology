import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeSet
import Canon.TangleGeneral.Free.Proofs.Adjoints.MemberIntervals
import Canon.TangleGeneral.Free.Proofs.Adjoints.Squeeze

/-!
# Members on wide grids

A member with at most two intervals in each direction is joined to one over the unit cube whose
outer intervals contain bands wider than a third: an affine change of the times carries its box to
the cube, the intervals shrink, and a diagonal change of the times stretches the two bands.

## Main definitions

* `TangleGeneral.Free.wideTime`: an increasing change of a time, contracting at both ends.
* `TangleGeneral.Free.wideSlope`: its derivative in the time.

## Main results

* `TangleGeneral.Free.exists_isWideMember`: **every member is joined to a wide one.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel union_subset_timesInside)
open scoped unitInterval ContDiff

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K}

/-- A member is joined to one over the unit cube by an affine change of the times. -/
theorem exists_unitBox (hμ : IsMember μ) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      ∀ i, τ.base.lo i 0 = 0 ∧ τ.base.hi i (Fin.last _) = 1 := by
  have hold := intervals_of_isMember hμ
  let c : Fin (k + n) → ℝ := fun i ↦ (μ.base.hi i (Fin.last _) - μ.base.lo i 0)⁻¹
  have hc : ∀ i, 0 < c i := fun i ↦ inv_pos.2 (sub_pos.2
    (((hold i).2.2 0).trans_le ((hold i).2.1 (Fin.le_last _))))
  let a : C(I, Fin (k + n) → ℝ) := ⟨fun u i ↦ 1 + u * (c i - 1), by fun_prop⟩
  let b : C(I, Fin (k + n) → ℝ) := ⟨fun u i ↦ -(u * (c i * μ.base.lo i 0)), by fun_prop⟩
  have hv := (isTangFamily_const (P := I) hμ).affineTime a b fun u i ↦ by
    show 0 < 1 + (u : ℝ) * (c i - 1)
    rcases u.2.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [u.2.2, mul_pos h (hc i)]
  have h₀ : μ.affineTime (a 0) (b 0) = μ := by
    rw [show a 0 = 1 from funext fun i ↦ by simp [a],
      show b 0 = 0 from funext fun i ↦ by simp [b]]
    exact μ.affineTime_one
  obtain ⟨hτ, h⟩ := exists_π₀_mk_eq_of_family hv hμ h₀
  refine ⟨_, hτ, h, fun i ↦ ⟨?_, ?_⟩⟩
  · show (1 + ((1 : I) : ℝ) * (c i - 1)) * μ.base.lo i 0 +
      -(((1 : I) : ℝ) * (c i * μ.base.lo i 0)) = 0
    simp
  · show (1 + ((1 : I) : ℝ) * (c i - 1)) * μ.base.hi i (Fin.last _) +
      -(((1 : I) : ℝ) * (c i * μ.base.lo i 0)) = 1
    have hne : μ.base.hi i (Fin.last _) - μ.base.lo i 0 ≠ 0 := fun h' ↦ by
      simpa [c, h'] using (hc i).ne'
    simp only [Icc.coe_one, one_mul, c]
    field_simp
    ring

/-! ### Stretching the bands -/

/-- A change of a time which is the multiplication by `c` near `0` and mirrors this near `1`. -/
def wideTime (c t : ℝ) : ℝ := c * t + (1 - c) * Real.smoothTransition (5 * t - 2)

/-- At the factor one a time is kept. -/
theorem wideTime_one (t : ℝ) : wideTime 1 t = t := by simp [wideTime]

/-- Up to `2 / 5` a time is multiplied. -/
theorem wideTime_of_le {c t : ℝ} (h : t ≤ 2 / 5) : wideTime c t = c * t := by
  simp [wideTime, Real.smoothTransition.zero_of_nonpos (show 5 * t - 2 ≤ 0 by linarith)]

/-- From `3 / 5` on the distance to `1` is multiplied. -/
theorem wideTime_of_ge {c t : ℝ} (h : 3 / 5 ≤ t) : wideTime c t = 1 - c * (1 - t) := by
  rw [wideTime, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 * t - 2 by linarith)]
  ring

/-- The unit interval goes into itself. -/
theorem wideTime_mem_Ioo {c t : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    wideTime c t ∈ Ioo (0 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg (5 * t - 2)
  have h₁ := Real.smoothTransition.le_one (5 * t - 2)
  unfold wideTime
  constructor
  · nlinarith [mul_pos hc.1 ht.1, mul_nonneg (sub_nonneg.2 hc.2) h₀]
  · nlinarith [mul_lt_mul_of_pos_left ht.2 hc.1, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hc.2)]

/-- The change is smooth in the factor and the time. -/
theorem contDiff_wideTime : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ wideTime x.1 x.2 :=
  (contDiff_fst.mul contDiff_snd).add ((contDiff_const.sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))

/-- The slope of the change of a time. -/
def wideSlope (c t : ℝ) : ℝ := c + (1 - c) * (deriv Real.smoothTransition (5 * t - 2) * 5)

/-- The derivative of the change in the time. -/
theorem hasDerivAt_wideTime (c t : ℝ) : HasDerivAt (wideTime c) (wideSlope c t) t := by
  have h : HasDerivAt (fun t : ℝ ↦ 5 * t - 2) 5 t := by
    simpa using ((hasDerivAt_id t).const_mul (5 : ℝ)).sub_const 2
  have h' := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (5 * t - 2)).hasDerivAt.comp t h).const_mul (1 - c)
  exact (((hasDerivAt_id t).const_mul c).add h').congr_deriv (by rw [wideSlope]; ring)

/-- The derivative of the change is positive. -/
theorem wideSlope_pos {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (t : ℝ) : 0 < wideSlope c t :=
  add_pos_of_pos_of_nonneg hc.1 (mul_nonneg (sub_nonneg.2 hc.2)
    (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

/-- A diagonal change of the times by `wideTime`, with vectors rescaled by the slopes, pulls a
member back as soon as it carries the new intervals into the old ones. -/
theorem isMemberChange_wideTime (hμ : IsMember μ) (J : ParamGrid K I)
    {f : I → Fin (k + n) → ℝ} (hfc : Continuous f) (hf : ∀ u i, f u i ∈ Ioc (0 : ℝ) 1)
    (hbox : ∀ x ∈ J.box, ∀ i, wideTime (f x.2 i) (x.1 i) ∈
      Ioo (μ.base.lo i 0) (μ.base.hi i (Fin.last _)))
    (hmap : ∀ x ∈ J.box, ∀ i j, x.1 i ∈ Icc (J.lo i j x.2) (J.hi i j x.2) →
      wideTime (f x.2 i) (x.1 i) ∈ Icc (μ.base.lo i j) (μ.base.hi i j)) :
    IsMemberChange (fun _ : I ↦ μ) J
      (fun (x : (Fin (k + n) → ℝ) × I) i ↦ wideTime (f x.2 i) (x.1 i)) fun x _ τ ↦
      scaleEuclid (scaleFactors (fun i ↦ (wideSlope (f x.2 i) (x.1 i))⁻¹) τ) := by
  let d : (Fin (k + n) → ℝ) × I → Fin (k + n) → ℝ := fun x i ↦ wideSlope (f x.2 i) (x.1 i)
  have hd : ∀ x i, 0 < d x i := fun x i ↦ wideSlope_pos (hf x.2 i) _
  have hdc : Continuous d := by
    refine continuous_pi fun i ↦ ((continuous_apply i).comp (hfc.comp continuous_snd)).add
      ((continuous_const.sub ((continuous_apply i).comp (hfc.comp continuous_snd))).mul
        ((((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
          ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).sub
            continuous_const)).mul continuous_const))
  have hdiag : ∀ x (u : Fin (k + n) → ℝ),
      fibreDeriv (fun (y : (Fin (k + n) → ℝ) × I) i ↦ wideTime (f y.2 i) (y.1 i)) x u =
        fun i ↦ d x i * u i := fun x u ↦ by
    have h : HasFDerivAt (fun e : Fin (k + n) → ℝ ↦ fun i ↦ wideTime (f x.2 i) (e i))
        (ContinuousLinearMap.pi fun i ↦ d x i • ContinuousLinearMap.proj i) x.1 :=
      hasFDerivAt_pi.2 fun i ↦
        (hasDerivAt_wideTime (f x.2 i) (x.1 i)).comp_hasFDerivAt
          (f := fun e : Fin (k + n) → ℝ ↦ e i) x.1 (hasFDerivAt_apply (𝕜 := ℝ) i x.1)
    rw [fibreDeriv, h.fderiv]
    funext i
    simp
  have hne : ∀ x τ i, scaleFactors (fun i ↦ (d x i)⁻¹) τ i ≠ 0 := fun x τ i ↦
    scaleFactors_ne_zero (fun i ↦ inv_pos.2 (hd x i)) τ i
  refine
    { smooth := IsSmoothAlongFibres.of_contDiff_param
        (g := fun y : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) ↦ fun i ↦
          wideTime (y.2 i) (y.1 i)) ?_ hfc univ
      mapsTo := hbox
      transverse := fun p _ w ↦ ⟨0, fun i ↦ w i / d p.1 i, by simp, ?_⟩
      submersive := fun p hp i j hij w ↦ ?_
      injective := fun p _ τ ↦ (injective_iff_map_eq_zero _).2
        fun v hv ↦ eq_zero_of_scaleEuclid_eq_zero (hne p.1 τ) hv
      turn_one := fun p _ ↦ ?_
      turn_zero := fun p _ u ↦ ?_
      continuousOn := ?_ }
  · exact contDiff_pi.2 fun i ↦ contDiff_wideTime.comp
      (((contDiff_apply ℝ ℝ i).comp contDiff_snd).prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst))
  · rw [zero_add, hdiag]
    exact funext fun i ↦ mul_div_cancel₀ _ (hd p.1 i).ne'
  · obtain ⟨hx, z, hz, hzp⟩ := hp
    obtain ⟨v, hv, hvw⟩ := surjects_of_label hμ hz (surjectsOntoTimesFrom_of_mem_Icc hμ
      (hμ.mem_union (s := default) hz) (hmap _ hx i j hij)) fun m ↦ d p.1 m * w m
    refine ⟨fun m ↦ v m / d p.1 m, ?_, fun m hm ↦ ?_⟩
    · rw [hdiag, show (fun m ↦ d p.1 m * (v m / d p.1 m)) = v from
        funext fun m ↦ mul_div_cancel₀ _ (hd p.1 m).ne', ← hzp]
      exact hv
    · show v m / d p.1 m = w m
      rw [hvw m hm, mul_div_cancel_left₀ _ (hd p.1 m).ne']
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    have e : scaleFactors (fun i ↦ (d p.1 i)⁻¹) 1 = 1 := funext fun i ↦ by simp [scaleFactors]
    show scaleEuclid (scaleFactors _ 1) v = v
    rw [e, scaleEuclid_one]
  · have e : ∀ u : Fin (k + n) → ℝ, scaleEuclid (scaleFactors (fun i ↦ (d p.1 i)⁻¹) 0)
        (timeVector (k + n) fun i ↦ d p.1 i * u i) = timeVector (k + n) u := fun u ↦ by
      ext (m | m)
      · exact m.elim0
      · show scaleFactors _ 0 m * (d p.1 m * u m) = u m
        simp [scaleFactors, (hd p.1 m).ne']
    rw [hdiag]
    refine ⟨fun h ↦ ⟨_, h, e u⟩, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
    have hw' : w = timeVector (k + n) fun i ↦ d p.1 i * u i := sub_eq_zero.1
      (eq_zero_of_scaleEuclid_eq_zero (hne p.1 0) (by rw [map_sub, e]; exact sub_eq_zero.2 hwu))
    exact hw' ▸ hw
  · refine (continuous_scaleEuclid.comp (continuous_pi fun i ↦ ?_)).continuousOn
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (((continuous_apply i).comp (hdc.comp (continuous_fst.comp continuous_fst))).inv₀
        fun q ↦ (hd q.1.1 i).ne')).add (continuous_subtype_val.comp continuous_snd)

/-- A member over the unit cube with inner ends in the outer fifths is joined to a wide one. -/
theorem exists_stretched (hK : ∀ i, K i ≤ 1) (hμ : IsMember μ)
    (hbox : ∀ i, μ.base.lo i 0 = 0 ∧ μ.base.hi i (Fin.last _) = 1)
    (hin : ∀ i, K i ≠ 0 → μ.base.hi i 0 ≤ 2 / 5 ∧ 3 / 5 ≤ μ.base.lo i (Fin.last _)) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧ IsWideMember (2 / 5) τ := by
  have hold := intervals_of_isMember hμ
  have hj : ∀ i (j : Fin (K i + 1)), j = 0 ∨ j = Fin.last _ := fun i j ↦ by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by simp only [Fin.val_last]; have := hK i; omega))
  have hpos : ∀ i, 0 < μ.base.hi i 0 ∧ 0 < 1 - μ.base.lo i (Fin.last _) := fun i ↦
    ⟨(hbox i).1 ▸ (hold i).2.2 0, sub_pos.2 ((hbox i).2 ▸ (hold i).2.2 _)⟩
  let c : Fin (k + n) → ℝ := fun i ↦
    min 1 (min (μ.base.hi i 0 / (2 / 5)) ((1 - μ.base.lo i (Fin.last _)) / (2 / 5)))
  let f : I → Fin (k + n) → ℝ := fun u i ↦ 1 + u * (c i - 1)
  have hfc : Continuous f := by fun_prop
  have hf : ∀ u i, f u i ∈ Ioc (0 : ℝ) 1 := fun u i ↦ by
    have h₁ : c i ≤ 1 := min_le_left _ _
    have h₀ : 0 < c i := lt_min one_pos
      (lt_min (div_pos (hpos i).1 (by norm_num)) (div_pos (hpos i).2 (by norm_num)))
    constructor
    · show (0 : ℝ) < 1 + u * (c i - 1)
      rcases u.2.1.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [u.2.2, mul_pos h h₀]
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos u.2.1 (sub_nonpos.2 h₁))
  let J : ParamGrid K I :=
    { lo := fun i j ↦ ⟨fun u ↦ if j = 0 then 0 else 1 - min ((1 - μ.base.lo i j) / f u i) (2 / 5),
        by
          split_ifs
          · exact continuous_const
          · exact continuous_const.sub ((continuous_const.div ((continuous_apply i).comp hfc)
              fun u ↦ (hf u i).1.ne').min continuous_const)⟩
      hi := fun i j ↦ ⟨fun u ↦ if j = Fin.last _ then 1 else min (μ.base.hi i j / f u i) (2 / 5),
        by
          split_ifs
          · exact continuous_const
          · exact (continuous_const.div ((continuous_apply i).comp hfc)
              fun u ↦ (hf u i).1.ne').min continuous_const⟩
      lo_lt_hi := fun i j u ↦ by
        show (if j = 0 then _ else _ : ℝ) < if j = Fin.last _ then _ else _
        have hm : ∀ {x : ℝ}, 0 < x → 0 < min (x / f u i) (2 / 5) := fun hx ↦
          lt_min (div_pos hx (hf u i).1) (by norm_num)
        split_ifs with h₀ h₁ h₁
        · norm_num
        · exact h₀ ▸ hm (hpos i).1
        · exact h₁ ▸ sub_lt_self 1 (hm (hpos i).2)
        · exact absurd (hj i j) (not_or.2 ⟨h₀, h₁⟩)
      monotone_lo := fun i u a b hab ↦ by
        show (if a = 0 then _ else _ : ℝ) ≤ if b = 0 then _ else _
        split_ifs with ha hb hb
        · exact le_rfl
        · linarith [min_le_right ((1 - μ.base.lo i b) / f u i) (2 / 5)]
        · exact absurd (le_antisymm (hab.trans_eq hb) (Fin.zero_le _)) ha
        · rw [(hj i a).resolve_left ha, (hj i b).resolve_left hb]
      monotone_hi := fun i u a b hab ↦ by
        show (if a = Fin.last _ then _ else _ : ℝ) ≤ if b = Fin.last _ then _ else _
        split_ifs with ha hb hb
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (ha.ge.trans hab)) hb
        · linarith [min_le_right (μ.base.hi i a / f u i) (2 / 5)]
        · rw [(hj i a).resolve_right ha, (hj i b).resolve_right hb] }
  have hJ : ∀ u i, J.lo i 0 u = 0 ∧ J.hi i (Fin.last _) u = 1 := fun u i ↦ by
    constructor <;> simp [J]
  let F : (Fin (k + n) → ℝ) × I → Fin (k + n) → ℝ := fun x i ↦ wideTime (f x.2 i) (x.1 i)
  let L : (Fin (k + n) → ℝ) × I → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
    fun x _ τ ↦ scaleEuclid (scaleFactors (fun i ↦ (wideSlope (f x.2 i) (x.1 i))⁻¹) τ)
  have hbox' : ∀ x ∈ J.box, ∀ i, x.1 i ∈ Ioo (0 : ℝ) 1 := fun x hx i ↦ by
    have h := hx i
    rw [(hJ x.2 i).1, (hJ x.2 i).2] at h
    exact h
  have hmap : ∀ x ∈ J.box, ∀ i j, x.1 i ∈ Icc (J.lo i j x.2) (J.hi i j x.2) →
      F x i ∈ Icc (μ.base.lo i j) (μ.base.hi i j) := fun x hx i j h ↦ by
    obtain ⟨h₀, h₁⟩ := h
    obtain ⟨hF₀, hF₁⟩ := wideTime_mem_Ioo (hf x.2 i) (hbox' x hx i)
    change x.1 i ≤ (if j = Fin.last _ then _ else _ : ℝ) at h₁
    change (if j = 0 then _ else _ : ℝ) ≤ x.1 i at h₀
    constructor
    · by_cases hz : j = 0
      · rw [hz, (hbox i).1]
        exact hF₀.le
      · rw [if_neg hz] at h₀
        have hm := min_le_left ((1 - μ.base.lo i j) / f x.2 i) (2 / 5)
        have hm' := min_le_right ((1 - μ.base.lo i j) / f x.2 i) (2 / 5)
        have h3 : (1 - x.1 i) * f x.2 i ≤ 1 - μ.base.lo i j :=
          (le_div_iff₀ (hf x.2 i).1).1 (by linarith)
        show μ.base.lo i j ≤ wideTime (f x.2 i) (x.1 i)
        rw [wideTime_of_ge (by linarith)]
        linarith
    · by_cases hz : j = Fin.last _
      · rw [hz, (hbox i).2]
        exact hF₁.le
      · rw [if_neg hz] at h₁
        show wideTime (f x.2 i) (x.1 i) ≤ μ.base.hi i j
        rw [wideTime_of_le (h₁.trans (min_le_right _ _)), mul_comm]
        exact (le_div_iff₀ (hf x.2 i).1).1 (h₁.trans (min_le_left _ _))
  have hchange : IsMemberChange (fun _ : I ↦ μ) J F L :=
    isMemberChange_wideTime hμ J hfc hf
      (fun x hx i ↦ (hbox i).1.symm ▸ (hbox i).2.symm ▸ wideTime_mem_Ioo (hf x.2 i) (hbox' x hx i))
      hmap
  have hv := isTangFamily_changeMember (isTangFamily_const hμ) hchange
  have hzero : changeMember (J.lo · · (0 : I)) (J.hi · · (0 : I)) (fun t ↦ F (t, 0))
      (fun t ↦ L (t, 0)) μ = μ := by
    have hf₀ : ∀ i, f 0 i = 1 := fun i ↦ by simp [f]
    have hlo : (fun i j ↦ J.lo i j (0 : I)) = μ.base.lo := funext fun i ↦ funext fun j ↦ by
      show (if j = 0 then 0 else 1 - min ((1 - μ.base.lo i j) / f 0 i) (2 / 5)) = _
      split_ifs with hz
      · rw [hz, (hbox i).1]
      · obtain rfl := (hj i j).resolve_left hz
        have := (hin i fun e ↦ hz (Fin.ext (by simp [e]))).2
        rw [hf₀, div_one, min_eq_left (by linarith)]
        ring
    have hhi : (fun i j ↦ J.hi i j (0 : I)) = μ.base.hi := funext fun i ↦ funext fun j ↦ by
      show (if j = Fin.last _ then 1 else min (μ.base.hi i j / f 0 i) (2 / 5)) = _
      split_ifs with hz
      · rw [hz, (hbox i).2]
      · obtain rfl := (hj i j).resolve_right hz
        rw [hf₀, div_one, min_eq_left (hin i fun e ↦ hz (Fin.ext (by simp [e]))).1]
    have hF : (fun t ↦ F (t, 0)) = id := funext fun t ↦ funext fun i ↦ by
      simp [F, hf₀, wideTime_one]
    have hu : μ.base.union ⊆ timesInside μ.base.lo μ.base.hi :=
      union_subset_timesInside hμ.isMemberFamily default
    rw [hlo, hhi, hF]
    refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨hu (mem_iUnion_of_mem β h), h⟩⟩)) (funext fun e ↦ ?_)
    by_cases he : e ∈ timesInside μ.base.lo μ.base.hi
    · have hid : ∀ (P : Plane k n) τ, L (e.2, 0) P τ = ContinuousLinearMap.id ℝ _ := fun P τ ↦
        ContinuousLinearMap.ext fun v ↦ by
          have e' : scaleFactors (fun i ↦ (wideSlope (f 0 i) (e.2 i))⁻¹) τ = 1 := funext fun i ↦ by
            simp [scaleFactors, wideSlope, hf₀]
          show scaleEuclid (scaleFactors _ τ) v = v
          rw [e', scaleEuclid_one]
      simp only [changeMember, if_pos he]
      rw [show turnLabel (π := π) (L (e.2, 0)) = id from
        funext fun z ↦ turnLabel_of_fixed fun τ ↦ hid (z.1.2 0) τ, Option.map_id, id_eq]
      rfl
    · simp only [changeMember, if_neg he]
      exact (hμ.label_eq_none default e fun h ↦ he (hu h)).symm
  obtain ⟨hτ, h⟩ := exists_π₀_mk_eq_of_family hv hμ hzero
  refine ⟨_, hτ, h, fun i ↦ (hJ 1 i).1, fun i ↦ (hJ 1 i).2, fun i ↦ ?_, fun i ↦ ?_⟩
  · show (2 / 5 : ℝ) ≤ if (0 : Fin (K i + 1)) = Fin.last _ then _ else _
    split_ifs
    · norm_num
    · refine le_min ((le_div_iff₀ (hf 1 i).1).2 ?_) le_rfl
      have h1 : f 1 i ≤ μ.base.hi i 0 / (2 / 5) := by
        simp [f, c]
      rw [mul_comm]
      exact (le_div_iff₀ (by norm_num)).1 h1
  · show (if Fin.last (K i) = 0 then (0 : ℝ) else _) ≤ 1 - 2 / 5
    split_ifs
    · norm_num
    · refine sub_le_sub_left (le_min ((le_div_iff₀ (hf 1 i).1).2 ?_) le_rfl) 1
      have h1 : f 1 i ≤ (1 - μ.base.lo i (Fin.last _)) / (2 / 5) := by
        simp [f, c]
      rw [mul_comm]
      exact (le_div_iff₀ (by norm_num)).1 h1

/-- **A member with at most two intervals in each direction is joined to a wide one.** -/
theorem exists_isWideMember (hK : ∀ i, K i ≤ 1) (hμ : IsMember μ) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      ∃ q, 1 / 3 < q ∧ q ≤ 1 / 2 ∧ IsWideMember q τ := by
  obtain ⟨μ₁, hμ₁, h₁, hbox⟩ := exists_unitBox hμ
  have hold := intervals_of_isMember hμ₁
  refine Exists.elim (exists_setIntervals hμ₁
    (lo := fun i j ↦ if j = 0 then 0 else max (μ₁.base.lo i j) (3 / 5))
    (hi := fun i j ↦ if j = Fin.last _ then 1 else min (μ₁.base.hi i j) (2 / 5))
    ?_ ?_ ?_ ?_ ?_) fun hμ₂ h₂ ↦ ?_
  rotate_left 5
  · obtain ⟨τ, hτ, h₃, hw⟩ := exists_stretched hK hμ₂ (fun i ↦ by constructor <;> simp)
      fun i hi ↦ by
        have hne : (0 : Fin (K i + 1)) ≠ Fin.last _ := fun e ↦
          hi (by simpa using (congrArg Fin.val e).symm)
        exact ⟨(if_neg hne).trans_le (min_le_right _ _),
          (le_max_right _ _).trans_eq (if_neg hne.symm).symm⟩
    exact ⟨τ, hτ, h₃.trans (h₂.trans h₁), 2 / 5, by norm_num, by norm_num, hw⟩
  · intro i a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · linarith [le_max_right (μ₁.base.lo i b) (3 / 5)]
    · exact absurd (le_antisymm (hab.trans_eq hb) (Fin.zero_le _)) ha
    · exact max_le_max ((hold i).1 hab) le_rfl
  · intro i a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last _) (ha.ge.trans hab)) hb
    · linarith [min_le_right (μ₁.base.hi i a) (2 / 5)]
    · exact min_le_min ((hold i).2.1 hab) le_rfl
  · intro i j
    have hpos : ∀ j, μ₁.base.lo i j < 1 ∧ 0 < μ₁.base.hi i j := fun j ↦
      ⟨((hold i).2.2 j).trans_le (((hold i).2.1 (Fin.le_last j)).trans_eq (hbox i).2),
        ((hbox i).1.ge.trans ((hold i).1 (Fin.zero_le j))).trans_lt ((hold i).2.2 j)⟩
    split_ifs with hz hl hl
    · norm_num
    · exact lt_min (hpos j).2 (by norm_num)
    · exact max_lt (hpos j).1 (by norm_num)
    · exact absurd (Fin.ext (by
        have := hK i
        have : (j : ℕ) ≠ 0 := fun e ↦ hz (Fin.ext e)
        simp only [Fin.val_last]
        omega)) hl
  · intro i j
    constructor
    · split_ifs with hz
      · exact hz ▸ (hbox i).1.le
      · exact le_max_left _ _
    · split_ifs with hl
      · exact hl ▸ (hbox i).2.ge
      · exact min_le_left _ _
  · intro i
    simp [hbox i]

end TangleGeneral.Free
