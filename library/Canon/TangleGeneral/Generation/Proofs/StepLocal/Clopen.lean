import Canon.TangleGeneral.Generation.Proofs.StepLocal.LocalExtremum
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberCurve
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberMiddle

/-!
# One extremum is a clopen condition along families

In a model with stable extrema let a family of members of any positive dimension be given over any
space of parameters.  The parameters whose members have one extremum of a sign form a closed set, as
two horizontal points, or an extremum and a point beyond it, stay near by.  They form an open set,
as the points between the outer intervals are compact over the parameters and each point of a
member has one between them at the height between them nearest to its own.

## Main results

* `TangleGeneral.Excision.CutModel.HasStableExtrema.exists_isOpen_extremum`: the extremum of the
  members near a horizontal point.
* `TangleGeneral.Excision.CutModel.HasStableExtrema.isClopen_hasOneExtremum`.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel.HasStableExtrema

open TangleGeneral.Generation

variable {n k : ℕ} [NeZero n] {M : CutModel n (k + 1)} {K : Fin (k + 1) → ℕ} {P : Type}
  [TopologicalSpace P]
  {v : P → M.Member K}

/-- Near a horizontal point the members have one horizontal point in an open set, a strict
extremum of one sign there, and it tends to the point. -/
theorem exists_isOpen_extremum (hM : M.HasStableExtrema) (hv : M.IsFamily v) {x : P}
    {z : Canon.Bordism.Ambient (k + 1)} (hz : IsHorizontalIn (M.base (v x)) z) :
    ∃ (ε' : ℝ) (U : Set (Canon.Bordism.Ambient (k + 1))), IsOpen U ∧ z ∈ U ∧
      (∀ᶠ q in 𝓝 x, ∃ c ∈ U, IsHorizontalIn (M.base (v q)) c ∧
        (∀ ε : ℝ, ε = 1 ∨ ε = -1 → (IsExtremumIn ε (M.base (v q)) c ↔ ε = ε')) ∧
        ∀ y ∈ U, y ∈ (M.base (v q)).part 0 →
          (IsHorizontalIn (M.base (v q)) y → y = c) ∧ ε' * timeHeight c ≤ ε' * timeHeight y) ∧
      ∀ V ∈ 𝓝 z, ∀ᶠ q in 𝓝 x, ∃ c ∈ V ∩ U, IsHorizontalIn (M.base (v q)) c := by
  obtain ⟨ε', hε', U, hU, hev, hV⟩ := hM hv x z hz
  have hi : interior U ∈ 𝓝 z := interior_mem_nhds.2 hU
  refine ⟨ε', interior U, isOpen_interior, mem_of_mem_nhds hi, ?_,
    fun V hV' ↦ hV _ (inter_mem hV' hi)⟩
  filter_upwards [hev, hV _ hi] with q hq hq'
  obtain ⟨c, -, hc, hcU⟩ := hq
  obtain ⟨c', hc', hc'h⟩ := hq'
  obtain rfl : c' = c := by_contra fun h ↦ (hcU c' (interior_subset hc') hc'h.1 h).1 hc'h
  refine ⟨c', hc', hc, fun ε hε ↦ isExtremumIn_iff_eq (M.isMemberFamily hv) hε hε' hc
    (isOpen_interior.mem_nhds hc') fun y hy hyM hyc ↦ (hcU y (interior_subset hy) hyM hyc).2,
    fun y hy hyM ↦ ?_⟩
  rcases eq_or_ne y c' with rfl | hyc
  · exact ⟨fun _ ↦ rfl, le_rfl⟩
  · have h := hcU y (interior_subset hy) hyM hyc
    exact ⟨fun hh ↦ absurd hh h.1, h.2.le⟩

/-- Near an extremum of sign `ε` the members have one of this sign. -/
theorem eventually_exists_isExtremumIn (hM : M.HasStableExtrema) (hv : M.IsFamily v) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {x : P} {z : Canon.Bordism.Ambient (k + 1)}
    (hz : IsExtremumIn ε (M.base (v x)) z) {V : Set (Canon.Bordism.Ambient (k + 1))}
    (hV : V ∈ 𝓝 z) : ∀ᶠ q in 𝓝 x, ∃ c ∈ V, IsExtremumIn ε (M.base (v q)) c := by
  obtain ⟨ε', U, -, hzU, hev, hconv⟩ := hM.exists_isOpen_extremum hv hz.1
  obtain ⟨c, -, -, hc, huniq⟩ := hev.self_of_nhds
  obtain rfl : z = c := (huniq z hzU hz.1.1).1 hz.1
  obtain rfl : ε = ε' := (hc ε hε).1 hz
  filter_upwards [hev, hconv V hV] with q ⟨c, _, _, hc, huniq⟩ ⟨c', hc', hc'h⟩
  obtain rfl : c' = c := (huniq c' hc'.2 hc'h.1).1 hc'h
  exact ⟨c', hc'.1, (hc ε hε).2 rfl⟩

/-- The parameters whose members have one extremum of sign `ε` form a closed set. -/
theorem isClosed_hasOneExtremum (hM : M.HasStableExtrema) (hv : M.IsFamily v) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : IsClosed {q | HasOneExtremum ε (M.base (v q))} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  obtain ⟨z, hx⟩ := not_forall.1 (show ¬ HasOneExtremum ε (M.base (v x)) from hx)
  obtain ⟨hz, hx⟩ := Classical.not_imp.1 hx
  obtain ⟨e, hx⟩ := not_forall.1 hx
  obtain ⟨he, hx⟩ := Classical.not_imp.1 hx
  by_cases h : IsHorizontalIn (M.base (v x)) e → e = z
  · have hlt : ε * timeHeight e < ε * timeHeight z := not_le.1 fun h' ↦ hx ⟨h, h'⟩
    obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
    have hf : Continuous fun y : Canon.Bordism.Ambient (k + 1) ↦ ε * timeHeight y :=
      continuous_const.mul ((continuous_apply _).comp continuous_snd)
    filter_upwards [hM.eventually_exists_isExtremumIn hv hε hz
        (hf.continuousAt.eventually (lt_mem_nhds hm₂)),
      eventually_exists_mem_part (M.isMemberFamily hv) he
        (hf.continuousAt.eventually (gt_mem_nhds hm₁))] with q ⟨c, hcm, hc⟩ ⟨y, hym, hy⟩ hq
    have h₁ : m < ε * timeHeight c := hcm
    have h₂ : ε * timeHeight y < m := hym
    linarith [(hq c hc y hy).2]
  · obtain ⟨heh, hne⟩ := Classical.not_imp.1 h
    obtain ⟨V, W, hV, hW, hzV, heW, hVW⟩ := t2_separation (Ne.symm hne)
    obtain ⟨-, U, -, -, -, hconv⟩ := hM.exists_isOpen_extremum hv heh
    filter_upwards [hM.eventually_exists_isExtremumIn hv hε hz (hV.mem_nhds hzV),
      hconv W (hW.mem_nhds heW)] with q ⟨c, hcV, hc⟩ ⟨d, hdW, hd⟩ hq
    exact disjoint_left.1 hVW hcV ((hq c hc d hd.1).1 hd ▸ hdW.1)

/-- The parameters whose members have one extremum of sign `ε` form an open set. -/
theorem isOpen_hasOneExtremum (hM : M.HasStableExtrema) (hv : M.IsFamily v) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : IsOpen {q | HasOneExtremum ε (M.base (v q))} := by
  have hf : IsMemberFamily n fun q ↦ M.base (v q) := M.isMemberFamily hv
  refine isOpen_iff_mem_nhds.2 fun x (hx : HasOneExtremum ε (M.base (v x))) ↦ ?_
  have hmid : ∀ {q y}, IsHorizontalIn (M.base (v q)) y → y.2 ∈ middleTimes (M.base (v q)) :=
    fun h i ↦ Ioo_subset_Icc_self (h.mem_Ioo (v := fun q ↦ M.base (v q)) hf i)
  by_cases hex : ∃ z, IsExtremumIn ε (M.base (v x)) z
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨ε', U, hUo, hzU, hev, hconv⟩ := hM.exists_isOpen_extremum hv hz.1
    obtain ⟨c₀, -, -, hc₀, hu₀⟩ := hev.self_of_nhds
    obtain rfl : z = c₀ := (hu₀ z hzU hz.1.1).1 hz.1
    obtain rfl : ε = ε' := (hc₀ ε hε).1 hz
    -- between the intervals the horizontal point in `U` is alone and least
    have key : ∀ e ∈ (M.base (v x)).part 0, e.2 ∈ middleTimes (M.base (v x)) →
        ∀ᶠ p in 𝓝 (e, x), p.1 ∈ (M.base (v p.2)).part 0 →
          (IsHorizontalIn (M.base (v p.2)) p.1 → p.1 ∈ U) ∧ ∀ c ∈ U,
            IsHorizontalIn (M.base (v p.2)) c → ε * timeHeight c ≤ ε * timeHeight p.1 := by
      intro e he _
      rcases eq_or_ne e z with rfl | hne
      · filter_upwards [continuous_fst.continuousAt.eventually (hUo.mem_nhds hzU),
          continuous_snd.continuousAt.eventually hev] with p hp ⟨c, _, _, _, hu⟩ hpM
        refine ⟨fun _ ↦ hp, fun c' hc' hc'h ↦ ?_⟩
        rw [(hu c' hc' hc'h.1).1 hc'h]
        exact (hu p.1 hp hpM).2
      · have hlt : ε * timeHeight z < ε * timeHeight e :=
          HasOneExtremum.lt_of_ne (v := fun q ↦ M.base (v q)) hf
            (by rcases hε with rfl | rfl <;> norm_num) hx hz he hne
        obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
        have hg : Continuous fun y : Canon.Bordism.Ambient (k + 1) ↦ ε * timeHeight y :=
          continuous_const.mul ((continuous_apply _).comp continuous_snd)
        filter_upwards [eventually_not_isHorizontalIn (v := fun q ↦ M.base (v q)) hf he
            fun h ↦ hne ((hx z hz e he).1 h),
          (hg.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hm₂),
          continuous_snd.continuousAt.eventually hev,
          continuous_snd.continuousAt.eventually
            (hconv _ (hg.continuousAt.eventually (gt_mem_nhds hm₁)))]
          with p hp hpm ⟨c, _, _, _, hu⟩ ⟨d, hd, hdh⟩ hpM
        refine ⟨fun h ↦ absurd h hp, fun c' hc' hc'h ↦ ?_⟩
        rw [(hu c' hc' hc'h.1).1 hc'h, ← (hu d hd.2 hdh.1).1 hdh]
        have h₁ : ε * timeHeight d < m := hd.1
        have h₂ : m < ε * timeHeight p.1 := hpm
        linarith
    filter_upwards [eventually_forall_middle (v := fun q ↦ M.base (v q)) hf
      (R := fun e q ↦ (IsHorizontalIn (M.base (v q)) e → e ∈ U) ∧ ∀ c ∈ U,
        IsHorizontalIn (M.base (v q)) c → ε * timeHeight c ≤ ε * timeHeight e) key, hev]
      with q hq ⟨c, hcU, hc, _, hu⟩
    intro z' hz' y hy
    have huniq : ∀ w, IsHorizontalIn (M.base (v q)) w → w = c := fun w hw ↦
      (hu w ((hq w hw.1 (hmid hw)).1 hw) hw.1).1 hw
    obtain rfl : z' = c := huniq z' hz'.1
    refine ⟨huniq y, ?_⟩
    have hm := fun i ↦ ((hc.mem_Ioo (v := fun q ↦ M.base (v q)) hf i).1.trans
      (hc.mem_Ioo (v := fun q ↦ M.base (v q)) hf i).2).le
    have hc' := hc.mem_Ioo (v := fun q ↦ M.base (v q)) hf (Fin.last k)
    change timeHeight z' ∈ Ioo _ _ at hc'
    obtain ⟨w, hw, hwm, hwh⟩ := exists_middle_part (v := fun q ↦ M.base (v q)) hf hm hy
    have h := (hq w hw hwm).2 z' hcU hc
    rw [hwh] at h
    rcases hε with rfl | rfl <;> grind
  · -- without extrema of sign `ε` there are none near by
    have key : ∀ e ∈ (M.base (v x)).part 0, e.2 ∈ middleTimes (M.base (v x)) →
        ∀ᶠ p in 𝓝 (e, x), p.1 ∈ (M.base (v p.2)).part 0 →
          ¬ IsExtremumIn ε (M.base (v p.2)) p.1 := by
      intro e he _
      by_cases heh : IsHorizontalIn (M.base (v x)) e
      · obtain ⟨ε', U, hUo, heU, hev, -⟩ := hM.exists_isOpen_extremum hv heh
        obtain ⟨c₀, -, -, hc₀, hu₀⟩ := hev.self_of_nhds
        obtain rfl : e = c₀ := (hu₀ e heU he).1 heh
        filter_upwards [continuous_fst.continuousAt.eventually (hUo.mem_nhds heU),
          continuous_snd.continuousAt.eventually hev] with p hp ⟨c, _, _, hc, hu⟩ hpM hpe
        have hpc := (hu p.1 hp hpM).1 hpe.1
        exact hex ⟨e, (hc₀ ε hε).2 ((hc ε hε).1 (hpc ▸ hpe))⟩
      · exact (eventually_not_isHorizontalIn (v := fun q ↦ M.base (v q)) hf he heh).mono
          fun p hp _ h ↦ hp h.1
    filter_upwards [eventually_forall_middle (v := fun q ↦ M.base (v q)) hf
      (R := fun e q ↦ ¬ IsExtremumIn ε (M.base (v q)) e) key] with q hq
    exact fun z' hz' ↦ absurd hz' (hq z' hz'.1.1 (hmid hz'.1))

/-- **Along a family in a model with stable extrema having one extremum is clopen.** -/
theorem isClopen_hasOneExtremum (hM : M.HasStableExtrema) (hv : M.IsFamily v) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : IsClopen {q | HasOneExtremum ε (M.base (v q))} :=
  ⟨hM.isClosed_hasOneExtremum hv hε, hM.isOpen_hasOneExtremum hv hε⟩

end TangleGeneral.Excision.CutModel.HasStableExtrema
