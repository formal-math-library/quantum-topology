import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Generation.Proofs.StepLocal.LocalExtremum
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily

/-!
# The margin property of members with one extremum

In a model with stable extrema let a member in a box have one extremum of a sign.  Over nearby
parameters the members in boxes whose points lie in a compact set which over the parameter lies
in the box have one extremum of this sign: if the member has an extremum it moves continuously
and stays strictly beyond all other points of the compact set; if it has none, the horizontal
points of the compact set stay extrema of the other sign.  So the families which near each
parameter have one extremum give a base with the margin property for windows.

## Main results

* `TangleGeneral.Generation.HasOneExtremum.lt_of_ne_regrid`.
* `TangleGeneral.Excision.CutModel.HasStableExtrema.eventually_hasOneExtremum`.
* `TangleGeneral.Excision.CutModel.HasStableExtrema.hasWindowMargin_smallBase`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Generation
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {n k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → FamilyMember (k + 1) 1 K} {ε : ℝ} {s : P}

/-- In a box on which a member has one extremum, off it the height times the sign is strictly
above its value there. -/
theorem HasOneExtremum.lt_of_ne_regrid (hv : IsMemberFamily n v) (hε : ε ≠ 0)
    {K' : Fin (k + 1) → ℕ} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (h : HasOneExtremum ε (Excision.regridMember lo hi (v s)))
    {z y : Canon.Bordism.Ambient (k + 1)}
    (hz : IsExtremumIn ε (Excision.regridMember lo hi (v s)) z)
    (hy : y ∈ (Excision.regridMember lo hi (v s)).part 0) (hyz : y ≠ z) :
    ε * timeHeight z < ε * timeHeight y :=
  lt_of_le_of_ne (h z hz y hy).2 fun heq ↦ hyz <| (h z hz y hy).1 <|
    isHorizontalIn_regrid_iff.2 ⟨hy.2, IsHorizontalIn.of_isLocalMinOn hv hε hy.1 <|
      mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_,
        (Excision.isOpen_timesInside lo hi).mem_nhds hy.2,
        fun w hw ↦ heq.ge.trans (h z hz w ⟨hw.2, hw.1⟩).2⟩⟩

end TangleGeneral.Generation

namespace TangleGeneral.Excision.CutModel.HasStableExtrema

variable {n k : ℕ} [NeZero n] {M : CutModel n (k + 1)} {ε : ℝ}

/-- **One extremum persists** on compact sets over nearby parameters. -/
theorem eventually_hasOneExtremum (hM : M.HasStableExtrema) (hε : ε = 1 ∨ ε = -1)
    {K K' : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {v : P → M.Member K}
    (hv : M.IsFamily v) {x : P} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (h : HasOneExtremum ε (regridMember lo hi (M.base (v x))))
    {Z : Set (Canon.Bordism.Ambient (k + 1) × P)} (hZ : IsCompact Z)
    (hZx : ∀ z ∈ Z, z.2 = x → z.1 ∈ (regridMember lo hi (M.base (v x))).part 0) :
    ∀ᶠ q in 𝓝 x, ∀ {K'' : Fin (k + 1) → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
      (∀ e ∈ (regridMember lo' hi' (M.base (v q))).part 0, (e, q) ∈ Z) →
        HasOneExtremum ε (regridMember lo' hi' (M.base (v q))) := by
  have hv' := M.isMemberFamily hv
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  by_cases hex : ∃ z₀, IsExtremumIn ε (regridMember lo hi (M.base (v x))) z₀
  · obtain ⟨z₀, hz₀⟩ := hex
    obtain ⟨htimes, hz₀v⟩ := isExtremumIn_regrid_iff.1 hz₀
    obtain ⟨ε', hε', U, hU, hev, hcont⟩ := hM hv x z₀ hz₀v.1
    obtain rfl : ε = ε' := by
      obtain ⟨c, -, -, hc⟩ := hev.self_of_nhds
      obtain rfl : z₀ = c :=
        by_contra fun hne ↦ (hc z₀ (mem_of_mem_nhds hU) hz₀v.1.1 hne).1 hz₀v.1
      exact (isExtremumIn_iff_eq hv' hε hε' hz₀v.1 hU fun y hy hyp hyc ↦ (hc y hy hyp hyc).2).1
        hz₀v
    -- off the window of the extremum the height stays beyond it, and no point is horizontal
    have hoff : ∀ᶠ q in 𝓝 x, ∀ z ∈ Z, z.2 = q → z.1 ∈ U ∨
        ¬ IsHorizontalIn (M.base (v z.2)) z.1 ∧ ∀ c ∈ U, IsHorizontalIn (M.base (v z.2)) c →
          ε * timeHeight c < ε * timeHeight z.1 := by
      refine CobordismLow.Tower.eventually_forall_fibre continuous_snd hZ fun z hz hzx ↦ ?_
      have hzρ := hZx z hz hzx
      obtain ⟨e, q⟩ := z
      obtain rfl : q = x := hzx
      by_cases he : U ∈ 𝓝 e
      · filter_upwards [continuous_fst.continuousAt.eventually (mem_interior_iff_mem_nhds.2 he |>
          isOpen_interior.mem_nhds)] with w hw _
        exact Or.inl (interior_subset hw)
      have hne : e ≠ z₀ := fun heq ↦ he (heq ▸ hU)
      have hnot : ¬ IsHorizontalIn (M.base (v q)) e := fun hh ↦
        hne ((h z₀ hz₀ e hzρ).1 (isHorizontalIn_regrid_iff.2 ⟨hzρ.2, hh⟩))
      obtain ⟨a, ha₀, ha⟩ := exists_between (h.lt_of_ne_regrid (v := fun p ↦ M.base (v p)) (s := q)
        hv' hε0 hz₀ hzρ hne)
      have hheight : Continuous fun y : Canon.Bordism.Ambient (k + 1) ↦ ε * timeHeight y :=
        continuous_const.mul ((continuous_apply _).comp continuous_snd)
      filter_upwards [eventually_not_isHorizontalIn hv' hzρ.1 hnot,
        (hheight.comp continuous_fst).continuousAt.eventually_const_lt ha,
        continuous_snd.continuousAt.eventually hev,
        continuous_snd.continuousAt.eventually (hcont _ (inter_mem hU
          ((isOpen_lt hheight continuous_const).mem_nhds ha₀)))] with w hw hwa hwU hwV _
      obtain ⟨c₁, -, -, hc₁⟩ := hwU
      obtain ⟨c₂, ⟨hc₂U, hc₂a⟩, hc₂⟩ := hwV
      have hc₁₂ : c₂ = c₁ := by_contra fun hne ↦ (hc₁ c₂ hc₂U hc₂.1 hne).1 hc₂
      refine Or.inr ⟨hw, fun c hcU hc ↦ ?_⟩
      obtain rfl : c = c₁ := by_contra fun hne ↦ (hc₁ c hcU hc.1 hne).1 hc
      exact (hc₁₂ ▸ hc₂a : ε * timeHeight c < a).trans hwa
    filter_upwards [hoff, hev] with q hq hqU K'' lo' hi' hsub z hz e he
    obtain ⟨c, hcU, hc, hc'⟩ := hqU
    have heq : ∀ y ∈ (regridMember lo' hi' (M.base (v q))).part 0,
        IsHorizontalIn (M.base (v q)) y → y = c := fun y hy hh ↦ by
      rcases hq _ (hsub y hy) rfl with hyU | ⟨hn, -⟩
      · exact by_contra fun hne ↦ (hc' y hyU hy.1 hne).1 hh
      · exact absurd hh hn
    obtain rfl : z = c := heq z hz.1.1 (isHorizontalIn_regrid_iff.1 hz.1).2
    refine ⟨fun hh ↦ heq e he (isHorizontalIn_regrid_iff.1 hh).2, ?_⟩
    rcases hq _ (hsub e he) rfl with heU | ⟨-, hlt⟩
    · rcases eq_or_ne e z with rfl | hne
      · exact le_rfl
      · exact (hc' e heU he.1 hne).2.le
    · exact (hlt z hcU hc).le
  -- without an extremum no horizontal point of the compact set becomes one
  have hno : ∀ᶠ q in 𝓝 x, ∀ z ∈ Z, z.2 = q → ¬ IsExtremumIn ε (M.base (v z.2)) z.1 := by
    refine CobordismLow.Tower.eventually_forall_fibre continuous_snd hZ fun z hz hzx ↦ ?_
    have hzρ := hZx z hz hzx
    obtain ⟨e, q⟩ := z
    obtain rfl : q = x := hzx
    by_cases hh : IsHorizontalIn (M.base (v q)) e
    swap
    · exact (eventually_not_isHorizontalIn hv' hzρ.1 hh).mono fun w hw _ hwe ↦ hw hwe.1
    obtain ⟨ε', hε', U, hU, hev, -⟩ := hM hv q e hh
    have hne : ε ≠ ε' := fun heq ↦ hex ⟨e, isExtremumIn_regrid_iff.2 ⟨hzρ.2, by
      obtain ⟨c, -, -, hc⟩ := hev.self_of_nhds
      obtain rfl : e = c := by_contra fun hne ↦ (hc e (mem_of_mem_nhds hU) hh.1 hne).1 hh
      exact (isExtremumIn_iff_eq hv' hε hε' hh hU fun y hy hyp hyc ↦ (hc y hy hyp hyc).2).2 heq⟩⟩
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.2 hU)), continuous_snd.continuousAt.eventually hev]
      with w hwU hw _ hwe
    obtain ⟨c, -, -, hc⟩ := hw
    obtain rfl : w.1 = c :=
      by_contra fun hne ↦ (hc w.1 (interior_subset hwU) hwe.1.1 hne).1 hwe.1
    exact hne ((isExtremumIn_iff_eq hv' hε hε' hwe.1 (mem_interior_iff_mem_nhds.1 hwU)
      fun y hy hyp hyc ↦ (hc y hy hyp hyc).2).1 hwe)
  filter_upwards [hno] with q hq K'' lo' hi' hsub z hz
  exact absurd (isExtremumIn_regrid_iff.1 hz).2 (hq _ (hsub z hz.1.1) rfl)

/-- **Margins of one extremum.** The families which near each parameter have one extremum of a
sign give a base with the margin property for windows. -/
theorem hasWindowMargin_smallBase (hM : M.HasStableExtrema) (hε : ε = 1 ∨ ε = -1) :
    HasWindowMargin (smallBase (M.oneExtremumSub ε)) 0 :=
  hasWindowMargin_smallBase_of_hasBoxMargin (Y := M.oneExtremumSub ε)
    (fun (_ : Unit) {_} μ ↦ HasOneExtremum ε (M.base μ))
    (fun _ {_ _ l} v x C hC hCv lo hi h hCin ↦ by
      simp only [M.base_regrid] at h
      refine (hM.eventually_hasOneExtremum hε v.2 h hC fun z hz hzx ↦
        ⟨by rw [← hzx]; exact hCv z hz, hCin z hz hzx⟩).mono fun s hs {_} lo' hi' hsub ↦ ?_
      simp only [M.base_regrid]
      exact hs lo' hi' fun e he ↦ hsub e he.1 he.2)
    (fun h ↦ ⟨(), h⟩) fun _ h ↦ h

end TangleGeneral.Excision.CutModel.HasStableExtrema
