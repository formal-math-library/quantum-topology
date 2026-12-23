import Canon.StableMappingClass.PositiveBoundary.Proofs.DiscSurgeryFamily

/-!
# Reaching after surgery on discs

After surgery a point of a disc of height at least `a` is joined, above `a`, to the boundary of
the disc or to points of every height.  So an isolated part above `a` after surgery comes from one
before, and it contains no disc of full weight: if each component above `a` has a point of height
at least `b` or meets a disc of full weight, the members after surgery reach `b` from `a`.

## Main definitions

* `StableMappingClass.PositiveBoundary.DiscFamily.IsRound`: the discs are round in a member.
* `StableMappingClass.PositiveBoundary.DiscFamily.IsBeside`: a level is beside a disc.

## Main results

* `StableMappingClass.PositiveBoundary.DiscFamily.reaches_surgery`
* `StableMappingClass.PositiveBoundary.DiscFamily.surgery_eq_self`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

open Profile

variable {r : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type} [TopologicalSpace P]
  {v : P → Member D} {ι : Type} (X : SpareAxes r)

/-- The part of a member of height at least a level. -/
abbrev aboveLevel (μ : Member D) (a : ℝ) : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
  carrier μ ∩ {e | a ≤ e 0}

/-- The component of a point above a level has points of every height. -/
def Escapes (μ : Member D) (a : ℝ) (p : EuclideanSpace ℝ (Fin (r + 1))) : Prop :=
  ∀ M, ∃ z ∈ connectedComponentIn (aboveLevel μ a) p, M ≤ z 0

omit [TopologicalSpace P] in
/-- A path above a level whose height tends to infinity makes its points escape. -/
theorem escapes_of_path {μ : Member D} {a : ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    {F : ℝ → EuclideanSpace ℝ (Fin (r + 1))} (hF : ContinuousOn F J)
    (hsub : ∀ t ∈ J, F t ∈ aboveLevel μ a) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ᶠ t in l, t ∈ J) (htop : Tendsto (fun t => F t 0) l atTop) :
    Escapes μ a (F t₀) := fun M => by
  obtain ⟨t, ht, hM⟩ := (hl.and (htop.eventually_ge_atTop M)).exists
  exact ⟨F t, (hJ.image F hF).subset_connectedComponentIn ⟨t₀, ht₀, rfl⟩
    (image_subset_iff.2 hsub) ⟨t, ht, rfl⟩, hM⟩

/-- The component of a point of a compact part, open in the part above a level, stays in it, so
does not escape. -/
theorem not_escapes_of_isolated {μ : Member D} {a : ℝ} {O U : Set (EuclideanSpace ℝ (Fin (r + 1)))}
    (hO : IsCompact O) (hU : IsOpen U) (he : O = aboveLevel μ a ∩ U) {p} (hp : p ∈ O) :
    connectedComponentIn (aboveLevel μ a) p ⊆ O ∧ ¬ Escapes μ a p := by
  have hsub : connectedComponentIn (aboveLevel μ a) p ⊆ O := by
    intro z hz
    by_contra hzO
    have hp' : p ∈ aboveLevel μ a ∩ U := he ▸ hp
    obtain ⟨x, hx, hxU, hxO⟩ := isPreconnected_connectedComponentIn (F := aboveLevel μ a) (x := p)
      U Oᶜ hU hO.isClosed.isOpen_compl
      (fun x hx => (em (x ∈ O)).imp (fun h => ((he ▸ h : x ∈ _ ∩ U)).2) id)
      ⟨p, mem_connectedComponentIn hp'.1, hp'.2⟩ ⟨z, hz, hzO⟩
    exact hxO (he.symm ▸ ⟨connectedComponentIn_subset _ _ hx, hxU⟩)
  refine ⟨hsub, fun h => ?_⟩
  obtain ⟨M, hM⟩ := (hO.image (PiLp.continuous_apply 2 _ (0 : Fin (r + 1)))).bddAbove
  obtain ⟨z, hz, hMz⟩ := h (M + 1)
  have := hM ⟨z, hsub hz, rfl⟩
  linarith

namespace DiscFamily

variable (K : DiscFamily v ι) (x : ι) (s : P)

/-- The points of a member on a disc. -/
def discAt : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
  {e ∈ carrier (v s) | (e, s) ∈ K.core x}

/-- The points of a member off the open discs. -/
def offDiscs : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
  carrier (v s) ∩ ⋂ x, {e | (e, s) ∈ K.core x → K.radius x (e, s) = 4}

/-- The discs whose boundary meets a set. -/
def touched (O : Set (EuclideanSpace ℝ (Fin (r + 1)))) : Set ι :=
  {x | ∃ z ∈ K.discAt x s, K.radius x (z, s) = 4 ∧ z ∈ O}

/-- A disc is round: compact, with a connected boundary, and radial paths through each point. -/
structure IsRound : Prop where
  /-- The disc is compact. -/
  isCompact : IsCompact (K.discAt x s)
  /-- The boundary is connected. -/
  isPreconnected_boundary : IsPreconnected {e ∈ K.discAt x s | K.radius x (e, s) = 4}
  /-- Each point lies on a path along which the squared radius is the time. -/
  exists_radial : ∀ e ∈ K.discAt x s, ∃ γ : ℝ → EuclideanSpace ℝ (Fin (r + 1)),
    ContinuousOn γ (Icc 0 4) ∧ (∀ t ∈ Icc (0 : ℝ) 4, γ t ∈ K.discAt x s ∧
      K.radius x (γ t, s) = t) ∧ γ (K.radius x (e, s)) = e

open Classical in
/-- How far the main sheet is flattened at a squared radius. -/
def flattening (A : Set ι) (x : ι) (s : P) (t : ℝ) : ℝ :=
  (if x ∈ A then (dipParam (K.weight x s)).1 else 1) * flat t

open Classical in
/-- How far the main sheet drops at a squared radius. -/
def dropping (A : Set ι) (x : ι) (s : P) (t : ℝ) : ℝ :=
  if x ∈ A then dip (dipParam (K.weight x s)).2.1 (dipParam (K.weight x s)).2.2 t
  else -join (joinParam (K.weight x s)).1 (joinParam (K.weight x s)).2 t

/-- A level is beside a disc: on one side of it and of its level of flattening. -/
def IsBeside (a : ℝ) : Prop :=
  ((∀ e ∈ K.discAt x s, a < e 0) ∧ a < K.level x s) ∨
    ((∀ e ∈ K.discAt x s, e 0 < a) ∧ K.level x s < a)

variable {K x s} [Fintype ι] {A : Set ι} {e : EuclideanSpace ℝ (Fin (r + 1))} {a b : ℝ}

/-- The point moved by a sheet is a point after surgery. -/
theorem mem_surgeryWith (hfix : ∀ e ∈ carrier (v s), X.proj e = e) (he : e ∈ carrier (v s))
    {i : Option ι} (hi : (e, s) ∈ K.domain A i) :
    e + K.sheet X A i (e, s) ∈ carrier (K.surgeryWith X A s) := by
  have h0 : X.proj (K.sheet X A i (e, s)) = 0 := by cases i <;> exact X.proj_move _ _
  have hp : X.proj (e + K.sheet X A i (e, s)) = e := by rw [map_add, h0, hfix e he, add_zero]
  rw [mem_carrier_sheetsMember, hp]
  exact ⟨he, i, hi, rfl⟩

/-- A radial path carried by a sheet is continuous. -/
theorem continuousOn_lift (hA : K.IsStaged A) {i : Option ι}
    {γ : ℝ → EuclideanSpace ℝ (Fin (r + 1))} {J : Set ℝ} (hγ : ContinuousOn γ J)
    (hd : ∀ t ∈ J, (γ t, s) ∈ K.domain A i) :
    ContinuousOn (fun t => γ t + K.sheet X A i (γ t, s)) J :=
  hγ.add ((isSmooth_sheet X hA i).continuousOn.comp (hγ.prodMk continuousOn_const) hd)

/-- The height on the main sheet over a disc. -/
theorem height_main (hA : K.IsStaged A) (he : e ∈ K.discAt x s) :
    (e + K.sheet X A none (e, s)) 0 = e 0 + K.riseTerm A x (e, s) := by
  simp only [sheet, PiLp.add_apply, X.move_zero_apply]
  rw [sum_riseTerm hA (show (e, s) ∈ familyGraph v from he.1) he.2]

/-- The inner part of the main sheet in the second stage escapes. -/
theorem escapes_inner (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : K.IsRound x s) (hx : x ∉ A) (he : e ∈ K.discAt x s)
    (hd : (e, s) ∈ K.domain A none) (hσ : K.radius x (e, s) < 2)
    (hle : a ≤ (e + K.sheet X A none (e, s)) 0) :
    Escapes (K.surgeryWith X A s) a (e + K.sheet X A none (e, s)) := by
  obtain ⟨γ, hγ, hγm, hγe⟩ := hR.exists_radial e he
  set σ₀ := K.radius x (e, s)
  set c := (joinParam (K.weight x s)).1
  set k := (joinParam (K.weight x s)).2
  have hk : k ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have hcond : 1 < σ₀ ∧ (σ₀ ≠ 2 ∨ 0 < k) := by simpa [mainCond, hx] using hd x he.2
  let J := Ioc 1 σ₀
  have hJ4 : J ⊆ Icc 0 4 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdom : ∀ t ∈ J, (γ t, s) ∈ K.domain A none := fun t ht y hy => by
    obtain rfl := eq_of_core (q := (γ t, s)) (hγm t (hJ4 ht)).1.1 hy (hγm t (hJ4 ht)).1.2
    simp only [mainCond, if_neg hx, (hγm t (hJ4 ht)).2]
    exact ⟨ht.1, Or.inl (ne_of_lt (ht.2.trans_lt hσ))⟩
  have hh : ∀ t ∈ J, (γ t + K.sheet X A none (γ t, s)) 0 = K.level x s + join c k t :=
      fun t ht => by
    rw [height_main X hA (hγm t (hJ4 ht)).1]
    simp only [riseTerm, if_pos (hγm t (hJ4 ht)).1.2.1, if_neg hx, lateUp, gap,
      (hγm t (hJ4 ht)).2, flat_of_le (show t ≤ 3 by linarith [ht.2])]
    ring
  have hσJ : σ₀ ∈ J := ⟨hcond.1, le_rfl⟩
  have hh₀ := hh σ₀ hσJ
  rw [hγe] at hh₀
  have key := escapes_of_path (μ := K.surgeryWith X A s) (a := a) (J := J) isPreconnected_Ioc
    (continuousOn_lift X hA (hγ.mono hJ4) hdom) (fun t ht =>
      ⟨mem_surgeryWith X hfix (hγm t (hJ4 ht)).1.1 (hdom t ht), ?_⟩) hσJ (l := 𝓝[>] (1 : ℝ))
    (eventually_of_mem (Ioc_mem_nhdsGT hcond.1) fun t ht => ht) ?_
  · rwa [hγe] at key
  · show a ≤ (γ t + K.sheet X A none (γ t, s)) 0
    rw [hh t ht]
    have : join c k σ₀ ≤ join c k t := join_le_of_le (clamp_mem _) (fun h => joinParam_of_join h) hk
      (add_pos_of_nonneg_of_pos hk.1 (sq_pos_of_ne_zero (sub_ne_zero.2 hσ.ne))) ht.1 ht.2 hσ.le
    linarith
  · refine (tendsto_atTop_add_const_left _ (K.level x s) (tendsto_join_one (σ := id)
      (Eventually.of_forall fun _ => clamp_mem _) (Eventually.of_forall fun _ => hk.1)
      tendsto_id)).congr' (eventually_of_mem (Ioc_mem_nhdsGT hcond.1) fun t ht => (hh t ht).symm)

/-- The trough escapes. -/
theorem escapes_trough (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : K.IsRound x s) (he : e ∈ carrier (v s)) (hd : (e, s) ∈ K.domain A (some x))
    (hle : a ≤ (e + K.sheet X A (some x) (e, s)) 0) :
    Escapes (K.surgeryWith X A s) a (e + K.sheet X A (some x) (e, s)) := by
  have hc : e ∈ K.discAt x s := ⟨he, core_of_troughCond hA hd.1 hd.2⟩
  obtain ⟨γ, hγ, hγm, hγe⟩ := hR.exists_radial e hc
  set σ₀ := K.radius x (e, s)
  set β := K.troughAt A x s
  obtain ⟨hb0, hb1, h₁, h₃, hden⟩ := troughAt_spec hd.2
  have main : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo 1 3 → σ₀ ∈ J →
      (∀ t ∈ J, (σ₀ - 2) ^ 2 ≤ (t - 2) ^ 2 ∧ (K.troughCond A x t s)) →
      ∀ l : Filter ℝ, l.NeBot → (∀ᶠ t in l, t ∈ J) → ∀ c : ℝ, c = 1 ∨ c = 3 → l ≤ 𝓝 c →
      Escapes (K.surgeryWith X A s) a (e + K.sheet X A (some x) (e, s)) := by
    intro J hJ hJ13 hσJ hJt l hl hlJ c hc' hlc
    have hJ4 : J ⊆ Icc 0 4 := fun t ht => ⟨by linarith [(hJ13 ht).1], by linarith [(hJ13 ht).2]⟩
    have hdom : ∀ t ∈ J, (γ t, s) ∈ K.domain A (some x) := fun t ht =>
      ⟨(hγm t (hJ4 ht)).1.2.1, by rw [(hγm t (hJ4 ht)).2]; exact (hJt t ht).2⟩
    have hh : ∀ t ∈ J,
        (γ t + K.sheet X A (some x) (γ t, s)) 0 = K.level x s + trough β t := fun t ht => by
      simp only [sheet, PiLp.add_apply, X.move_zero_apply, gap, (hγm t (hJ4 ht)).2, β]
      ring
    have hh₀ := hh σ₀ hσJ
    rw [hγe] at hh₀
    have key := escapes_of_path (μ := K.surgeryWith X A s) (a := a) (J := J) hJ
      (continuousOn_lift X hA (hγ.mono hJ4) hdom) (fun t ht =>
        ⟨mem_surgeryWith X hfix (hγm t (hJ4 ht)).1.1 (hdom t ht), ?_⟩) hσJ hlJ ?_
    · rwa [hγe] at key
    · show a ≤ (γ t + K.sheet X A (some x) (γ t, s)) 0
      rw [hh t ht]
      have : trough β σ₀ ≤ trough β t := trough_le hb0.le hden
        (by nlinarith [(hJ13 ht).1, (hJ13 ht).2]) (hJt t ht).1
      linarith
    · exact (tendsto_atTop_add_const_left _ (K.level x s) (tendsto_trough_pole (σ := id)
        tendsto_const_nhds hb0 hb1 hlc hc' (hlJ.mono fun t ht => hJ13 ht))).congr'
          (hlJ.mono fun t ht => (hh t ht).symm)
  have hcond := hd.2
  rcases le_or_gt 2 σ₀ with h2 | h2
  · refine main (Ico σ₀ 3) isPreconnected_Ico (fun t ht => ⟨by linarith [ht.1], ht.2⟩) ⟨le_rfl, h₃⟩
      (fun t ht => ⟨by nlinarith [ht.1], ?_⟩) (𝓝[<] 3) inferInstance
      (eventually_of_mem (Ico_mem_nhdsLT h₃) fun t ht => ht) 3 (Or.inr rfl) nhdsWithin_le_nhds
    unfold troughCond at hcond ⊢
    split_ifs at hcond ⊢
    · refine ⟨hcond.1, by linarith [ht.1], ht.2, ?_⟩
      rcases hcond.2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr (ne_of_gt ((lt_of_le_of_ne h2 (Ne.symm h)).trans_le ht.1))
    · exact ⟨hcond.1.trans_le ht.1, ht.2⟩
  · refine main (Ioc 1 σ₀) isPreconnected_Ioc (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) ⟨h₁, le_rfl⟩
      (fun t ht => ⟨by nlinarith [ht.2], ?_⟩) (𝓝[>] 1) inferInstance
      (eventually_of_mem (Ioc_mem_nhdsGT h₁) fun t ht => ht) 1 (Or.inl rfl) nhdsWithin_le_nhds
    unfold troughCond at hcond ⊢
    split_ifs at hcond ⊢
    · exact ⟨hcond.1, ht.1, by linarith [ht.2], Or.inr (ne_of_lt (ht.2.trans_lt h2))⟩
    · linarith [hcond.1]

omit [Fintype ι] in
/-- The point of the boundary of a disc is on the domain of the main sheet and is not moved. -/
theorem sheet_none_boundary [Fintype ι] (hA : K.IsStaged A) (he : e ∈ K.discAt x s)
    (h4 : K.radius x (e, s) = 4) :
    (e, s) ∈ K.domain A none ∧ K.sheet X A none (e, s) = 0 := by
  have hg : (e, s) ∈ familyGraph v := he.1
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain rfl := eq_of_core hg hy he.2
    unfold mainCond
    split_ifs
    · rw [h4]; linarith [dipParam_radius_le (K.weight y s)]
    · rw [h4]; norm_num
  · simp only [sheet, sum_riseTerm hA hg he.2, sum_sideTerm hA hg he.2]
    have hf : flat 4 = 0 := flat_of_ge le_rfl
    have hcut : cut 4 = 0 := cut_of_ge (by norm_num)
    have hjoin : ∀ c k : ℝ, Profile.join c k 4 = 0 := fun c k => by
      rw [join_of_ge (by norm_num), hcut, mul_zero, zero_div, neg_zero]
    simp [riseTerm, sideTerm, he.2.1, h4, earlyUp, lateUp, dip, hf, hcut, hjoin,
      lateSide, SpareAxes.move, show ¬ (4 : ℝ) < 2 by norm_num]

/-- The height on the main sheet over a disc by flattening and dropping. -/
theorem height_main_eq (hA : K.IsStaged A) (hz : e ∈ K.discAt x s) {t : ℝ}
    (hzt : K.radius x (e, s) = t) : (e + K.sheet X A none (e, s)) 0 =
      e 0 + K.flattening A x s t * (K.level x s - e 0) - K.dropping A x s t := by
  rw [height_main X hA hz]
  simp only [riseTerm, if_pos hz.2.1, gap, hzt, flattening, dropping, earlyUp, lateUp]
  split_ifs <;> ring

open Classical in
omit [Fintype ι] in
/-- Flattening lies in the unit interval. -/
theorem flattening_mem (t : ℝ) : K.flattening A x s t ∈ Icc (0 : ℝ) 1 := by
  have hf := flat_mem t
  simp only [flattening]
  split_ifs
  · exact ⟨mul_nonneg (clamp_mem _).1 hf.1, mul_le_one₀ (clamp_mem _).2 hf.1 hf.2⟩
  · simpa using hf

open Classical in
omit [Fintype ι] in
/-- The drop is nonnegative, in the second stage from `2` on. -/
theorem dropping_nonneg {t : ℝ} (ht : x ∉ A → 2 ≤ t) : 0 ≤ K.dropping A x s t := by
  simp only [dropping]
  split_ifs with hx
  · exact dip_nonneg (clamp_mem _).1 _ _
  · exact neg_nonneg.2 (join_nonpos (clamp_mem _) (ht hx))

open Classical in
omit [Fintype ι] in
/-- Outwards from a point of the main sheet at least `a` high, where the squared radius grows from
`σ₀` to `t`, the height stays at least `a` over a disc above `a`. -/
theorem le_height_outwards {σ₀ t h₀ h : ℝ}
    (hcond : K.mainCond A x σ₀ s) (h2 : x ∉ A → 2 ≤ σ₀) (hlev : a < K.level x s)
    (hh : a < h) (ht : σ₀ ≤ t)
    (hle : a ≤ h₀ + K.flattening A x s σ₀ * (K.level x s - h₀) - K.dropping A x s σ₀) :
    a ≤ h + K.flattening A x s t * (K.level x s - h) - K.dropping A x s t := by
  have hk : (joinParam (K.weight x s)).2 ∈ Icc (0 : ℝ) 1 := clamp_mem _
  have hconv : a < h + K.flattening A x s t * (K.level x s - h) :=
    (convex_Ioi a).add_smul_sub_mem hh hlev (flattening_mem t)
  rcases le_or_gt t 3 with h3 | h3
  swap
  · have : K.dropping A x s t = 0 := by
      simp only [dropping]
      split_ifs
      · simp [dip, cut_of_ge h3.le]
      · simp [join_of_ge (show (2 : ℝ) ≤ t by linarith), cut_of_ge h3.le]
    linarith
  by_cases hd0 : K.dropping A x s t = 0
  · linarith
  have hq1 : ∀ u ≤ (3 : ℝ), K.flattening A x s u = 1 := fun u hu => by
    simp only [flattening, flat_of_le hu, mul_one]
    split_ifs with hx
    · rcases dipParam_flat_or (K.weight x s) with h | h
      · exact h
      · exact absurd (by simp [dropping, hx, dip, h]) hd0
    · rfl
  have hmono : K.dropping A x s t ≤ K.dropping A x s σ₀ := by
    simp only [dropping]
    split_ifs with hx
    · simp only [mainCond, if_pos hx] at hcond
      exact dip_le (clamp_mem _).1 hcond ht
    · simp only [mainCond, if_neg hx] at hcond
      refine neg_le_neg (join_le_of_ge hk.2 ?_ (h2 hx) ht)
      rcases hcond.2 with h | h
      · exact add_pos_of_nonneg_of_pos hk.1 (sq_pos_of_ne_zero (sub_ne_zero.2 h))
      · exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  rw [hq1 t h3]
  rw [hq1 σ₀ (ht.trans h3)] at hle
  linarith

/-- A point of the main sheet over a disc escapes or is joined to the boundary of the disc. -/
theorem escapes_or_boundary_main (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : K.IsRound x s) (hside : K.IsBeside x s a) (he : e ∈ K.discAt x s)
    (hd : (e, s) ∈ K.domain A none) (hle : a ≤ (e + K.sheet X A none (e, s)) 0) :
    Escapes (K.surgeryWith X A s) a (e + K.sheet X A none (e, s)) ∨
      ∃ z ∈ connectedComponentIn (aboveLevel (K.surgeryWith X A s) a)
        (e + K.sheet X A none (e, s)), z ∈ K.discAt x s ∧ K.radius x (z, s) = 4 := by
  classical
  obtain ⟨γ, hγ, hγm, hγe⟩ := hR.exists_radial e he
  set σ₀ := K.radius x (e, s) with hσ₀
  have hcond := hd x he.2
  by_cases hin : x ∉ A ∧ σ₀ < 2
  · exact Or.inl (escapes_inner X hA hfix hR hin.1 he hd hin.2 hle)
  have h2 : x ∉ A → 2 ≤ σ₀ := fun hx => not_lt.1 fun h => hin ⟨hx, h⟩
  have hσ₀' : σ₀ ∈ Icc (0 : ℝ) 4 := ⟨K.radius_nonneg x _ he.2.1, he.2.2.2⟩
  have hh₀ := height_main_eq X hA he hσ₀.symm
  rw [hh₀] at hle
  rcases hside with ⟨hdisc, hlev⟩ | ⟨hdisc, hlev⟩
  swap
  · have : e 0 + K.flattening A x s σ₀ * (K.level x s - e 0) < a :=
      (convex_Iio a).add_smul_sub_mem (hdisc e he) hlev (flattening_mem σ₀)
    have := dropping_nonneg (K := K) (s := s) h2
    linarith
  right
  let J := Icc σ₀ 4
  have hJ4 : J ⊆ Icc 0 4 := fun t ht => ⟨hσ₀'.1.trans ht.1, ht.2⟩
  have hdom : ∀ t ∈ J, (γ t, s) ∈ K.domain A none := fun t ht y hy => by
    obtain rfl := eq_of_core (q := (γ t, s)) (hγm t (hJ4 ht)).1.1 hy (hγm t (hJ4 ht)).1.2
    rw [(hγm t (hJ4 ht)).2]
    by_cases hx : y ∈ A
    · simp only [mainCond, if_pos hx, ← hσ₀] at hcond ⊢
      exact hcond.trans_le ht.1
    · simp only [mainCond, if_neg hx, ← hσ₀] at hcond ⊢
      refine ⟨hcond.1.trans_le ht.1, ?_⟩
      rcases hcond.2 with h | h
      · exact Or.inl (ne_of_gt ((lt_of_le_of_ne (h2 hx) (Ne.symm h)).trans_le ht.1))
      · exact Or.inr h
  have habove : ∀ t ∈ J, a ≤ (γ t + K.sheet X A none (γ t, s)) 0 := fun t ht => by
    rw [height_main_eq X hA (hγm t (hJ4 ht)).1 (hγm t (hJ4 ht)).2]
    exact le_height_outwards hcond h2 hlev (hdisc _ (hγm t (hJ4 ht)).1) ht.1 hle
  have h4 : (4 : ℝ) ∈ J := ⟨hσ₀'.2, le_rfl⟩
  have hb := sheet_none_boundary X hA (hγm 4 (hJ4 h4)).1 (hγm 4 (hJ4 h4)).2
  refine ⟨γ 4, ?_, (hγm 4 (hJ4 h4)).1, (hγm 4 (hJ4 h4)).2⟩
  have hsub : (fun t => γ t + K.sheet X A none (γ t, s)) '' J ⊆
      aboveLevel (K.surgeryWith X A s) a := image_subset_iff.2 fun t ht =>
    ⟨mem_surgeryWith X hfix (hγm t (hJ4 ht)).1.1 (hdom t ht), habove t ht⟩
  refine (isPreconnected_Icc.image _
    (continuousOn_lift X hA (hγ.mono hJ4) hdom)).subset_connectedComponentIn
    ⟨σ₀, ⟨le_rfl, hσ₀'.2⟩, by simp only; rw [hγe]⟩ hsub ⟨4, h4, ?_⟩
  simp [hb.2]

/-- The boundary of a disc of full weight above the level escapes. -/
theorem escapes_full (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : K.IsRound x s) (hw : K.weight x s = 1) (hlev : a < K.level x s)
    (hdisc : ∀ e ∈ K.discAt x s, a < e 0) (he : e ∈ K.discAt x s)
    (h4 : K.radius x (e, s) = 4) : Escapes (K.surgeryWith X A s) a e := by
  have hx : x ∉ A := fun h => by
    have := (hA x s).1 h
    rw [hw] at this
    norm_num at this
  obtain ⟨γ, hγ, hγm, hγe⟩ := hR.exists_radial e he
  rw [h4] at hγe
  let J := Ioc (1 : ℝ) 4
  have hJ4 : J ⊆ Icc 0 4 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hdom : ∀ t ∈ J, (γ t, s) ∈ K.domain A none := fun t ht y hy => by
    obtain rfl := eq_of_core (q := (γ t, s)) (hγm t (hJ4 ht)).1.1 hy (hγm t (hJ4 ht)).1.2
    simp only [mainCond, if_neg hx, (hγm t (hJ4 ht)).2, hw, joinParam_one]
    exact ⟨ht.1, Or.inr one_pos⟩
  have hh : ∀ t ∈ J, (γ t + K.sheet X A none (γ t, s)) 0 =
      γ t 0 + flat t * (K.level x s - γ t 0) + join 1 1 t := fun t ht => by
    rw [height_main X hA (hγm t (hJ4 ht)).1]
    simp only [riseTerm, if_pos (hγm t (hJ4 ht)).1.2.1, if_neg hx, lateUp, gap,
      (hγm t (hJ4 ht)).2, hw, joinParam_one]
    ring
  have hj : ∀ t ∈ J, 0 ≤ join 1 1 t := fun t ht => by
    simp only [Profile.join, sub_self, zero_mul, zero_div, sub_zero, zero_add, one_mul, ite_self]
    exact spike_nonneg ht.1
  have habove : ∀ t ∈ J, a < γ t 0 + flat t * (K.level x s - γ t 0) := fun t ht =>
    (convex_Ioi a).add_smul_sub_mem (hdisc _ (hγm t (hJ4 ht)).1) hlev (flat_mem t)
  have h4J : (4 : ℝ) ∈ J := ⟨by norm_num, le_rfl⟩
  have hb := sheet_none_boundary X hA (hγm 4 (hJ4 h4J)).1 (hγm 4 (hJ4 h4J)).2
  have key := escapes_of_path (μ := K.surgeryWith X A s) (a := a) (J := J) isPreconnected_Ioc
    (continuousOn_lift X hA (hγ.mono hJ4) hdom) (fun t ht =>
      ⟨mem_surgeryWith X hfix (hγm t (hJ4 ht)).1.1 (hdom t ht), ?_⟩) h4J (l := 𝓝[>] (1 : ℝ))
    (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num)) fun t ht => ht) ?_
  · rwa [hb.2, add_zero, hγe] at key
  · show a ≤ (γ t + K.sheet X A none (γ t, s)) 0
    rw [hh t ht]
    linarith [hj t ht, habove t ht]
  · refine tendsto_atTop_mono' _ (eventually_of_mem (Ioc_mem_nhdsGT (show (1 : ℝ) < 4 by norm_num))
      fun t ht => ?_) (tendsto_atTop_add_const_left _ a (tendsto_join_one (σ := id)
        (c := fun _ => (1 : ℝ)) (k := fun _ => (1 : ℝ))
        (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩)
        (Eventually.of_forall fun _ => zero_le_one) tendsto_id))
    dsimp only [id]
    rw [hh t ht]
    linarith [habove t ht]

/-- Points off the open discs are not moved. -/
theorem sheet_none_off (hA : K.IsStaged A) (he : e ∈ carrier (v s))
    (h : ∀ x, (e, s) ∈ K.core x → K.radius x (e, s) = 4) :
    (e, s) ∈ K.domain A none ∧ K.sheet X A none (e, s) = 0 := by
  by_cases hc : ∃ x, (e, s) ∈ K.core x
  · obtain ⟨x, hx⟩ := hc
    exact sheet_none_boundary X hA ⟨he, hx⟩ (h x hx)
  · rw [not_exists] at hc
    refine ⟨fun y hy => absurd hy (hc y), ?_⟩
    simp only [sheet]
    rw [Finset.sum_eq_zero fun x _ => riseTerm_eq_zero hA (hc x),
      Finset.sum_eq_zero fun x _ => sideTerm_eq_zero hA (hc x)]
    simp [SpareAxes.move]

omit [Fintype ι] in
/-- The points off the open discs form a closed set in a closed member. -/
theorem isClosed_offDiscs (hclosed : IsClosed (carrier (v s))) : IsClosed (K.offDiscs s) := by
  refine hclosed.inter (isClosed_iInter fun x => ?_)
  by_cases hs : s ∈ K.valid x
  · have hopen : IsOpen {q ∈ K.dom x | K.radius x q < 4} :=
      (K.isSmooth_radius x).continuousOn.isOpen_inter_preimage (K.isOpen_dom x) isOpen_Iio
    convert (hopen.preimage (Continuous.prodMk_left s)).isClosed_compl using 1
    ext e
    simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_and, not_lt]
    exact ⟨fun h hd => le_of_not_gt fun hlt => hlt.ne (h ⟨hd, hs, hlt.le⟩),
      fun h hc => le_antisymm hc.2.2 (h hc.1)⟩
  · convert isClosed_univ using 1
    exact eq_univ_of_forall fun e hc => absurd hc.2.1 hs

/-- A disc whose boundary meets an isolated part above `a` and below `b` after surgery lies
between the two levels, with its whole boundary in that part. -/
theorem disc_between_of_isolated (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : ∀ x, s ∈ K.valid x → K.IsRound x s) (ha : ∀ x, s ∈ K.valid x → K.IsBeside x s a)
    (hb : ∀ x, s ∈ K.valid x → K.IsBeside x s b) {O' : Set (EuclideanSpace ℝ (Fin (r + 1)))}
    (hmem : ∀ {p}, p ∈ O' → p ∈ aboveLevel (K.surgeryWith X A s) a)
    (hsub : ∀ {p}, p ∈ O' → connectedComponentIn (aboveLevel (K.surgeryWith X A s) a) p ⊆ O')
    (hO'b : O' ⊆ {e | e 0 < b}) {z : EuclideanSpace ℝ (Fin (r + 1))} (hz : z ∈ K.discAt x s)
    (hz4 : K.radius x (z, s) = 4) (hzO : z ∈ O') :
    (∀ e ∈ K.discAt x s, a < e 0 ∧ e 0 < b) ∧ a < K.level x s ∧
      {z ∈ K.discAt x s | K.radius x (z, s) = 4} ⊆ O' := by
  have hza : a ≤ z 0 := (hmem hzO).2
  have hzb : z 0 < b := hO'b hzO
  obtain ⟨hal, hlev⟩ := (ha x hz.2.2.1).resolve_right fun h => not_lt.2 hza (h.1 z hz)
  obtain ⟨hbl, -⟩ := (hb x hz.2.2.1).resolve_left fun h => not_lt.2 hzb.le (h.1 z hz)
  refine ⟨fun e he => ⟨hal e he, hbl e he⟩, hlev, ?_⟩
  refine ((hR x hz.2.2.1).isPreconnected_boundary.subset_connectedComponentIn
    (x := z) ⟨hz, hz4⟩ fun e he => ?_).trans (hsub hzO)
  obtain ⟨hd, h0⟩ := sheet_none_boundary X hA he.1 he.2
  have := mem_surgeryWith X hfix he.1.1 hd
  rw [h0, add_zero] at this
  exact ⟨this, (hal e he.1).le⟩

/-- The isolated part before surgery: the points of an isolated part after surgery off the open
discs, with the discs whose boundary it meets. -/
theorem exists_isolated_before (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hclosed : IsClosed (carrier (v s))) (hR : ∀ x, s ∈ K.valid x → K.IsRound x s)
    {O' U' : Set (EuclideanSpace ℝ (Fin (r + 1)))} (hO' : IsCompact O') (hU' : IsOpen U')
    (hO'e : O' = aboveLevel (K.surgeryWith X A s) a ∩ U')
    (hT : ∀ x ∈ K.touched s O', (∀ e ∈ K.discAt x s, a < e 0) ∧
      {z ∈ K.discAt x s | K.radius x (z, s) = 4} ⊆ O') :
    ∃ U : Set (EuclideanSpace ℝ (Fin (r + 1))), IsOpen U ∧
      IsCompact (O' ∩ K.offDiscs s ∪ ⋃ x ∈ K.touched s O', K.discAt x s) ∧
        O' ∩ K.offDiscs s ∪ ⋃ x ∈ K.touched s O', K.discAt x s = aboveLevel (v s) a ∩ U := by
  set T : Set ι := K.touched s O'
  set ν := K.surgeryWith X A s
  have hcont : Continuous fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0 :=
    PiLp.continuous_apply 2 _ _
  have hmem : ∀ {p}, p ∈ O' → p ∈ aboveLevel ν a := fun hp =>
    ((hO'e ▸ hp : _ ∈ aboveLevel ν a ∩ U')).1
  have hOff := isClosed_offDiscs (K := K) hclosed
  set Off := K.offDiscs s
  set Y := aboveLevel (v s) a
  let rest := Y ∩ Off ∩ U'ᶜ ∪ ⋃ x ∈ {x | s ∈ K.valid x ∧ x ∉ T}, K.discAt x s
  let O := O' ∩ Off ∪ ⋃ x ∈ T, K.discAt x s
  have hrest : IsClosed rest := by
    refine ((((hclosed.inter (isClosed_le continuous_const hcont)).inter hOff).inter
      hU'.isClosed_compl)).union ((toFinite _).isClosed_biUnion fun x hx => ?_)
    exact (hR x hx.1).isCompact.isClosed
  have hOc : IsCompact O := by
    refine (hO'.inter_right hOff).union ((toFinite T).isCompact_biUnion fun x hx => ?_)
    obtain ⟨z, hz, -⟩ := hx
    exact (hR x hz.2.2.1).isCompact
  have he : O = Y ∩ restᶜ := by
    ext z
    constructor
    · rintro (⟨hzO, hzOff⟩ | hz)
      · refine ⟨⟨hzOff.1, (hmem hzO).2⟩, ?_⟩
        rintro (h | h)
        · exact h.2 ((hO'e ▸ hzO : z ∈ aboveLevel ν a ∩ U')).2
        · simp only [mem_iUnion] at h
          obtain ⟨x, ⟨-, hxT⟩, hzx⟩ := h
          exact hxT ⟨z, hzx, mem_iInter.1 hzOff.2 x hzx.2, hzO⟩
      · simp only [mem_iUnion] at hz
        obtain ⟨x, hxT, hzx⟩ := hz
        refine ⟨⟨hzx.1, ((hT x hxT).1 z hzx).le⟩, ?_⟩
        rintro (h | h)
        · have h4 := mem_iInter.1 h.1.2.2 x hzx.2
          exact h.2 ((hO'e ▸ (hT x hxT).2 ⟨hzx, h4⟩ : z ∈ aboveLevel ν a ∩ U')).2
        · simp only [mem_iUnion] at h
          obtain ⟨y, ⟨-, hyT⟩, hzy⟩ := h
          exact hyT (eq_of_core (q := (z, s)) hzx.1 hzy.2 hzx.2 ▸ hxT)
    · rintro ⟨hzY, hzr⟩
      simp only [rest, mem_union, mem_compl_iff, mem_iUnion, not_or, not_exists] at hzr
      by_cases hzd : ∃ x, (z, s) ∈ K.core x
      · obtain ⟨x, hx⟩ := hzd
        refine Or.inr (mem_iUnion₂.2 ⟨x, by_contra fun hxT => hzr.2 x ⟨hx.2.1, hxT⟩ ⟨hzY.1, hx⟩,
          hzY.1, hx⟩)
      · rw [not_exists] at hzd
        have hzOff : z ∈ Off := ⟨hzY.1, mem_iInter.2 fun x hx => absurd hx (hzd x)⟩
        have hzU : z ∈ U' := by_contra fun h => hzr.1 ⟨⟨hzY, hzOff⟩, h⟩
        obtain ⟨hd, h0⟩ := sheet_none_off X hA hzY.1 fun x hx => absurd hx (hzd x)
        have := mem_surgeryWith X hfix hzY.1 hd
        rw [h0, add_zero] at this
        exact Or.inl ⟨hO'e.symm ▸ ⟨⟨this, hzY.2⟩, hzU⟩, hzOff⟩
  exact ⟨restᶜ, hrest.isOpen_compl, hOc, he⟩

/-- The component of a point after surgery which does not escape has a point off the open
discs. -/
theorem exists_mem_offDiscs (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hR : ∀ x, s ∈ K.valid x → K.IsRound x s) (ha : ∀ x, s ∈ K.valid x → K.IsBeside x s a)
    {O' : Set (EuclideanSpace ℝ (Fin (r + 1)))} {y : EuclideanSpace ℝ (Fin (r + 1))}
    (hyν : y ∈ aboveLevel (K.surgeryWith X A s) a) (hyO' : y ∈ O')
    (hesc : ¬ Escapes (K.surgeryWith X A s) a y)
    (hsub : connectedComponentIn (aboveLevel (K.surgeryWith X A s) a) y ⊆ O') :
    (O' ∩ K.offDiscs s).Nonempty := by
  obtain ⟨hyc, i, hi, hye⟩ := mem_carrier_sheetsMember.1 hyν.1
  set e := X.proj y
  rcases i with _ | x
  · by_cases hoff : ∀ x, (e, s) ∈ K.core x → K.radius x (e, s) = 4
    · refine ⟨y, hyO', ?_⟩
      have hye' : y = e := by rw [hye, (sheet_none_off X hA hyc hoff).2, add_zero]
      rw [hye']
      exact ⟨hyc, mem_iInter.2 hoff⟩
    simp only [not_forall] at hoff
    obtain ⟨x, hx, -⟩ := hoff
    have hya : a ≤ (e + K.sheet X A none (e, s)) 0 := hye ▸ hyν.2
    rcases escapes_or_boundary_main X hA hfix (hR x hx.2.1) (ha x hx.2.1) ⟨hyc, hx⟩ hi hya with
      h | ⟨z, hz, hzd, hz4⟩
    · exact absurd (hye ▸ h) hesc
    · refine ⟨z, hsub (hye ▸ hz), hzd.1, mem_iInter.2 fun y hy => ?_⟩
      obtain rfl := eq_of_core (q := (z, s)) hzd.1 hy hzd.2
      exact hz4
  · have hya : a ≤ (e + K.sheet X A (some x) (e, s)) 0 := hye ▸ hyν.2
    exact absurd (hye ▸ escapes_trough X hA hfix (hR x (core_of_troughCond hA hi.1 hi.2).2.1)
      hyc hi hya) hesc

/-- **Reaching after surgery.**  If each component above `a` has a point of height at least `b` or
meets a disc of full weight, then the member after surgery reaches `b` from `a`. -/
theorem reaches_surgeryWith (hA : K.IsStaged A) (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hclosed : IsClosed (carrier (v s))) (hR : ∀ x, s ∈ K.valid x → K.IsRound x s)
    (ha : ∀ x, s ∈ K.valid x → K.IsBeside x s a) (hb : ∀ x, s ∈ K.valid x → K.IsBeside x s b)
    (hK : IsCompact (slab (carrier (K.surgeryWith X A s))
      (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) a b))
    (hold : ∀ e ∈ aboveLevel (v s) a, ∃ z ∈ connectedComponentIn (aboveLevel (v s) a) e,
      b ≤ z 0 ∨ ∃ x, K.weight x s = 1 ∧ z ∈ K.discAt x s) :
    Reaches (carrier (K.surgeryWith X A s)) (fun e : EuclideanSpace ℝ (Fin (r + 1)) =>
        e 0) a b := by
  set ν := K.surgeryWith X A s
  have hcont : Continuous fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0 :=
    PiLp.continuous_apply 2 _ _
  rw [reaches_iff_slab hcont hK]
  by_contra hno
  simp only [not_forall, not_exists, not_and] at hno
  obtain ⟨y, hy, hno⟩ := hno
  obtain ⟨O', U', hO', hU', hyO', hO'b, hO'e⟩ := exists_isolated hcont hK hy hno
  have hiso : ∀ {p}, p ∈ O' → connectedComponentIn (aboveLevel ν a) p ⊆ O' ∧ ¬ Escapes ν a p :=
    fun hp => not_escapes_of_isolated hO' hU' hO'e hp
  have hmem : ∀ {p}, p ∈ O' → p ∈ aboveLevel ν a := fun hp =>
    ((hO'e ▸ hp : _ ∈ aboveLevel ν a ∩ U')).1
  set T : Set ι := K.touched s O'
  -- discs whose boundary is touched lie between the levels
  have hT : ∀ x ∈ T, (∀ e ∈ K.discAt x s, a < e 0 ∧ e 0 < b) ∧ a < K.level x s ∧
      {z ∈ K.discAt x s | K.radius x (z, s) = 4} ⊆ O' := fun x ⟨z, hz, hz4, hzO⟩ =>
    disc_between_of_isolated X hA hfix hR ha hb hmem (fun hp => (hiso hp).1) hO'b hz hz4 hzO
  -- the isolated part before surgery
  obtain ⟨U, hU, hOc, he⟩ := exists_isolated_before X hA hfix hclosed hR hO' hU' hO'e
    fun x hx => ⟨fun e he => ((hT x hx).1 e he).1, (hT x hx).2.2⟩
  set Off := K.offDiscs s
  set O := O' ∩ Off ∪ ⋃ x ∈ T, K.discAt x s
  obtain ⟨z₀, hz₀⟩ : (O' ∩ Off).Nonempty :=
    exists_mem_offDiscs X hA hfix hR ha (hmem hyO') hyO' (hiso hyO').2 (hiso hyO').1
  have hz₀O : z₀ ∈ O := Or.inl hz₀
  obtain ⟨z, hz, hzb⟩ := hold z₀ (he ▸ hz₀O : z₀ ∈ aboveLevel (v s) a ∩ U).1
  have hzO : z ∈ O := (not_escapes_of_isolated hOc hU he hz₀O).1 hz
  rcases hzb with hzb | ⟨x, hw, hzx⟩
  · rcases hzO with h | h
    · exact not_lt.2 hzb (hO'b h.1)
    · simp only [mem_iUnion] at h
      obtain ⟨x, hx, hzx⟩ := h
      exact not_lt.2 hzb ((hT x hx).1 z hzx).2
  · have hxT : x ∈ T := by
      rcases hzO with h | h
      · exact ⟨z, hzx, mem_iInter.1 h.2.2 x hzx.2, h.1⟩
      · simp only [mem_iUnion] at h
        obtain ⟨x', hx', hzx'⟩ := h
        exact eq_of_core (q := (z, s)) hzx.1 hzx'.2 hzx.2 ▸ hx'
    obtain ⟨z₁, hz₁, hz₁4, hz₁O⟩ := hxT
    have hxT : x ∈ T := ⟨z₁, hz₁, hz₁4, hz₁O⟩
    exact (hiso hz₁O).2 (escapes_full X hA hfix (hR x hz₁.2.2.1) hw (hT x hxT).2.1
      (fun e he => ((hT x hxT).1 e he).1) hz₁ hz₁4)

/-- Without weight surgery does nothing. -/
theorem surgery_eq_self (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (h : ∀ x, K.weight x s = 0) : K.surgery X s = v s := by
  set K' := K.comap (ContinuousMap.const PUnit.{1} s)
  have hK' : ∀ x, K'.weight x PUnit.unit = 0 := h
  have hA : K'.IsStaged univ := fun x t => ⟨fun _ => le_of_eq_of_le (hK' x) (by norm_num),
    fun hx => absurd (mem_univ x) hx⟩
  rw [surgery_eq_surgeryWith X (K := K) (s := s) (A := univ) fun x => hA x PUnit.unit]
  rw [← show K'.surgeryWith X univ PUnit.unit =
      K.surgeryWith X univ s from surgeryWith_comap X _ _ _]
  have hdom : ∀ e, (e, PUnit.unit.{1}) ∈ K'.domain univ none := fun e x hx => by
    simp only [mainCond, if_pos (mem_univ x), hK', dipParam_zero]
    linarith [K'.radius_nonneg x _ hx.1]
  have hzero : ∀ e, K'.sheet X univ none (e, PUnit.unit) = 0 := fun e => by
    simp only [sheet]
    rw [Finset.sum_eq_zero fun x _ => ?_, Finset.sum_eq_zero fun x _ => ?_]
    · simp [SpareAxes.move]
    · simp [sideTerm]
    · simp [riseTerm, hK', dipParam_zero, earlyUp, dip]
  have hnot : ∀ x e, (e, PUnit.unit.{1}) ∉ K'.domain univ (some x) := fun x e he => by
    have := he.2
    simp [troughCond, hK', show troughParam 0 = 0 from clamp_of_nonpos (by norm_num)] at this
  funext p
  by_cases hp : p ∈ carrier (v s)
  · have hpp := hfix p hp
    refine (sheetsMember_apply (R := X.proj) (φ := fun i e => K'.sheet X univ i (e, PUnit.unit))
      (U := fun i => {e | (e, PUnit.unit) ∈ K'.domain univ i}) (i := none) (hdom _)
      (show p = X.proj p + K'.sheet X univ none (X.proj p, PUnit.unit) by
        rw [hzero, add_zero, hpp]) fun hc j hj _ => ?_).trans ?_
    swap
    · rw [show (fun e => K'.sheet X univ none (e, PUnit.unit)) = fun _ => 0 from funext hzero,
        hpp, fderiv_fun_const]
      cases hv : v s p <;> simp [hv, D.map_id]
    · cases j with
      | none => rfl
      | some x => exact absurd hj (hnot x _)
  · refine (eq_none_of_notMem fun hm => ?_).trans (eq_none_of_notMem hp).symm
    obtain ⟨hc, i, hi, he⟩ := mem_carrier_sheetsMember.1 hm
    cases i with
    | none =>
      rw [hzero, add_zero] at he
      exact hp (he ▸ hc)
    | some x => exact hnot x _ hi

/-- **Reaching after surgery**, at a single parameter. -/
theorem reaches_surgery (hfix : ∀ e ∈ carrier (v s), X.proj e = e)
    (hclosed : IsClosed (carrier (v s))) (hR : ∀ x, s ∈ K.valid x → K.IsRound x s)
    (ha : ∀ x, s ∈ K.valid x → K.IsBeside x s a) (hb : ∀ x, s ∈ K.valid x → K.IsBeside x s b)
    (hK : IsCompact (slab (carrier (K.surgery X s))
      (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) a b))
    (hold : ∀ e ∈ aboveLevel (v s) a, ∃ z ∈ connectedComponentIn (aboveLevel (v s) a) e,
      b ≤ z 0 ∨ ∃ x, K.weight x s = 1 ∧ z ∈ K.discAt x s) :
    Reaches (carrier (K.surgery X s)) (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) a b := by
  set A : Set ι := {x | K.weight x s ≤ 1 / 2}
  have e : (K.comap (ContinuousMap.const PUnit.{1} s)).surgeryWith X A PUnit.unit =
      K.surgery X s := surgeryWith_comap X _ _ _
  rw [← e] at hK ⊢
  exact reaches_surgeryWith X (K := K.comap (ContinuousMap.const PUnit.{1} s)) (isStaged_at s) hfix
    hclosed (fun x hx => ⟨(hR x hx).1, (hR x hx).2, (hR x hx).3⟩) ha hb hK hold

end DiscFamily

end StableMappingClass.PositiveBoundary
