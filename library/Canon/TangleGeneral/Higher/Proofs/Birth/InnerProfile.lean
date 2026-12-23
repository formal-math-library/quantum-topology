import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerIntervals
import Canon.TangleGeneral.Higher.Proofs.Birth.StarData
import Canon.TangleGeneral.Higher.Proofs.Birth.WindowExtension

/-!
# The profile of a family of stars

The fold of a family with charts of its members takes, when it is a star, the levels in the outer
intervals of the last time at points moving smoothly.  Between those at one sixteenth its value
extends to a jointly smooth profile with positive third derivative.  So the family cut down to
the intervals shrunk by one eighth at both ends in the last time is about a smooth star profile.

## Main results

* `TangleGeneral.Higher.HasMemberCharts.lt_levelPoint_iff`: the order along the fold of a star.
* `TangleGeneral.Higher.HasMemberCharts.exists_levelPoints`: the points at levels.
* `TangleGeneral.Higher.HasMemberCharts.exists_innerProfile`: **the profile.**
* `TangleGeneral.Higher.HasMemberCharts.nonempty_foldStar`: the cut down family has a fold star.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (StarProfile)
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStarFold IsLevel levelPoint lowerLevel upperLevel isLevel_lowerLevel
  isLevel_upperLevel spanFold)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The inner times lie in the given ones and in the span of all inner times. -/
theorem Ioo_innerTimes_subset {q : ℕ} (T : IntSimplex q l) {j : Fin (q + 1)} {s : ExtSimplex l}
    {w : ℝ} (hw : w ∈ Ioo ((innerTimes T).a j s) ((innerTimes T).b j s)) :
    w ∈ Ioo (T.a j s) (T.b j s) ∧
      w ∈ Ioo ((innerTimes T).a 0 s) ((innerTimes T).b (Fin.last _) s) :=
  ⟨⟨lt_of_le_of_lt (by simp only [innerTimes]; linarith [T.lt j s]) hw.1,
    hw.2.trans_le (by simp only [innerTimes]; linarith [T.lt j s])⟩,
    ((innerTimes T).a_mono 0 j (Fin.zero_le j) s).trans_lt hw.1,
    hw.2.trans_le ((innerTimes T).b_mono j _ (Fin.le_last j) s)⟩

/-- The inner intervals of the two last directions. -/
theorem lastTwoIntervals_innerIntervals (hn : 1 ≤ n) (I : ∀ i, IntSimplex (K i) l)
    (s : ExtSimplex l) :
    (∀ j, (lastTwoIntervals (innerIntervals I)).lo 0 j s = (lastTwoIntervals I).lo 0 j s ∧
      (lastTwoIntervals (innerIntervals I)).hi 0 j s = (lastTwoIntervals I).hi 0 j s) ∧
    ∀ j, (lastTwoIntervals (innerIntervals I)).lo 1 j s =
        (innerTimes (I (Fin.last (k + n)))).a j s ∧
      (lastTwoIntervals (innerIntervals I)).hi 1 j s =
        (innerTimes (I (Fin.last (k + n)))).b j s := by
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · change (innerIntervals I (axisDir k n)).a j s = _
    rw [innerIntervals_of_ne _ (axisDir_ne_last hn)]
    rfl
  · change (innerIntervals I (axisDir k n)).b j s = _
    rw [innerIntervals_of_ne _ (axisDir_ne_last hn)]
    rfl
  · change (innerIntervals I (Fin.last (k + n))).a j s = _
    rw [innerIntervals_last]
  · change (innerIntervals I (Fin.last (k + n))).b j s = _
    rw [innerIntervals_last]

namespace HasMemberCharts

variable {p : Fin (n + 1)} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
include hn hc

/-- The value at the fold is a profile known on the fold. -/
theorem isLocalProfile :
    IsLocalProfile (foldValue σ) {z : ℝ × ExtSimplex l | z.1 ∈ foldSet σ z.2} :=
  ⟨hc.isOpen_foldSet hn, fun _ hz ↦
    let ⟨g, hg, h₃, he, _⟩ := hc.exists_profile hn hz
    ⟨g, hg, h₃ _ _, he.mono fun _ e ↦ e.2⟩⟩

variable (hs : IsStarFold (lastTwoIntervals σ.I) (foldValue σ) (foldSet σ))
  {v : ExtSimplex l → ℝ} (hv : IsLevel (lastTwoIntervals σ.I) v)
include hs

omit hv in
/-- At one parameter the fold with the profile of a chart of the member is a star over a point. -/
theorem exists_memberStar (s : ExtSimplex l) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ X ∈ foldSet σ s, foldValue σ (X, s) = f X) ∧
      IsStarFold ((lastTwoIntervals σ.I).comap (ContinuousMap.const PUnit.{1} s))
        (fun z : ℝ × PUnit.{1} ↦ f z.1) fun _ ↦ foldSet σ s := by
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  set f : ℝ → ℝ := axisRestriction (fun y ↦ F (y, o.1)) p
  have hf : ContDiff ℝ ∞ f := h.contDiff_height.comp
    (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p)).prodMk contDiff_const)
  have hval : ∀ X ∈ foldSet σ s, foldValue σ (X, s) = f X := fun X hX ↦ foldValue_eq hn h hX
  have hev : ∀ X ∈ foldSet σ s, (fun Y ↦ foldValue σ (Y, s)) =ᶠ[𝓝 X] f := fun X hX ↦
    eventually_of_mem ((hs.isOpen_at s).mem_nhds hX) hval
  refine ⟨f, hf, hval,
    { isOpen := (hs.isOpen_at s).preimage continuous_fst
      subset := fun _ X hX ↦ ?_
      closed := fun _ X ⟨hX, hspan⟩ ↦ ?_
      avoid := fun _ ↦ hs.avoid s
      exists_level := fun _ j w hw ↦ ?_
      unique := fun _ j w hw X hX Y hY eX eY ↦ ?_
      rise := fun _ j w hw X hX eX ↦ ?_ }⟩
  · have := hs.subset s hX
    simpa [spanFold, MovingGrid.span, MovingGrid.comap, hval X hX] using this
  · have hmem : (((X, s) : ℝ × ExtSimplex l), f X) ∈
        closure ((fun w ↦ (w, foldValue σ w)) '' {w | w.1 ∈ foldSet σ w.2}) :=
      map_mem_closure (f := fun Y : ℝ ↦ (((Y, s) : ℝ × ExtSimplex l), f Y))
        ((Continuous.prodMk_left s).prodMk hf.continuous) hX
        fun Y hY ↦ ⟨(Y, s), hY, by simp [hval Y hY]⟩
    obtain ⟨y, hy, -⟩ := mem_foldSet_of_mem_closure hn hmem (hspan 1)
    exact ⟨y, hy⟩
  · obtain ⟨X, hX, eX⟩ := hs.exists_level s j w hw
    exact ⟨X, hX, (hval X hX).symm.trans eX⟩
  · exact hs.unique s j w hw X hX Y hY ((hval X hX).trans eX) ((hval Y hY).trans eY)
  · have := hs.rise s j w hw X hX ((hval X hX).trans eX)
    rwa [(hev X hX).deriv_eq] at this

include hv

/-- **Along the fold of a star the value is below a level exactly before its point.** -/
theorem lt_levelPoint_iff {s : ExtSimplex l} {X : ℝ} (hX : X ∈ foldSet σ s) :
    foldValue σ (X, s) < v s ↔ X < levelPoint (foldValue σ) (foldSet σ) v s := by
  obtain ⟨f, hf, hval, hstar⟩ := hc.exists_memberStar hn hs s
  have hsm : Canon.Bordism.IsSmoothAlongFibres (fun z : ℝ × PUnit.{1} ↦ f z.1) univ :=
    Canon.Bordism.IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ f w.1)
      (hf.comp contDiff_fst) (φ := fun _ : PUnit.{1} ↦ (0 : ℝ)) continuous_const univ
  have hlv : IsLevel ((lastTwoIntervals σ.I).comap (ContinuousMap.const PUnit.{1} s))
      fun _ ↦ v s := fun _ ↦ hv s
  have e : levelPoint (foldValue σ) (foldSet σ) v s =
      levelPoint (fun z : ℝ × PUnit.{1} ↦ f z.1) (fun _ ↦ foldSet σ s) (fun _ ↦ v s) PUnit.unit :=
    congrArg sSup (Set.ext fun Y ↦ and_congr_right fun hY ↦ by rw [hval Y hY])
  rw [hval X hX, e]
  exact hstar.lt_levelPoint_iff hsm hlv (s := PUnit.unit) hX

omit hv in
/-- The fold of a star is an interval at each parameter. -/
theorem Icc_subset_foldSet {s : ExtSimplex l} {X Y : ℝ} (hX : X ∈ foldSet σ s)
    (hY : Y ∈ foldSet σ s) : Icc X Y ⊆ foldSet σ s := by
  obtain ⟨f, hf, hval, hstar⟩ := hc.exists_memberStar hn hs s
  obtain ⟨a, b, -, hI, -⟩ := hstar.exists_eq_Ioo
    (Canon.Bordism.IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ f w.1)
      (hf.comp contDiff_fst) (φ := fun _ : PUnit.{1} ↦ (0 : ℝ)) continuous_const univ) PUnit.unit
  rw [hI] at hX hY ⊢
  exact ordConnected_Ioo.out hX hY

/-- A smooth level is taken at a point moving smoothly. -/
theorem isSmooth_levelPoint_fold (hvs : ExtSimplex.IsSmooth v) :
    ExtSimplex.IsSmooth (levelPoint (foldValue σ) (foldSet σ) v) :=
  isSmooth_levelPoint_of_local (J := {z : ℝ × ExtSimplex l | z.1 ∈ foldSet σ z.2}) hs
    (fun _ hz ↦
      let ⟨g, hg, _, he, _⟩ := hc.exists_profile hn hz
      ⟨g, hg.contDiffAt, he.mono fun _ e ↦ e.2.symm⟩) hv hvs

omit hv

/-- **The points at levels of the outer intervals**: five smoothly moving points of the fold in
increasing order, at one thirty-second, one sixteenth and the middle of the first interval and at
one sixteenth and one thirty-second before the end of the last. -/
theorem exists_levelPoints :
    ∃ a' a c b b' : C(ExtSimplex l, ℝ),
      (ExtSimplex.IsSmooth a' ∧ ExtSimplex.IsSmooth a ∧ ExtSimplex.IsSmooth c ∧
        ExtSimplex.IsSmooth b ∧ ExtSimplex.IsSmooth b') ∧
      ((∀ s, a' s < a s) ∧ (∀ s, a s < c s) ∧ (∀ s, c s < b s) ∧ ∀ s, b s < b' s) ∧
      (∀ s, a' s ∈ foldSet σ s) ∧ (∀ s, c s ∈ foldSet σ s) ∧ (∀ s, b' s ∈ foldSet σ s) ∧
      (∀ s, foldValue σ (a s, s) = lowerLevel (lastTwoIntervals σ.I) (1 / 16) s ∧
        ∀ X ∈ foldSet σ s,
          foldValue σ (X, s) < lowerLevel (lastTwoIntervals σ.I) (1 / 16) s ↔ X < a s) ∧
      ∀ s, ∀ X ∈ foldSet σ s,
        foldValue σ (X, s) < upperLevel (lastTwoIntervals σ.I) (1 / 16) s ↔ X < b s := by
  set D := lastTwoIntervals σ.I
  have hlo : ∀ j, ExtSimplex.IsSmooth (D.lo 1 j) := (σ.I (Fin.last (k + n))).smooth_a
  have hhi : ∀ j, ExtSimplex.IsSmooth (D.hi 1 j) := (σ.I (Fin.last (k + n))).smooth_b
  have hlow : ∀ θ, ExtSimplex.IsSmooth (lowerLevel D θ) := fun θ ↦
    (hlo 0).add ((ExtSimplex.isSmooth_const θ).mul ((hhi 0).sub (hlo 0)))
  have hup : ∀ θ, ExtSimplex.IsSmooth (upperLevel D θ) := fun θ ↦
    (hhi _).sub ((ExtSimplex.isSmooth_const θ).mul ((hhi _).sub (hlo _)))
  have hpt : ∀ {v : C(ExtSimplex l, ℝ)}, IsLevel D v → ExtSimplex.IsSmooth v →
      ∃ P : C(ExtSimplex l, ℝ), ExtSimplex.IsSmooth P ∧ ∀ s, P s ∈ foldSet σ s ∧
        foldValue σ (P s, s) = v s ∧ ∀ X ∈ foldSet σ s, (foldValue σ (X, s) < v s ↔ X < P s) :=
    fun {v} hv hvs ↦
      ⟨⟨_, (hc.isSmooth_levelPoint_fold hn hs hv hvs).continuous⟩,
        hc.isSmooth_levelPoint_fold hn hs hv hvs, fun s ↦
        ⟨(hs.levelPoint_spec hv s).1, (hs.levelPoint_spec hv s).2,
          fun X hX ↦ hc.lt_levelPoint_iff hn hs hv hX⟩⟩
  obtain ⟨a', ha's, ha'p⟩ :=
    hpt (isLevel_lowerLevel (θ := 1 / 32) (by norm_num) (by norm_num)) (hlow _)
  obtain ⟨a, has, hap⟩ :=
    hpt (isLevel_lowerLevel (θ := 1 / 16) (by norm_num) (by norm_num)) (hlow _)
  obtain ⟨c, hcs, hcp⟩ := hpt (isLevel_lowerLevel (θ := 1 / 2) (by norm_num) (by norm_num)) (hlow _)
  obtain ⟨b, hbs, hbp⟩ := hpt (isLevel_upperLevel (θ := 1 / 16) (by norm_num) (by norm_num)) (hup _)
  obtain ⟨b', hb's, hb'p⟩ :=
    hpt (isLevel_upperLevel (θ := 1 / 32) (by norm_num) (by norm_num)) (hup _)
  have hlev : ∀ s, (lowerLevel D (1 / 32) s < lowerLevel D (1 / 16) s) ∧
      lowerLevel D (1 / 16) s < lowerLevel D (1 / 2) s ∧
      lowerLevel D (1 / 2) s < upperLevel D (1 / 16) s ∧
      upperLevel D (1 / 16) s < upperLevel D (1 / 32) s := fun s ↦ by
    have h₀ := D.lo_lt_hi 1 0 s
    have h₁ := D.lo_lt_hi 1 (Fin.last _) s
    have h₂ : D.lo 1 0 s ≤ D.lo 1 (Fin.last _) s := D.monotone_lo 1 s (Fin.zero_le _)
    have h₃ : D.hi 1 0 s ≤ D.hi 1 (Fin.last _) s := D.monotone_hi 1 s (Fin.zero_le _)
    simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have ha : ∀ s, a' s < a s := fun s ↦
    ((hap s).2.2 _ (ha'p s).1).1 ((ha'p s).2.1.trans_lt (hlev s).1)
  have hca : ∀ s, a s < c s := fun s ↦
    ((hcp s).2.2 _ (hap s).1).1 ((hap s).2.1.trans_lt (hlev s).2.1)
  have hcb : ∀ s, c s < b s := fun s ↦
    ((hbp s).2.2 _ (hcp s).1).1 ((hcp s).2.1.trans_lt (hlev s).2.2.1)
  have hb : ∀ s, b s < b' s := fun s ↦
    ((hb'p s).2.2 _ (hbp s).1).1 ((hbp s).2.1.trans_lt (hlev s).2.2.2)
  exact ⟨a', a, c, b, b', ⟨ha's, has, hcs, hbs, hb's⟩, ⟨ha, hca, hcb, hb⟩, fun s ↦ (ha'p s).1,
    fun s ↦ (hcp s).1, fun s ↦ (hb'p s).1, fun s ↦ (hap s).2, fun s ↦ (hbp s).2.2⟩

/-- **The profile of a family of stars.**  A jointly smooth function with positive third
derivative is the value at the fold wherever this lies in the span of the inner intervals; there
the fold is a star in them, and each of its times is that of a fold point. -/
theorem exists_innerProfile :
    ∃ C : StarProfile (lastTwoIntervals (innerIntervals σ.I)), IsSmoothProfile C.profile ∧
      (∀ s, C.foldSet s = {X | X ∈ foldSet σ s ∧ foldValue σ (X, s) ∈
        Ioo ((innerTimes (σ.I (Fin.last (k + n)))).a 0 s)
          ((innerTimes (σ.I (Fin.last (k + n)))).b (Fin.last _) s)}) ∧
      ∀ s, ∀ X ∈ C.foldSet s, C.profile (X, s) = foldValue σ (X, s) := by
  set D := lastTwoIntervals σ.I with hD
  set T := σ.I (Fin.last (k + n)) with hT
  obtain ⟨a', a, c, b, b', ⟨ha's, has, hcs, hbs, hb's⟩, ⟨ha, hca, hcb, hb⟩, ha'p, hcp, hb'p,
    hap, hbp⟩ := hc.exists_levelPoints hn hs
  have hJ : ∀ s, ∀ X ∈ Icc (a' s) (b' s),
      (X, s) ∈ {z : ℝ × ExtSimplex l | z.1 ∈ foldSet σ z.2} := fun s ↦
    hc.Icc_subset_foldSet hn hs (ha'p s) (hb'p s)
  have hcJ : ∀ s, (c s, s) ∈ {z : ℝ × ExtSimplex l | z.1 ∈ foldSet σ z.2} := hcp
  have hloc := hc.isLocalProfile hn
  set G := windowExtension (foldValue σ) a' a c b b'
  have hG : IsSmoothProfile G :=
    hloc.isSmoothProfile_windowExtension ha hb ha's has hcs hbs hb's hJ hcJ
  have heq : ∀ s, ∀ X ∈ Icc (a s) (b s), G (X, s) = foldValue σ (X, s) := fun s X hX ↦
    hloc.windowExtension_eq ha hb hJ ⟨(hca s).le, (hcb s).le⟩ hX
  -- the fold in the inner span
  set J : ExtSimplex l → Set ℝ := fun s ↦ {X | X ∈ foldSet σ s ∧ foldValue σ (X, s) ∈
    Ioo ((innerTimes T).a 0 s) ((innerTimes T).b (Fin.last _) s)}
  have hab : ∀ s, J s ⊆ Ioo (a s) (b s) := fun s X ⟨hX, h₀, h₁⟩ ↦ by
    have hlast := T.lt (Fin.last _) s
    have hzero := T.lt 0 s
    refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt ↦ ?_) fun e ↦ ?_,
      ((hbp s) X hX).1 (h₁.trans (show _ < upperLevel D (1 / 16) s from ?_))⟩
    · refine absurd (((hap s).2 X hX).2 hlt) (not_lt.2 (le_of_lt (lt_trans ?_ h₀)))
      change T.a 0 s + 1 / 16 * (T.b 0 s - T.a 0 s) < T.a 0 s + 1 / 8 * (T.b 0 s - T.a 0 s)
      linarith
    · rw [← e, (hap s).1] at h₀
      change T.a 0 s + 1 / 8 * (T.b 0 s - T.a 0 s) <
        T.a 0 s + 1 / 16 * (T.b 0 s - T.a 0 s) at h₀
      linarith
    · change T.b (Fin.last _) s - 1 / 8 * (T.b (Fin.last _) s - T.a (Fin.last _) s) <
        T.b (Fin.last (K (Fin.last (k + n)))) s - 1 / 16 *
          (T.b (Fin.last (K (Fin.last (k + n)))) s - T.a (Fin.last (K (Fin.last (k + n)))) s)
      linarith
  have hprof : ∀ s, ∀ X ∈ J s, G (X, s) = foldValue σ (X, s) := fun s X hX ↦
    heq s X (Ioo_subset_Icc_self (hab s hX))
  have hopen : IsOpen {z : ℝ × ExtSimplex l | z.1 ∈ J z.2} := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, h₀, h₁⟩ ↦ ?_
    obtain ⟨g, hg, -, he, -⟩ := hc.exists_profile hn hz
    have hgc : Continuous fun w : ℝ × ExtSimplex l ↦ g (w.1, w.2.1) :=
      hg.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    rw [he.self_of_nhds.2] at h₀ h₁
    filter_upwards [he, (((innerTimes T).continuous_a 0).comp
      continuous_snd).continuousAt.eventually_lt hgc.continuousAt h₀,
      hgc.continuousAt.eventually_lt (((innerTimes T).continuous_b _).comp
        continuous_snd).continuousAt h₁] with w hw hw₀ hw₁
    exact ⟨hw.1, hw.2.symm ▸ hw₀, hw.2.symm ▸ hw₁⟩
  have hinner := fun (j : Fin (K (Fin.last (k + n)) + 1)) s w ↦
    Ioo_innerTimes_subset T (s := s) (w := w) (j := j)
  have e₀ := fun s j ↦ (lastTwoIntervals_innerIntervals hn σ.I s).1 j
  have e₁ := fun s j ↦ (lastTwoIntervals_innerIntervals hn σ.I s).2 j
  refine ⟨⟨G, J, hG.isSmoothAlongFibres,
    fun s X ↦ hloc.iteratedDeriv_windowExtension_pos ha hb ha's has hcs hbs hb's hJ hcJ (X, s),
    { isOpen := hopen
      subset := fun s X hX r ↦ ?_
      closed := fun s X ⟨hX, hspan⟩ ↦ ?_
      avoid := fun s X hX j ↦ ?_
      exists_level := fun s j w hw ↦ ?_
      unique := fun s j w hw X hX Y hY eX eY ↦ ?_
      rise := fun s j w hw X hX eX ↦ ?_ }⟩, hG, fun _ ↦ rfl, hprof⟩
  · fin_cases r
    · have h := hs.subset s hX.1 0
      simpa [e₀] using h
    · change G (X, s) ∈ Ioo ((lastTwoIntervals (innerIntervals σ.I)).lo 1 0 s)
        ((lastTwoIntervals (innerIntervals σ.I)).hi 1 (Fin.last _) s)
      rw [(e₁ s _).1, (e₁ s _).2, hprof s X hX]
      exact hX.2
  · have hXab : X ∈ Icc (a s) (b s) :=
      closure_minimal ((hab s).trans Ioo_subset_Icc_self) isClosed_Icc hX
    refine ⟨hJ s X ⟨(ha s).le.trans hXab.1, hXab.2.trans (hb s).le⟩, ?_⟩
    have h : G (X, s) ∈ Ioo ((lastTwoIntervals (innerIntervals σ.I)).lo 1 0 s)
      ((lastTwoIntervals (innerIntervals σ.I)).hi 1 (Fin.last _) s) := hspan 1
    rw [(e₁ s _).1, (e₁ s _).2, heq s X hXab] at h
    exact h
  · rw [(e₀ s j).1, (e₀ s j).2]
    exact hs.avoid s X hX.1 j
  · rw [(e₁ s j).1, (e₁ s j).2] at hw
    obtain ⟨hwT, hwI⟩ := hinner j s w hw
    obtain ⟨X, hX, eX⟩ := hs.exists_level s j w hwT
    have hXJ : X ∈ J s := ⟨hX, eX.symm ▸ hwI⟩
    exact ⟨X, hXJ, (hprof s X hXJ).trans eX⟩
  · rw [(e₁ s j).1, (e₁ s j).2] at hw
    exact hs.unique s j w (hinner j s w hw).1 X hX.1 Y hY.1
      ((hprof s X hX).symm.trans eX) ((hprof s Y hY).symm.trans eY)
  · rw [(e₁ s j).1, (e₁ s j).2] at hw
    have hev : (fun Y ↦ G (Y, s)) =ᶠ[𝓝 X] fun Y ↦ foldValue σ (Y, s) :=
      eventually_of_mem ((hopen.preimage (Continuous.prodMk_left s)).mem_nhds hX) (hprof s)
    rw [hev.deriv_eq]
    exact hs.rise s j w (hinner j s w hw).1 X hX.1 ((hprof s X hX).symm.trans eX)

/-- **The family cut down to the inner intervals is about a smooth star profile.** -/
theorem nonempty_foldStar {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    (hI : σ'.I = innerIntervals σ.I)
    (hM : σ'.M = σ.M ∩ Prod.snd ⁻¹' boxFamily (innerIntervals σ.I)) : Nonempty (FoldStar σ') := by
  obtain ⟨C, hC, hset, hprof⟩ := hc.exists_innerProfile hn hs
  obtain ⟨I', M', _, _, _, _, _, _⟩ := σ'
  subst hI hM
  have hfold : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily (innerIntervals σ.I) →
      (IsFoldTangent (σ.M ∩ Prod.snd ⁻¹' boxFamily (innerIntervals σ.I)) x ↔
        IsFoldTangent σ.M x) := fun x hx ↦ by
    simp only [IsFoldTangent, verticalSpace_inter_box σ.M _ hx]
  refine ⟨⟨C, hC, fun x hx hf ↦ ?_, fun t X hX ↦ ?_⟩⟩
  · obtain ⟨y₀, y, t⟩ := x
    obtain rfl : y₀ = 0 := Subsingleton.elim _ _
    have hy : y ∈ foldPoints σ (y (axisDir k n), t) :=
      ⟨hx.1, (hfold _ hx.2).1 hf, rfl⟩
    have hval := hc.foldValue_eq_last hn hy
    have hmem : y (axisDir k n) ∈ C.foldSet t := by
      rw [hset]
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [hval]
      have := hx.2 (Fin.last (k + n))
      rwa [innerIntervals_last] at this
    exact ⟨hmem, (hprof t _ hmem).trans hval |>.symm⟩
  · rw [hset] at hX
    obtain ⟨⟨y, hy, hf, hyX⟩, hwin⟩ := hX
    have hlast : foldValue σ (X, t) = y (Fin.last (k + n)) :=
      hc.foldValue_eq_last hn ⟨hy, hf, hyX⟩
    have hbox : (y, t) ∈ boxFamily (innerIntervals σ.I) := fun i ↦ by
      by_cases hi : i = Fin.last (k + n)
      · subst hi
        rw [innerIntervals_last]
        rw [hlast] at hwin
        exact hwin
      · rw [innerIntervals_of_ne _ hi]
        exact σ.subset_box _ hy i
    exact ⟨((0 : Fin 0 → ℝ), y, t), ⟨hy, hbox⟩, rfl, hyX, (hfold _ hbox).2 hf⟩

end HasMemberCharts

end TangleGeneral.Higher
