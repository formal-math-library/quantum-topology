import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushWindow
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing a homotopy of closed curves

A continuous family of closed curves that is smooth near the ends of the unit interval has a smooth
one with the same ends. In finitely many charts with convex images it is replaced by a nearby
smooth map, blended in by a periodic bump.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- The part of the chart at `x` over the ball of radius `ρ` around the image of `x`. -/
def chartBall (x : M) (ρ : ℝ) : Set M :=
  (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) ρ

omit [IsManifold I ∞ M] in
lemma isOpen_chartBall (x : M) (ρ : ℝ) : IsOpen (chartBall I x ρ) :=
  (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) Metric.isOpen_ball

/-- One smoothing: it keeps an open condition and smoothness, and adds a core. -/
lemma exists_smoothing_step {f : ℝ × ℝ → M} (hf : Continuous f)
    (hper : ∀ s, Periodic (fun t => f (s, t)) 1) {x : M} {ρ a b r : ℝ} (hr : 0 < r)
    (hr4 : 2 * r ≤ 1 / 4)
    (hball : Metric.ball (extChartAt I x x) ρ ∩ range I ⊆ (extChartAt I x).target)
    (hdom : ∀ p ∈ periodicSquare a b (2 * r), f p ∈ chartBall I x ρ) {B : Set (ℝ × ℝ)}
    (hB : IsCompact B)
    {O : Set ((ℝ × ℝ) × M)} (hO : IsOpen O) (hfO : ∀ p ∈ B, (p, f p) ∈ O) :
    ∃ f' : ℝ × ℝ → M, Continuous f' ∧ (∀ s, Periodic (fun t => f' (s, t)) 1) ∧
      (∀ p, p ∉ periodicSquare a b (2 * r) → f' p = f p) ∧ (∀ p ∈ B, (p, f' p) ∈ O) ∧
      (∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f' p) ∧
      ∀ p : ℝ × ℝ, |p.1 - a| < r → |Real.sin (Real.pi * (p.2 - b))| < r →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f' p := by
  classical
  set φ := extChartAt I x
  set S := periodicSquare a b (2 * r)
  set T := Metric.ball (φ x) ρ ∩ range I
  have hT : Convex ℝ T := (convex_ball _ _).inter I.convex_range
  have hSc : IsClosed S := isClosed_periodicSquare _ _ _
  have hcS : ∀ p ∈ S, φ (f p) ∈ T := fun p hp =>
    ⟨(hdom p hp).2, extChartAt_target_subset_range _ (φ.map_source (hdom p hp).1)⟩
  have hcc : ∀ p ∈ S, ContinuousAt (fun q => φ (f q)) p := fun p hp =>
    ((continuousOn_extChartAt x).continuousAt
      ((isOpen_extChartAt_source x).mem_nhds (hdom p hp).1)).comp hf.continuousAt
  have hnear : ∀ᶠ w in 𝓝 (0 : E), ∀ p ∈ B,
      p ∈ S → φ (f p) + w ∈ T → (p, φ.symm (φ (f p) + w)) ∈ O := by
    refine hB.eventually_forall_of_forall_eventually fun p hp => ?_
    by_cases hpS : p ∈ S
    swap
    · filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hSc.isOpen_compl.mem_nhds hpS)] with z hz h' using absurd h' hz
    let g : E × ℝ × ℝ → E := fun z => φ (f z.2) + z.1
    have hg : ContinuousAt g (0, p) :=
      ((hcc p hpS).comp_of_eq continuous_snd.continuousAt rfl).add continuous_fst.continuousAt
    have hsym : ContinuousWithinAt φ.symm T (g (0, p)) := by
      rw [show g (0, p) = φ (f p) from add_zero _]
      exact ((continuousOn_extChartAt_symm x).mono hball) _ (hcS p hpS)
    have hc : ContinuousWithinAt (fun z : E × ℝ × ℝ => (z.2, φ.symm (g z)))
        {z | g z ∈ T} (0, p) :=
      continuous_snd.continuousWithinAt.prodMk
        (hsym.comp hg.continuousWithinAt fun z hz => hz)
    have hmem : ((0 : E × ℝ × ℝ).1, p).2 = p := rfl
    have := hc.eventually_mem (hO.mem_nhds
      (show (p, φ.symm (g (0, p))) ∈ O by
        simpa [g, φ.left_inv (hdom p hpS).1] using hfO p hp))
    exact (eventually_nhdsWithin_iff.1 this).mono fun z h _ hz => h hz
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hnear
  let t : ℝ × ℝ → Set E := fun p => if p ∈ S then Metric.ball (φ (f p)) ε ∩ T else univ
  have ht : ∀ p, Convex ℝ (t p) := fun p => by
    by_cases h : p ∈ S
    · simpa [t, h] using (convex_ball _ _).inter hT
    · simpa [t, h] using convex_univ
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (I := 𝓘(ℝ, ℝ × ℝ)) (n := (⊤ : ℕ∞)) ht fun p => by
      by_cases hp : p ∈ S
      · refine ⟨φ (f p), ?_⟩
        filter_upwards [(hcc p hp).eventually_mem (Metric.ball_mem_nhds _ hε)] with q hq
        by_cases h : q ∈ S
        · simpa [t, h] using And.intro (by rwa [Metric.mem_ball, dist_comm] at hq) (hcS p hp)
        · simp [t, h]
      · refine ⟨0, ?_⟩
        filter_upwards [hSc.isOpen_compl.mem_nhds hp] with q hq
        simp [t, show q ∉ S from hq]
  -- the periodic continuation of the approximation
  let g' : ℝ × ℝ → E := fun p => g (p.1, p.2 - round (p.2 - b))
  have hrep : ∀ p ∈ S, (p.1, p.2 - round (p.2 - b)) ∈ S := fun p hp => by
    refine ⟨hp.1, ?_⟩
    rw [show Real.pi * (p.2 - round (p.2 - b) - b) =
      Real.pi * (p.2 - b) - round (p.2 - b) * Real.pi by ring, Real.sin_sub_int_mul_pi, abs_mul,
      abs_neg_one_zpow, one_mul]
    exact hp.2
  have hfk : ∀ (p : ℝ × ℝ) (k : ℤ), f (p.1, p.2 - k) = f p := fun p k => by
    simpa using (hper p.1).sub_int_mul_eq (x := p.2) k
  have hg' : ∀ p ∈ S, g' p ∈ Metric.ball (φ (f p)) ε ∩ T := fun p hp => by
    have := hg (p.1, p.2 - round (p.2 - b))
    simpa only [t, hrep p hp, if_true, hfk] using this
  have hg's : ∀ p ∈ S, ContDiffAt ℝ ∞ g' p := fun p hp => by
    have hlt : |p.2 - b - round (p.2 - b)| < 1 / 2 := by
      refine (abs_sub_round _).lt_of_ne fun he => ?_
      have h1 : |Real.sin (Real.pi * (p.2 - b))| = 1 := by
        rw [show Real.pi * (p.2 - b) =
          Real.pi * (p.2 - b - round (p.2 - b)) + round (p.2 - b) * Real.pi by ring,
          Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 he with h | h <;>
          rw [h] <;> simp [mul_neg, ← div_eq_mul_inv]
      linarith [hp.2]
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, g' q = g (q.1, q.2 - round (p.2 - b)) := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => |q.2 - b - round (p.2 - b)|) p := by fun_prop
      filter_upwards [hc.eventually_lt_const hlt] with q hq
      obtain ⟨h1, h2⟩ := abs_lt.1 hq
      rw [show round (p.2 - b) = round (q.2 - b) by
        rw [eq_comm, round_eq, Int.floor_eq_iff]; constructor <;> linarith]
    exact ((g.contMDiff.contDiff).comp (by fun_prop :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 - (round (p.2 - b) : ℝ)))).contDiffAt
      |>.congr_of_eventuallyEq hev
  have hg'per : ∀ p : ℝ × ℝ, g' (p.1, p.2 + 1) = g' p := fun p => by
    simp only [g']
    rw [show p.2 + 1 - b = p.2 - b + 1 by ring, round_add_one]
    push_cast
    ring_nf
  set χ := squareBump a b r hr
  have hsub : tsupport χ ⊆ S := tsupport_squareBump_subset hr
  let blend : ℝ × ℝ → E := fun p => (1 - χ p) • φ (f p) + χ p • g' p
  have hblend : ∀ p ∈ S, blend p ∈ Metric.ball (φ (f p)) ε ∩ T := fun p hp => by
    obtain ⟨h0, h1⟩ := squareBump_mem_Icc hr p
    exact ((convex_ball _ _).inter hT) ⟨Metric.mem_ball_self hε, hcS p hp⟩ (hg' p hp)
      (sub_nonneg.2 h1) h0 (sub_add_cancel _ _)
  let f' : ℝ × ℝ → M := fun p => if χ p = 0 then f p else φ.symm (blend p)
  have heq : ∀ p ∈ S, f' p = φ.symm (blend p) := fun p hp => by
    by_cases h : χ p = 0
    · simp [f', blend, h, φ.left_inv (hdom p hp).1]
    · exact if_neg h
  have hout : ∀ p, χ p = 0 → f' p = f p := fun p h => if_pos h
  have hev : ∀ p, p ∉ tsupport χ → f' =ᶠ[𝓝 p] f := fun p hp => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
    exact hout q (image_eq_zero_of_notMem_tsupport hq)
  have hon : ∀ p ∈ tsupport χ, ∀ᶠ q in 𝓝 p, f q ∈ (extChartAt I x).source ∧
      f' q = φ.symm (blend q) ∧ blend q ∈ φ.target := fun p hp => by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds (hdom p (hsub hp)).1)] with q hq
    by_cases h : χ q = 0
    · exact ⟨hq, by simp [f', blend, h, φ.left_inv hq], by simpa [blend, h] using φ.map_source hq⟩
    · exact ⟨hq, if_neg h, hball (hblend q (hsub (subset_closure h))).2⟩
  have hχ : ContDiff ℝ ∞ χ := contDiff_squareBump hr
  have hbc : ∀ p ∈ S, ContinuousAt blend p := fun p hp =>
    ((continuous_const.sub hχ.continuous).continuousAt.smul (hcc p hp)).add
      (hχ.continuous.continuousAt.smul (hg's p hp).continuousAt)
  have hsmooth : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ blend p → p ∈ tsupport χ →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f' p := fun p hp hps => by
    have hb : blend p ∈ φ.target := (hon p hps).self_of_nhds.2.2
    have := ((contMDiffOn_extChartAt_symm x) _ hb).comp p
      (hp.contMDiffWithinAt (s := {q | blend q ∈ φ.target})) fun q hq => hq
    exact (this.contMDiffAt ((hon p hps).mono fun q hq => hq.2.2)).congr_of_eventuallyEq
      ((hon p hps).mono fun q hq => hq.2.1)
  refine ⟨f', continuous_iff_continuousAt.2 fun p => ?_, fun s t => ?_, fun p hp => hout p ?_,
    fun p hp => ?_, fun p hp => ?_, fun p h1 h2 => ?_⟩
  · by_cases hp : p ∈ tsupport χ
    · have := ((continuousOn_extChartAt_symm x) _ (hon p hp).self_of_nhds.2.2).comp
        ((hbc p (hsub hp)).continuousWithinAt (s := {q | blend q ∈ φ.target})) fun q hq => hq
      exact (this.continuousAt ((hon p hp).mono fun q hq => hq.2.2)).congr
        ((hon p hp).mono fun q hq => hq.2.1.symm)
    · exact hf.continuousAt.congr (hev p hp).symm
  · have hχp : χ (s, t + 1) = χ (s, t) := periodic_squareBump hr s t
    have hfp : f (s, t + 1) = f (s, t) := hper s t
    simp only [f', blend, hχp, hfp, hg'per (s, t)]
  · by_contra h
    exact hp (hsub (subset_closure h))
  · by_cases h : χ p = 0
    · rw [hout p h]; exact hfO p hp
    have hpS := hsub (subset_closure h)
    obtain ⟨hd, hT'⟩ := hblend p hpS
    have := hεball (y := blend p - φ (f p)) (by
      rwa [dist_zero_right, ← dist_eq_norm]) p hp hpS (by simpa using hT')
    rw [heq p hpS]
    simpa using this
  · by_cases hps : p ∈ tsupport χ
    · refine hsmooth p (contMDiffAt_iff_contDiffAt.2 (((contDiffAt_const.sub hχ.contDiffAt).smul
        ?_).add (hχ.contDiffAt.smul (hg's p (hsub hps))))) hps
      exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by
        rw [← extChartAt_source I]; exact (hdom p (hsub hps)).1)).comp p hp)
    · exact hp.congr_of_eventuallyEq (hev p hps)
  · have hone : ∀ᶠ q in 𝓝 p, χ q = 1 := by
      filter_upwards [((isOpen_lt (f := fun q : ℝ × ℝ => |q.1 - a|) (g := fun _ => r) (by fun_prop)
        continuous_const).inter (isOpen_lt
          (f := fun q : ℝ × ℝ => |Real.sin (Real.pi * (q.2 - b))|) (g := fun _ => r) (by fun_prop)
          continuous_const)).mem_nhds (show p ∈ _ from ⟨h1, h2⟩)] with q hq
      exact squareBump_eq_one hr ⟨le_of_lt (α := ℝ) hq.1, le_of_lt (α := ℝ) hq.2⟩
    have hps : p ∈ tsupport χ := subset_closure (by
      show χ p ≠ 0
      rw [hone.self_of_nhds]; norm_num)
    refine hsmooth p (contMDiffAt_iff_contDiffAt.2 ((hg's p (hsub hps)).congr_of_eventuallyEq ?_))
      hps
    filter_upwards [hone] with q hq
    simp [blend, hq]

/-- Smoothing relative to a closed set. A continuous family of closed curves, smooth on an open
set `V` around a closed set `Z`, may be replaced by one with the same values on `Z` that is smooth
also at the times in `[A, B]`, with graph there in any given open set that contains the graph of
the first family. -/
theorem exists_smoothed_family_rel [FiniteDimensional ℝ E] (f : C(ℝ × ℝ, M))
    (hper : ∀ s, Periodic (fun t => f (s, t)) 1) {Z V : Set (ℝ × ℝ)} (hZ : IsClosed Z)
    (hV : IsOpen V) (hZV : Z ⊆ V) (hZper : ∀ p : ℝ × ℝ, (p.1, Int.fract p.2) ∈ Z ↔ p ∈ Z)
    (hsm : ∀ p ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p) {O : Set ((ℝ × ℝ) × M)} (hO : IsOpen O)
    (hfO : ∀ p, (p, f p) ∈ O) (A B : ℝ) :
    ∃ g : ℝ × ℝ → M, Continuous g ∧ (∀ s, Periodic (fun t => g (s, t)) 1) ∧
      (∀ p ∈ Z, g p = f p) ∧ (∀ p ∈ Icc A B ×ˢ Icc 0 1, (p, g p) ∈ O) ∧
      (∀ p ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc A B → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p := by
  classical
  let K : Set (ℝ × ℝ) := (Icc A B ×ˢ Icc 0 1) \ V
  have hfk : ∀ (p : ℝ × ℝ) (k : ℤ), f (p.1, p.2 - k) = f p := fun p k => by
    simpa using (hper p.1).sub_int_mul_eq (x := p.2) k
  have hspot : ∀ x : K, ∃ ρ r : ℝ, 0 < r ∧ 2 * r ≤ 1 / 4 ∧
      Metric.ball (extChartAt I (f x.1) (f x.1)) ρ ∩ range I ⊆ (extChartAt I (f x.1)).target ∧
      ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r), f p ∈ chartBall I (f x.1) ρ ∧ p ∉ Z := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨ρ, hρ, hball⟩ := exists_convex_chart_ball (I := I) (f (a, b))
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1
      ((((isOpen_chartBall (I := I) (f (a, b)) ρ).preimage f.continuous).inter
        hZ.isOpen_compl).mem_nhds
        (show (a, b) ∈ f ⁻¹' chartBall I (f (a, b)) ρ ∩ Zᶜ from
          ⟨⟨mem_extChartAt_source _, Metric.mem_ball_self hρ⟩, fun h => hab.2 (hZV h)⟩))
    refine ⟨ρ, min δ (1 / 20) / 4, by positivity, by linarith [min_le_right δ (1 / 20)], hball,
      fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_dist_le hp
    obtain ⟨hp', hz⟩ := hδball (show (p.1, p.2 - k) ∈ Metric.ball (a, b) δ from
      hk.trans_lt (by linarith [min_le_left δ (1 / 20)]))
    refine ⟨hfk p k ▸ hp', fun hpZ => hz ?_⟩
    rw [← hZper (p.1, p.2 - k)]
    simpa [Int.fract_sub_intCast] using (hZper p).2 hpZ
  choose ρ r hr0 hr hball hval using hspot
  obtain ⟨all, hall⟩ := ((isCompact_Icc.prod isCompact_Icc).diff hV :
    IsCompact K).elim_finite_subcover
    (fun x : K => {p | |p.1 - x.1.1| < r x ∧ |Real.sin (Real.pi * (p.2 - x.1.2))| < r x})
    (fun x => (isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - x.1.1|) (g := fun _ => r x) (by fun_prop)
      continuous_const).inter (isOpen_lt
        (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - x.1.2))|) (g := fun _ => r x)
        (by fun_prop) continuous_const))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, by simp [hr0], by simp [hr0]⟩
  -- the values in the charts, and the given condition, as one open condition on a compact set
  let O' : Set ((ℝ × ℝ) × M) := {y | y.1.1 ∉ Icc A B ∨ y ∈ O} ∩ ⋂ x ∈ all,
    {y | y.1 ∉ periodicSquare x.1.1 x.1.2 (2 * r x) ∨ y.2 ∈ chartBall I (f x.1) (ρ x)}
  have hO' : IsOpen O' := ((isClosed_Icc.isOpen_compl.preimage
      (continuous_fst.comp continuous_fst)).union hO).inter
    (isOpen_biInter_finset fun x _ =>
      ((isClosed_periodicSquare _ _ _).isOpen_compl.preimage continuous_fst).union
        ((isOpen_chartBall _ _).preimage continuous_snd))
  set B₀ : Set (ℝ × ℝ) := Icc (A - 1) (B + 1) ×ˢ Icc 0 1
  have hrep : ∀ (x : K), ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r x),
      (p.1, Int.fract p.2) ∈ B₀ ∩ periodicSquare x.1.1 x.1.2 (2 * r x) := fun x p hp => by
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := x.2
    obtain ⟨h3, h4⟩ := abs_le.1 hp.1
    refine ⟨⟨⟨by linarith [hr x], by linarith [hr x]⟩, Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, hp.1, ?_⟩
    rw [show Real.pi * (Int.fract p.2 - x.1.2) =
        Real.pi * (p.2 - x.1.2) - ⌊p.2⌋ * Real.pi by rw [Int.fract]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    exact hp.2
  suffices key : ∀ part ⊆ all, ∃ g : ℝ × ℝ → M, Continuous g ∧
      (∀ s, Periodic (fun t => g (s, t)) 1) ∧ (∀ p ∈ Z, g p = f p) ∧ (∀ p ∈ B₀, (p, g p) ∈ O') ∧
      (∀ p ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p) ∧
      ∀ x ∈ part, ∀ p : ℝ × ℝ, |p.1 - x.1.1| < r x →
        |Real.sin (Real.pi * (p.2 - x.1.2))| < r x → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p by
    obtain ⟨g, hgc, hgper, hgf, hgO, hg1, hg2⟩ := key all subset_rfl
    refine ⟨g, hgc, hgper, hgf, fun p hp => ?_, hg1, fun p hp => ?_⟩
    · exact ((hgO p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).1).resolve_left
        (not_not.2 hp.1)
    have hq : ∀ q : ℝ × ℝ, q.1 = p.1 → q.2 = Int.fract p.2 →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g q → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p := fun q h1 h2 h => by
      obtain rfl : q = (p.1, Int.fract p.2) := Prod.ext h1 h2
      have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, z.2 - (⌊p.2⌋ : ℝ)) := by fun_prop
      refine (h.comp p hs.contMDiff.contMDiffAt).congr_of_eventuallyEq (.of_forall fun z => ?_)
      simpa using ((hgper z.1).sub_int_mul_eq (x := z.2) ⌊p.2⌋).symm
    refine hq (p.1, Int.fract p.2) rfl rfl ?_
    by_cases hpV : (p.1, Int.fract p.2) ∈ V
    · exact hg1 _ hpV
    obtain ⟨x, hx, h1, h2⟩ := mem_iUnion₂.1
      (hall (show (p.1, Int.fract p.2) ∈ K from
        ⟨⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hpV⟩))
    exact hg2 x hx _ h1 h2
  intro part
  induction part using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨f, f.continuous, hper, fun _ _ => rfl, fun p _ => ⟨.inr (hfO p),
      mem_iInter₂.2 fun x _ => ?_⟩, hsm, by simp⟩
    by_cases hp : p ∈ periodicSquare x.1.1 x.1.2 (2 * r x)
    exacts [.inr (hval x p hp).1, .inl hp]
  | insert x part _ ih =>
    intro hsub
    obtain ⟨hx, hpart⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨g, hg, hgper, hgf, hgO, hg1, hg2⟩ := ih hpart
    have hdom : ∀ p ∈ periodicSquare x.1.1 x.1.2 (2 * r x),
        g p ∈ chartBall I (f x.1) (ρ x) := fun p hp => by
      obtain ⟨hB', hp'⟩ := hrep x p hp
      have e : g (p.1, Int.fract p.2) = g p := by
        have := (hgper p.1).sub_int_mul_eq (x := p.2) ⌊p.2⌋
        rw [mul_one] at this
        rw [Int.fract, this]
      exact e ▸ (mem_iInter₂.1 (hgO _ hB').2 x hx).resolve_left (not_not.2 hp')
    obtain ⟨g', hg', hgper', hout, hgO', hkeep, hnew⟩ := exists_smoothing_step hg hgper
      (hr0 x) (hr x) (hball x) hdom (isCompact_Icc.prod isCompact_Icc) hO' hgO
    refine ⟨g', hg', hgper', fun p hp => (hout p fun h => (hval x p h).2 hp).trans (hgf p hp),
      hgO', fun p hp => hkeep p (hg1 p hp), fun y hy p h1 h2 => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hnew p h1 h2
    · exact hkeep p (hg2 y hy p h1 h2)

/-- A continuous family of closed curves, smooth near the times outside `[1/5, 4/5]`, is replaced
by a smooth one that agrees with it outside `[1/10, 9/10]`. -/
theorem exists_smoothed_family [FiniteDimensional ℝ E] (f : C(ℝ × ℝ, M))
    (hper : ∀ s, Periodic (fun t => f (s, t)) 1)
    (hsm : ∀ p : ℝ × ℝ, p.1 ∉ Icc (1 / 5) (4 / 5) → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s, Periodic (fun t => g (s, t)) 1) ∧
      ∀ p : ℝ × ℝ, p.1 ∉ Icc (1 / 10) (9 / 10) → g p = f p := by
  have hsub : Prod.fst ⁻¹' (Ioo (1 / 10 : ℝ) (9 / 10))ᶜ ⊆
      (Prod.fst ⁻¹' (Icc (1 / 5 : ℝ) (4 / 5))ᶜ : Set (ℝ × ℝ)) := fun p hp h =>
    hp ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨g, -, hgper, hgf, -, hgV, hgI⟩ := exists_smoothed_family_rel f hper
    (isOpen_Ioo.isClosed_compl.preimage continuous_fst)
    (isClosed_Icc.isOpen_compl.preimage continuous_fst) hsub (fun _ => Iff.rfl) hsm
    isOpen_univ (fun _ => mem_univ _) 0 1
  refine ⟨g, fun p => ?_, hgper, fun p hp => hgf p fun h => hp ⟨h.1.le, h.2.le⟩⟩
  by_cases hp : p.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)
  · exact hgI p ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · exact hgV p hp

end Canon.Skein
