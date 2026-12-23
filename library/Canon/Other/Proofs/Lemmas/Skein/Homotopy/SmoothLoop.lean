import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Smooth loops in every free homotopy class

The elements that a closed curve represents do not change under free homotopy. Every element of
the fundamental group is represented by a smooth curve of period one: a loop is cut into pieces
that each lie in a chart with convex image, and each piece is replaced by the segment in the chart,
traversed with all derivatives vanishing near the ends.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

section Transfer

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

private lemma homotopic_congr {a b a' b' : X} {p q : Path a b} {p' q' : Path a' b'}
    (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (h : p.Homotopic q) : p'.Homotopic q' := by
  obtain rfl : a = a' := by simpa using hp 0
  obtain rfl : b = b' := by simpa using hp 1
  rwa [← Path.ext (funext hp), ← Path.ext (funext hq)]

/-- The elements that a closed curve represents are unchanged by a free homotopy. -/
theorem LoopRepresents.of_homotopy {H : C(ℝ × ℝ, X)} (hper : ∀ s t, H (s, t + 1) = H (s, t))
    {g : FundamentalGroup X x₀} (h : LoopRepresents (fun t => H (0, t)) g) :
    LoopRepresents (fun t => H (1, t)) g := by
  obtain ⟨ℓ₀, p, hℓ, rfl⟩ := h
  let f : C(ℝ, X) := H.comp ⟨fun t => ((0 : ℝ), t), by fun_prop⟩
  let f' : C(ℝ, X) := H.comp ⟨fun t => ((1 : ℝ), t), by fun_prop⟩
  let F : f.Homotopy f' :=
    { toFun := fun x => H ((x.1 : ℝ), x.2)
      continuous_toFun := H.continuous.comp (by fun_prop)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let u : Path (0 : ℝ) 1 := ⟨⟨fun t => (t : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  let q : Path (H (0, 0)) (H (1, 0)) := F.evalAt 0
  let ℓ₁ : Path (H (1, 0)) (H (1, 0)) :=
    ⟨f'.comp ⟨Subtype.val, continuous_subtype_val⟩, by simp [f'], by simpa [f'] using hper 1 0⟩
  have hsq : (ℓ₀.trans q).Homotopic (q.trans ℓ₁) := by
    refine homotopic_congr (fun t => ?_) (fun t => ?_) (Path.Homotopic.map_trans_evalAt F u)
    · simp only [Path.trans_apply]
      split_ifs with ht
      · rw [hℓ]; rfl
      · exact (congrArg (fun y => H (_, y)) (zero_add (1 : ℝ)).symm).trans (hper _ 0)
    · simp only [Path.trans_apply]
      split_ifs with ht <;> rfl
  refine ⟨ℓ₁, p.trans q, fun t => rfl, ?_⟩
  congr 1
  have e := Path.Homotopic.Quotient.eq.2 hsq
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q)
      (Path.Homotopic.Quotient.mk ℓ₁), ← e,
    Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ℓ₀),
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end Transfer

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Around every point the extended chart has convex image on a neighbourhood. -/
lemma exists_convex_chart_ball (x : M) :
    ∃ ρ > 0, Metric.ball (extChartAt I x x) ρ ∩ range I ⊆ (extChartAt I x).target :=
  Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)

/-- A step from zero to one that is constant up to a third and from two thirds on. -/
def flatStep (u : ℝ) : ℝ := Real.smoothTransition (3 * u - 1)

/-- A loop is homotopic, through closed curves at its base point, to a smooth curve of period one
that rests at the base point near the integers. -/
theorem exists_smooth_loop_homotopy [IsManifold I ∞ M] {x₀ : M} (γ : Path x₀ x₀) :
    ∃ (f : ℝ → M) (r : ℝ) (F : C(ℝ × ℝ, M)), ContMDiff 𝓘(ℝ) I ∞ f ∧ Periodic f 1 ∧ 0 < r ∧
      (∀ (t : ℝ) (k : ℤ), |t - k| ≤ r → f t = x₀) ∧ (∀ s t, F (s, t + 1) = F (s, t)) ∧
      (∀ t, F (0, t) = γ.extend (Int.fract t)) ∧ (∀ t, F (1, t) = f t) ∧
      ∀ s, F (s, 0) = x₀ := by
  set Γ : ℝ → M := γ.extend ∘ Int.fract with hΓdef
  have hΓ : Continuous Γ :=
    ContinuousOn.comp_fract'' γ.continuous_extend.continuousOn (by simp)
  have hΓper : Periodic Γ 1 := fun t => by simp [Γ]
  choose ρ hρ hball using exists_convex_chart_ball (I := I) (M := M)
  let U : M → Set M := fun y => (extChartAt I y).source ∩
    extChartAt I y ⁻¹' Metric.ball (extChartAt I y y) (ρ y)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun y : M => Γ ⁻¹' U y)
    (fun y => (((continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      Metric.isOpen_ball)).preimage hΓ)
    fun t _ => mem_iUnion.2 ⟨Γ t, mem_extChartAt_source _, Metric.mem_ball_self (hρ _)⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := n + 1 with hNdef
  have hN : (0 : ℝ) < N := by simp [N]; positivity
  have hNδ : 1 / (N : ℝ) < δ := by simpa [N] using hn
  have : Nonempty M := ⟨x₀⟩
  choose! c hc using hleb
  -- the chart of a piece
  let κ : ℤ → M := fun k => c (((k % (N : ℤ) : ℤ) : ℝ) / N)
  have hκper : ∀ k, κ (k + N) = κ k := fun k => by simp [κ]
  have hpiece : ∀ (k : ℤ), ∀ t ∈ Icc ((k : ℝ) / N) ((k + 1) / N), Γ t ∈ U (κ k) := by
    intro k t ht
    set x : ℝ := ((k % (N : ℤ) : ℤ) : ℝ) / N
    have hNz : (0 : ℤ) < N := by simp [N]
    have hk : (k : ℝ) / N = x + ((k / (N : ℤ) : ℤ) : ℝ) := by
      simp only [x]
      have := Int.emod_add_mul_ediv k N
      field_simp
      exact_mod_cast this.symm
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg _ hNz.ne') hN.le, ?_⟩
      rw [div_le_one hN]
      exact_mod_cast (Int.emod_lt_of_pos k hNz).le
    have := hc x hx (show t - ((k / (N : ℤ) : ℤ) : ℝ) ∈ Metric.ball x δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 : ((k : ℝ) + 1) / N = (k : ℝ) / N + 1 / N := add_div _ _ _
      constructor <;> linarith [ht.1, ht.2])
    have e : Γ (t - ((k / (N : ℤ) : ℤ) : ℝ)) = Γ t := by
      simpa using hΓper.sub_int_mul_eq (x := t) (k / (N : ℤ))
    simpa [e, κ, x] using this
  -- the segments
  let φ : ℤ → M → E := fun k => extChartAt I (κ k)
  let line : ℤ → ℝ → E := fun k u =>
    (1 - flatStep u) • φ k (Γ (k / N)) + flatStep u • φ k (Γ ((k + 1) / N))
  have hmem : ∀ (k : ℤ), ∀ t ∈ Icc ((k : ℝ) / N) ((k + 1) / N),
      φ k (Γ t) ∈ Metric.ball (φ k (κ k)) (ρ (κ k)) ∩ range I := fun k t ht =>
    ⟨(hpiece k t ht).2, extChartAt_target_subset_range _
      ((extChartAt I (κ k)).map_source (hpiece k t ht).1)⟩
  have hconv : ∀ k, Convex ℝ (Metric.ball (φ k (κ k)) (ρ (κ k)) ∩ range I) := fun k =>
    (convex_ball _ _).inter I.convex_range
  have hσ : ∀ u, flatStep u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hle : ∀ k : ℤ, (k : ℝ) / N ≤ (k + 1) / N := fun k => by gcongr; linarith
  have hline : ∀ k u, line k u ∈ (extChartAt I (κ k)).target := fun k u => hball _ <|
    hconv k (hmem k _ ⟨le_rfl, hle k⟩) (hmem k _ ⟨hle k, le_rfl⟩) (by linarith [(hσ u).2]) (hσ u).1
      (sub_add_cancel _ _)
  let piece : ℤ → ℝ → M := fun k t => (extChartAt I (κ k)).symm (line k (N * t - k))
  let f : ℝ → M := fun t => piece ⌊N * t⌋ t
  -- near each parameter the curve is one piece
  have hlocal : ∀ (k : ℤ) (t : ℝ), (k : ℝ) - 1 / 3 < N * t → N * t < k + 1 →
      f t = piece k t := by
    intro k t h1 h2
    rcases le_or_gt (k : ℝ) (N * t) with h | h
    · simp only [f, Int.floor_eq_iff.2 ⟨h, h2⟩]
    · have hfl : ⌊(N : ℝ) * t⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩
      have e1 : flatStep (N * t - (k - 1)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have e0 : flatStep (N * t - k) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have hcast : (((k - 1 : ℤ) : ℝ) + 1) / N = k / N := by push_cast; ring
      simp only [f, hfl, piece, line, Int.cast_sub, Int.cast_one, e1, e0, sub_self, zero_smul,
        zero_add, one_smul, sub_zero, add_zero, φ, sub_add_cancel]
      rw [(extChartAt I (κ (k - 1))).left_inv, (extChartAt I (κ k)).left_inv]
      · exact (hpiece k _ ⟨le_rfl, hle k⟩).1
      · exact hcast ▸ (hpiece (k - 1) _ ⟨hle _, le_rfl⟩).1
  have hsm : ContMDiff 𝓘(ℝ) I ∞ f := fun t => by
    set k := ⌊(N : ℝ) * t⌋
    have hev : f =ᶠ[𝓝 t] piece k := by
      filter_upwards [(continuous_const_mul (N : ℝ)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (k : ℝ) - 1 / 3 < N * t by linarith [Int.floor_le ((N : ℝ) * t)])
          (Int.lt_floor_add_one ((N : ℝ) * t)))] with s hs using hlocal k s hs.1 hs.2
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hl : ContDiff ℝ ∞ fun s : ℝ => line k (N * s - k) := by
      have hs : ContDiff ℝ ∞ fun s : ℝ => flatStep (N * s - k) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact ((contDiff_const.sub hs).smul contDiff_const).add (hs.smul contDiff_const)
    exact (contMDiffOn_extChartAt_symm (κ k)).comp_contMDiff hl.contMDiff (fun s => hline k _) t
  have hfper : Periodic f 1 := fun t => by
    have e1 : ⌊(N : ℝ) * (t + 1)⌋ = ⌊(N : ℝ) * t⌋ + N := by
      rw [mul_add, mul_one, Int.floor_add_natCast]
    have e2 : ∀ z : ℝ, Γ (z + 1) = Γ z := hΓper
    simp only [f, piece, e1, hκper, line, φ]
    push_cast
    rw [show ((⌊(N : ℝ) * t⌋ : ℝ) + N) / N = ⌊(N : ℝ) * t⌋ / N + 1 by field_simp,
      show ((⌊(N : ℝ) * t⌋ : ℝ) + N + 1) / N = (⌊(N : ℝ) * t⌋ + 1) / N + 1 by field_simp; ring,
      e2, e2, show (N : ℝ) * (t + 1) - (⌊(N : ℝ) * t⌋ + N) = N * t - ⌊(N : ℝ) * t⌋ by ring]
  -- the straight homotopy from the loop
  let P : ℤ → ℝ × ℝ → E := fun k p =>
    (1 - (projIcc 0 1 zero_le_one p.1 : ℝ)) • φ k (Γ p.2) +
      (projIcc 0 1 zero_le_one p.1 : ℝ) • line k (N * p.2 - k)
  let Hf : ℝ × ℝ → M := fun p => (extChartAt I (κ ⌊N * p.2⌋)).symm (P ⌊N * p.2⌋ p)
  let strip : ℤ → Set (ℝ × ℝ) := fun k => {p | (k : ℝ) ≤ N * p.2 ∧ N * p.2 ≤ k + 1}
  have hstrip : ∀ k, ∀ p ∈ strip k, p.2 ∈ Icc ((k : ℝ) / N) ((k + 1) / N) := fun k p hp =>
    ⟨by rw [div_le_iff₀ hN]; linarith [hp.1], by rw [le_div_iff₀ hN]; linarith [hp.2]⟩
  have hPmem : ∀ k, ∀ p ∈ strip k, P k p ∈ (extChartAt I (κ k)).target := fun k p hp => by
    have hl : line k (N * p.2 - k) ∈ Metric.ball (φ k (κ k)) (ρ (κ k)) ∩ range I :=
      hconv k (hmem k _ ⟨le_rfl, hle k⟩) (hmem k _ ⟨hle k, le_rfl⟩)
        (by linarith [(hσ (N * p.2 - k)).2]) (hσ _).1 (sub_add_cancel _ _)
    exact hball _ (hconv k (hmem k _ (hstrip k p hp)) hl
      (by linarith [(projIcc (0 : ℝ) 1 zero_le_one p.1).2.2])
      (projIcc (0 : ℝ) 1 zero_le_one p.1).2.1 (sub_add_cancel _ _))
  have hPcont : ∀ k, ContinuousOn (fun p => (extChartAt I (κ k)).symm (P k p)) (strip k) := by
    intro k
    refine (continuousOn_extChartAt_symm (κ k)).comp ?_ (hPmem k)
    have hφ : ContinuousOn (fun p : ℝ × ℝ => φ k (Γ p.2)) (strip k) :=
      (continuousOn_extChartAt (κ k)).comp (hΓ.comp continuous_snd).continuousOn
        fun p hp => (hpiece k _ (hstrip k p hp)).1
    have hflat : Continuous flatStep := Real.smoothTransition.continuous.comp (by fun_prop)
    exact ((Continuous.continuousOn (by fun_prop)).smul hφ).add
      (Continuous.continuousOn (by fun_prop))
  have hagree : ∀ k, EqOn Hf (fun p => (extChartAt I (κ k)).symm (P k p)) (strip k) := by
    intro k p hp
    rcases eq_or_lt_of_le hp.2 with h | h
    · have hfl : ⌊(N : ℝ) * p.2⌋ = k + 1 := by
        rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
      have hp2 : p.2 = ((k : ℝ) + 1) / N := by field_simp; linarith
      have e0 : flatStep (N * p.2 - (k + 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have e1 : flatStep (N * p.2 - k) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp only [Hf, hfl, P, line, Int.cast_add, Int.cast_one, e0, e1, sub_self, zero_smul,
        zero_add, one_smul, sub_zero, add_zero, ← hp2, φ, ← add_smul, sub_add_cancel, one_smul]
      rw [(extChartAt I (κ (k + 1))).left_inv, (extChartAt I (κ k)).left_inv]
      · exact (hpiece k _ (hstrip k p hp)).1
      · exact (hpiece (k + 1) _ ⟨by push_cast; exact hp2.ge,
          hp2.le.trans (by push_cast; gcongr; linarith)⟩).1
    · simp only [Hf, Int.floor_eq_iff.2 ⟨hp.1, h⟩]
  have hHc : Continuous Hf := continuous_iff_continuousAt.2 fun p => by
    set k := ⌊(N : ℝ) * p.2⌋
    have hclosed : ∀ j : ℤ, IsClosed (strip j) := fun j =>
      (isClosed_le continuous_const (g := fun q : ℝ × ℝ => (N : ℝ) * q.2) (by fun_prop)).inter
        (isClosed_le (f := fun q : ℝ × ℝ => (N : ℝ) * q.2) (by fun_prop) continuous_const)
    refine (((hPcont (k - 1)).congr (hagree _)).union_of_isClosed ((hPcont k).congr (hagree _))
      (hclosed _) (hclosed _)).continuousAt ?_
    filter_upwards [(show Continuous fun q : ℝ × ℝ => (N : ℝ) * q.2 by fun_prop).continuousAt
      |>.preimage_mem_nhds (Ioo_mem_nhds
        (show (k : ℝ) - 1 < N * p.2 by linarith [Int.floor_le ((N : ℝ) * p.2)])
        (Int.lt_floor_add_one ((N : ℝ) * p.2)))] with q hq
    rcases le_or_gt (k : ℝ) (N * q.2) with h | h
    · exact .inr ⟨h, hq.2.le⟩
    · exact .inl ⟨by push_cast; exact hq.1.le, by push_cast; linarith⟩
  have hH0 : ∀ t, Hf (0, t) = Γ t := fun t => by
    have ht : (0, t) ∈ strip ⌊(N : ℝ) * t⌋ := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    simp only [Hf, P, φ, projIcc_left, sub_zero, one_smul, zero_smul, add_zero]
    exact (extChartAt I (κ ⌊(N : ℝ) * t⌋)).left_inv (hpiece _ _ (hstrip _ _ ht)).1
  have hH1 : ∀ t, Hf (1, t) = f t := fun t => by simp [Hf, P, f, piece]
  have hHper : ∀ s t, Hf (s, t + 1) = Hf (s, t) := fun s t => by
    have e1 : ⌊(N : ℝ) * (t + 1)⌋ = ⌊(N : ℝ) * t⌋ + N := by
      rw [mul_add, mul_one, Int.floor_add_natCast]
    have e2 : ∀ z : ℝ, Γ (z + 1) = Γ z := hΓper
    simp only [Hf, P, e1, hκper, line, φ]
    push_cast
    rw [show ((⌊(N : ℝ) * t⌋ : ℝ) + N) / N = ⌊(N : ℝ) * t⌋ / N + 1 by field_simp,
      show ((⌊(N : ℝ) * t⌋ : ℝ) + N + 1) / N = (⌊(N : ℝ) * t⌋ + 1) / N + 1 by field_simp; ring,
      e2, e2, e2, show (N : ℝ) * (t + 1) - (⌊(N : ℝ) * t⌋ + N) = N * t - ⌊(N : ℝ) * t⌋ by ring]
  have hΓ0 : Γ 0 = x₀ := by simp [Γ]
  refine ⟨f, 1 / (4 * N), ⟨Hf, hHc⟩, hsm, hfper, by positivity, fun t k ht => ?_, hHper,
    fun t => hH0 t, hH1, fun s => ?_⟩
  · rw [show f t = f (t - k) by simpa using (hfper.sub_int_mul_eq (x := t) k).symm]
    rw [le_div_iff₀ (by positivity)] at ht
    obtain ⟨h1, h2⟩ := abs_le.1 (show |(N : ℝ) * (t - k)| ≤ 1 / 4 by
      rw [abs_mul, abs_of_pos hN]; linarith)
    have e0 : flatStep (N * (t - k)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hlocal 0 (t - k) (by simp; linarith) (by simp; linarith)]
    simp only [piece, line, φ, Int.cast_zero, sub_zero, e0, one_smul, zero_smul, add_zero,
      zero_div]
    rw [(extChartAt I (κ 0)).left_inv, hΓ0]
    simpa using (hpiece 0 0 ⟨by simp, by simp⟩).1
  · have e0 : flatStep 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [ContinuousMap.coe_mk, Hf, P, line, φ, mul_zero, Int.floor_zero, Int.cast_zero,
      sub_zero, e0, one_smul, zero_smul, add_zero, zero_div, ← add_smul, sub_add_cancel]
    rw [(extChartAt I (κ 0)).left_inv, hΓ0]
    simpa using (hpiece 0 0 ⟨by simp, by simp⟩).1

/-- Every element of the fundamental group is represented by a smooth curve of period one. -/
theorem exists_smooth_loopRepresents [IsManifold I ∞ M] {x₀ : M} (g : FundamentalGroup M x₀) :
    ∃ f : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ f ∧ Periodic f 1 ∧ LoopRepresents f g := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath (.mk γ) = g :=
    Quotient.exists_rep g
  obtain ⟨f, r, F, hsm, hfper, -, -, hper, h0, h1, -⟩ := exists_smooth_loop_homotopy (I := I) γ
  have hΓ0 : γ.extend (Int.fract 0) = x₀ := by simp
  have hrep : LoopRepresents (fun t => γ.extend (Int.fract t))
      (FundamentalGroup.fromPath (.mk γ)) := by
    refine ⟨γ.cast hΓ0 hΓ0, (Path.refl x₀).cast rfl hΓ0, fun t => ?_, ?_⟩
    · rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [show t = 1 from Subtype.ext h]
        simp
      · simp [Int.fract_eq_self.2 ⟨t.2.1, h⟩]
    · congr 1
      refine Path.Homotopic.Quotient.eq.2 ?_
      exact homotopic_congr (p := γ) (q := ((Path.refl x₀).trans γ).trans (Path.refl x₀).symm)
        (fun _ => rfl) (fun _ => rfl)
        (Path.Homotopic.Quotient.eq.1 (by simp [Path.Homotopic.Quotient.mk_trans]))
  refine ⟨f, hsm, hfper, ?_⟩
  have := LoopRepresents.of_homotopy (H := F) hper (g := FundamentalGroup.fromPath (.mk γ))
    (by simpa only [h0] using hrep)
  simpa only [h1] using this

end Skein

end Canon
