import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GatedSite
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.PlateauMoves

/-!
# Levels of a gated site

Between two admissible levels of a gated site the value does not change: the data slide to a
straight configuration over the whole interval, whose places and turns do not matter.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}

/-- An upright part across a strand has whole turns. -/
lemma exists_turns_of_exp {L : ℂ} {W : ℂ} (h : Complex.exp L = W) (hre : W.re = 0)
    (him : 0 < W.im) : ∃ k : ℤ, L.im = π / 2 + 2 * π * k := by
  have hW : Complex.exp L = Complex.exp (Real.log W.im + (π / 2 : ℝ) * Complex.I) := by
    rw [h, Complex.exp_add]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp, Real.exp_log him]
    apply Complex.ext <;> simp [hre]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hW
  refine ⟨k, ?_⟩
  rw [hk]
  simp
  ring

namespace GatedSite

variable (T : GatedSite b e N)

/-- Slide data with constant targets and turns. -/
def straight (β : ℝ → ℝ) (q : Fin N → ℂ) (k : Fin N → ℤ) : SlideData N :=
  ⟨β, fun j _ => q j, fun j _ => 2 * π * k j⟩

/-- Where the cut-off is one the data are the targets, turned upright. -/
lemma slid_of_one {σ : SlideData N} {x : ℝ} (hx : x ∈ Icc T.a' T.c') (hw : σ.weight x = 1)
    (j : Fin N) : (T.slid σ).coordsAt j x =
      ((x, σ.target j x), GraphData.turnedUp (σ.angle j x)) := by
  simp [GraphData.coordsAt, slid, GraphData.patch_of_mem _ _ hx, GraphData.slidPlaces,
    GraphData.slidVectors, hw, GraphData.turnedUp_eq_exp]

/-- The slide depends on the slide data near the level only. -/
lemma coordsAt_slid_congr {σ τ : SlideData N} {x : ℝ} (j : Fin N) (hw : σ.weight =ᶠ[𝓝 x] τ.weight)
    (ht : σ.target j =ᶠ[𝓝 x] τ.target j) (ha : σ.angle j x = τ.angle j x) :
    (T.slid σ).coordsAt j x = (T.slid τ).coordsAt j x := by
  have hp : T.data.slidPlaces σ.weight σ.target j =ᶠ[𝓝 x]
      T.data.slidPlaces τ.weight τ.target j := by
    filter_upwards [hw, ht] with z hz hz'
    simp [GraphData.slidPlaces, hz, hz']
  by_cases hx : x ∈ Icc T.a' T.c'
  · simp [GraphData.coordsAt, slid, GraphData.patch_of_mem _ _ hx, GraphData.slidVectors,
      hp.self_of_nhds, hp.deriv_eq, hw.self_of_nhds, ha]
  · simp [GraphData.coordsAt, slid, GraphData.patch_of_notMem _ _ hx]

variable [Finite ι] [DecidableEq ι] {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {f : StatedTangle F → V}
  (hP : IsStepInvariant b f) (hS : IsSliceInvariant b f)
include hP

/-- Data admissible at a level have the value of their straightening there. -/
lemma value_straight {u v y : ℝ} (hu : T.a' < u) (hv : v < T.c') (hy : y ∈ Icc u v) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hmem : ∀ x, β x ∈ Icc (0 : ℝ) 1) (hout : ∀ x ∉ Icc u v, β x = 0)
    (hone : β y = 1) (h : T.data.IsAdmissibleLevel y) :
    ∃ k : Fin N → ℤ, T.value hb f y T.data =
      T.value hb f y (T.slid (straight β (fun j => T.data.place j y) k)) := by
  have hya : y ∈ Icc T.a' T.c' := ⟨hu.le.trans hy.1, hy.2.trans hv.le⟩
  have hk : ∀ j, ∃ k : ℤ, (T.lift j y).im = π / 2 + 2 * π * k := fun j => by
    obtain ⟨h₁, h₂, h₃⟩ := h.upright j
    refine exists_turns_of_exp (T.exp_lift j y ⟨T.lt_lower.le.trans hya.1,
      hya.2.trans T.lt_upper.le⟩) ?_ ?_ <;> simp [residual, h₁, h₂, h₃]
  choose k hk using hk
  refine ⟨k, ?_⟩
  have hfit : ∀ {γ : ℝ → ℝ}, ContDiff ℝ ∞ γ → (∀ x, γ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∉ Icc u v, γ x = 0) → T.Fits u v (straight γ (fun j => T.data.place j y) k) :=
    fun h₁ h₂ h₃ => ⟨h₁, fun _ => contDiff_const, fun _ => contDiff_const, h₂, h₃,
      fun j _ => T.place_mem j y hya⟩
  have h0 : T.slid (straight (fun _ => 0) (fun j => T.data.place j y) k) = T.data := by
    simp only [slid, GraphData.patch]
    congr 1 <;> funext j x <;> split_ifs with hx
    · exact (slid_agree (u := 1) (v := 0) (σ := straight (fun _ => 0) _ k) (fun _ _ => rfl) j hx
        (by simp)).1
    · rfl
    · exact (slid_agree (u := 1) (v := 0) (σ := straight (fun _ => 0) _ k) (fun _ _ => rfl) j hx
        (by simp)).2
    · rfl
  conv_lhs => rw [← h0]
  exact value_slid_eq hu hv hP (hfit contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩) fun _ _ => rfl)
    (hfit hβ hmem hout) hy hone h.heights fun j =>
      ⟨rfl, rfl, k j, rfl, .inr ⟨rfl, (h.upright j).1, hk j⟩⟩

include hS

/-- **Gated segment**: admissible levels of a gated site give one value. -/
theorem value_eq_of_gates {y y' : ℝ} (hyy : y < y') (hy : T.a' < y) (hy' : y' < T.c')
    (h : T.data.IsAdmissibleLevel y) (h' : T.data.IsAdmissibleLevel y') :
    T.value hb f y T.data = T.value hb f y' T.data := by
  obtain ⟨w, hw, hwa, hwc⟩ : ∃ w > (0 : ℝ), T.a' < y - 2 * w ∧ y' + 2 * w < T.c' := by
    refine ⟨min (y - T.a') (T.c' - y') / 3, by
      have := lt_min (sub_pos.2 hy) (sub_pos.2 hy')
      positivity, ?_, ?_⟩ <;>
      linarith [min_le_left (y - T.a') (T.c' - y'), min_le_right (y - T.a') (T.c' - y'),
        lt_min (sub_pos.2 hy) (sub_pos.2 hy')]
  set χ : ContDiffBump ((y + y') / 2) :=
    ⟨(y' - y) / 2 + w, (y' - y) / 2 + 2 * w, by linarith, by linarith⟩
  have hone : ∀ x ∈ Icc (y - w) (y' + w), χ x = 1 := fun x hx => χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -((y' - y) / 2 + w) ≤ x - (y + y') / 2 ∧ x - (y + y') / 2 ≤ (y' - y) / 2 + w
    constructor <;> linarith [hx.1, hx.2])
  have hout : ∀ x ∉ Icc (y - 2 * w) (y' + 2 * w), χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by
      show (y' - y) / 2 + 2 * w ≤ dist x ((y + y') / 2)
      rw [Real.dist_eq]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · linarith [neg_le_abs (x - (y + y') / 2)]
      · linarith [le_abs_self (x - (y + y') / 2)])
  have hmem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => ⟨χ.nonneg, χ.le_one⟩
  have hys : y ∈ Icc (y - 2 * w) (y' + 2 * w) := ⟨by linarith, by linarith⟩
  have hys' : y' ∈ Icc (y - 2 * w) (y' + 2 * w) := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := T.value_straight hP hwa hwc hys χ.contDiff hmem hout
    (hone y ⟨by linarith, by linarith⟩) h (hb := hb)
  obtain ⟨k', hk'⟩ := T.value_straight hP hwa hwc hys' χ.contDiff hmem hout
    (hone y' ⟨by linarith, by linarith⟩) h' (hb := hb)
  set q := fun j => T.data.place j y
  set q' := fun j => T.data.place j y'
  have hq : ∀ j, q j ∈ T.gate j := fun j => T.place_mem j y ⟨hy.le, by linarith⟩
  have hq' : ∀ j, q' j ∈ T.gate j := fun j => T.place_mem j y' ⟨by linarith, hy'.le⟩
  have hfit : ∀ {p : Fin N → ℂ}, (∀ j, p j ∈ T.gate j) → ∀ m : Fin N → ℤ,
      T.Fits (y - 2 * w) (y' + 2 * w) (straight χ p m) := fun hp _ =>
    ⟨χ.contDiff, fun _ => contDiff_const, fun _ => contDiff_const, hmem, hout, fun j _ => hp j⟩
  have hallow := (hfit hq k).allows hwa hwc
  rw [hk, hk', GraphSite.value_eq_of_levels T.toGraphSite hb hP hyy.le
    (T.lt_lower.le.trans hy.le) (hy'.le.trans T.lt_upper.le) hallow fun x hx => ?_]
  · let A : Plateau T.toGraphSite :=
      { data := T.slid (straight χ q k)
        allowed := hallow
        level := y'
        width := w
        width_pos := hw
        lower_mem := by linarith
        upper_mem := by linarith
        place := q
        flat := fun j x hx => by
          rw [T.slid_of_one ⟨by linarith [hx.1], by linarith [hx.2]⟩
            (hone x ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
          simp [straight, GraphData.turnedUp_two_pi]
        gate := T.gate
        place_mem := hq
        convex_gate := T.convex_gate
        disjoint_gate := T.disjoint_gate
        gate_height := T.gate_height }
    have hA := A.value_moved_eq hP hS (hb := hb) (q := q) (q' := q') hq hq' h.heights h'.heights 0
      (fun j => k' j - k j)
    rw [A.moved_self] at hA
    refine hA.trans ?_
    set τ : SlideData N := ⟨χ, A.movedPlace q',
      fun j x => 2 * π * k j + A.movedAngle (fun j => k' j - k j) j x⟩
    have hτ : T.Fits (y - 2 * w) (y' + 2 * w) τ :=
      ⟨χ.contDiff, (A.fits_moved hq' (fun j => k' j - k j)).contDiff_place,
        fun j => contDiff_const.add ((A.fits_moved hq' (fun j => k' j - k j)).contDiff_angle j),
        hmem, hout, fun j x => by
          have hb' := plateauBump_mem y' w x
          convert T.convex_gate j (hq j) (hq' j) (by linarith [hb'.2] : 0 ≤ 1 - plateauBump y' w x)
            hb'.1 (by ring) using 1
          simp only [τ, Plateau.movedPlace, A]
          module⟩
    have hext : ∀ j x, (A.moved q' fun j => k' j - k j).coordsAt j x =
        (T.slid τ).coordsAt j x := by
      intro j x
      by_cases hx : x ∈ Icc (y' - w) (y' + w)
      · rw [T.slid_of_one ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (hone x ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
        have hmem' : x ∈ Icc (A.level - A.width) (A.level + A.width) := hx
        simp [GraphData.coordsAt, Plateau.moved, Plateau.put, GraphData.patch_of_mem _ _ hmem',
          GraphData.ofAngle, τ, GraphData.turnedUp_two_pi_add]
      · have hmem' : x ∉ Icc (A.level - A.width) (A.level + A.width) := hx
        have hz : ∀ z ∉ Icc (y' - w) (y' + w), plateauBump y' w z = 0 := fun z hz =>
          plateauBump_eq_zero hw fun hm => hz ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hL : (A.moved q' fun j => k' j - k j).coordsAt j x = A.data.coordsAt j x := by
          simp [GraphData.coordsAt, Plateau.moved, Plateau.put,
            GraphData.patch_of_notMem _ _ hmem']
        rw [hL]
        refine T.coordsAt_slid_congr j .rfl ?_ ?_
        · filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hx] with z hz'
          simp [τ, straight, Plateau.movedPlace, A, hz z hz']
        · simp [τ, straight, Plateau.movedAngle, A, hz x hx]
    have hext' : (A.moved q' fun j => k' j - k j) = T.slid τ := by
      have hp := fun j x => congrArg (fun q => q.1.2) (hext j x)
      have hv := fun j x => congrArg Prod.snd (hext j x)
      cases hM : A.moved q' fun j => k' j - k j
      cases hT : T.slid τ
      simp only [hM, hT, GraphData.coordsAt] at hp hv
      congr <;> funext j x
      exacts [hp j x, hv j x]
    show T.value hb f y' (A.moved q' fun j => k' j - k j) = _
    rw [hext']
    refine value_slid_eq hwa hwc hP hτ (hfit hq' k') hys'
      (hone y' ⟨by linarith, by linarith⟩) h'.heights fun j => ?_
    obtain ⟨h₁, h₂⟩ := A.moved_level q' (fun j => k' j - k j) j
    refine ⟨h₁, ?_, k' j, rfl, .inl (hone y' ⟨by linarith, by linarith⟩)⟩
    show 2 * π * k j + A.movedAngle _ j A.level = 2 * π * k' j
    rw [h₂]
    push_cast
    ring
  · have hc := fun j => T.slid_of_one (σ := straight χ q k) (x := x)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hone x ⟨by linarith [hx.1], by linarith [hx.2]⟩) j
    simp only [GraphData.coordsAt, straight, GraphData.turnedUp_two_pi, Prod.mk.injEq,
      true_and] at hc
    exact ⟨fun j => by simp [(hc j).2, straight], fun i j he => h.heights (by
      simpa [(hc i).1, (hc j).1, straight] using he)⟩

end GatedSite

end Canon.Skein
