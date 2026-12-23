import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep

/-!
# The start of walls out

Let a straight move start at the end of a contraction along the axis with its margins, over
intervals where its profile is a straight fold which does not rise at its inflection over the
centre.  Then the point of this height over the centre is avoided and surrounded by the
intervals, and with its sides the first member is between walls: all that walls out ask at the
start.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.startPoint`: **the point over the centre.**

## Main results

* `TangleGeneral.Higher.mem_of_deriv_nonpos_straightFold`: where a straight fold descends.
* `TangleGeneral.Higher.IsStraightFrame.inflected_centre`: the inflections are at the centres.
* `TangleGeneral.Higher.IsStraightFrame.critical_mem_window_start`: the critical values.
* `TangleGeneral.Higher.IsStraightFrame.isSurrounded_startPoint`: **it is surrounded.**
* `TangleGeneral.Higher.IsStraightFrame.walled_startPoint`: **the start is between walls.**
-/

open Matrix Set HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStraightFold spanFold)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **Between the inflection and a point where it does not rise a profile does not rise.** -/
theorem IsInflectedProfile.deriv_nonpos_of_mem_uIcc {μ : ℝ → ℝ} {x₀ X Y : ℝ}
    (h : IsInflectedProfile μ x₀) (hX : deriv μ X ≤ 0) (hY : Y ∈ uIcc x₀ X) : deriv μ Y ≤ 0 := by
  rcases le_total x₀ X with hle | hle
  · rw [uIcc_of_le hle] at hY
    exact (h.strictMonoOn_deriv.monotoneOn hY.1 hle hY.2).trans hX
  · rw [uIcc_of_ge hle] at hY
    obtain ⟨hm, he⟩ := h.mirror
    have := hm.strictMonoOn_deriv.monotoneOn (mem_Ici.2 (neg_le_neg hY.2))
      (mem_Ici.2 (neg_le_neg hle)) (neg_le_neg hY.1)
    rw [he, he, neg_neg, neg_neg] at this
    exact this.trans hX

section Fold

variable {P : Type} [TopologicalSpace P] {K : Fin 2 → ℕ} {D : MovingGrid P K} {μ : ℝ × P → ℝ}
  {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) {s : P} {x₀ : ℝ}
  (hi : IsInflectedProfile (fun X ↦ μ (X, s)) x₀)

include h hi in
/-- **The critical values of a straight fold are in the window**, when it does not rise at an
inflection in its span. -/
theorem critical_mem_window_straightFold
    (hx₀ : x₀ ∈ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s))
    (hd : deriv (fun x ↦ μ (x, s)) x₀ ≤ 0) {X : ℝ} (hX : deriv (fun x ↦ μ (x, s)) X = 0) :
    μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) := by
  have h₁ : p s < x₀ := lt_of_not_ge fun e ↦ (h.left s x₀ hx₀.1 e).2.not_ge hd
  have h₂ : x₀ < q s := lt_of_not_ge fun e ↦ (h.right s x₀ e hx₀.2).2.not_ge hd
  obtain ⟨e₁, e₂⟩ := h.deriv_ends s
  refine h.window s X ⟨le_of_not_gt fun e ↦ e₁.not_ge ?_, le_of_not_gt fun e ↦ e₂.not_ge ?_⟩ hX
  · exact hi.deriv_nonpos_of_mem_uIcc hX.le (Icc_subset_uIcc' ⟨e.le, h₁.le⟩)
  · exact hi.deriv_nonpos_of_mem_uIcc hX.le (Icc_subset_uIcc ⟨h₂.le, e.le⟩)

variable
  (hv : ∀ X, deriv (fun x ↦ μ (x, s)) X = 0 →
    μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s))
include h hi hv

/-- **Where a straight fold does not rise** it is between its first times, outside their
intervals, and its value in the window is outside those of the last time. -/
theorem mem_of_deriv_nonpos_straightFold {X : ℝ} (hX : deriv (fun x ↦ μ (x, s)) X ≤ 0) :
    (p s < X ∧ X < q s) ∧ (∀ j, X < D.lo 0 j s ∨ D.hi 0 j s < X) ∧
      μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) ∧
      ∀ j, μ (X, s) < D.lo 1 j s ∨ D.hi 1 j s < μ (X, s) := by
  obtain ⟨hp, hpq, hq⟩ := h.inside s
  obtain ⟨hl, -⟩ := h.left s (p s) hp le_rfl
  obtain ⟨hr, -⟩ := h.right s (q s) le_rfl hq
  have h₁ : p s < X := lt_of_not_ge fun e ↦ ((hi.rising_beyond hv).1 hl e).not_ge hX
  have h₂ : X < q s := lt_of_not_ge fun e ↦ ((hi.rising_beyond hv).2 hr e).not_ge hX
  refine ⟨⟨h₁, h₂⟩, fun j ↦ (h.first s j).symm.imp (fun e ↦ by linarith) fun e ↦ by linarith,
    hi.mem_of_deriv_nonpos hv hX, fun j ↦ ?_⟩
  by_contra e
  push Not at e
  exact (h.rise s X ⟨h₁.le, h₂.le⟩ j e).not_ge hX

/-- **The critical values are on the sides of the value at the inflection.** -/
theorem critical_side_straightFold {X : ℝ}
    (hX : deriv (fun x ↦ μ (x, s)) X = 0) (j : Fin (K 1 + 1)) :
    (μ (x₀, s) < D.lo 1 j s → μ (X, s) < D.lo 1 j s) ∧
      (D.hi 1 j s < μ (x₀, s) → D.hi 1 j s < μ (X, s)) := by
  have key : ∀ v, D.lo 1 j s ≤ v → v ≤ D.hi 1 j s → v ∉ uIcc (μ (x₀, s)) (μ (X, s)) := by
    intro v hv₁ hv₂ hmem
    obtain ⟨Y, hY, e⟩ := intermediate_value_uIcc (f := fun x ↦ μ (x, s))
      hi.contDiff.continuous.continuousOn hmem
    obtain ⟨-, -, -, h₄⟩ := mem_of_deriv_nonpos_straightFold h hi hv
      (hi.deriv_nonpos_of_mem_uIcc hX.le hY)
    dsimp only at e
    rcases h₄ j with e' | e' <;> linarith
  constructor <;> intro e
  · by_contra hle
    exact key _ le_rfl (D.lo_lt_hi 1 j s).le (Icc_subset_uIcc ⟨e.le, not_lt.1 hle⟩)
  · by_contra hle
    exact key _ (D.lo_lt_hi 1 j s).le le_rfl (Icc_subset_uIcc' ⟨not_lt.1 hle, e.le⟩)

end Fold

variable {k n i l : ℕ}

/-- **The point over the centre** of a frame, at the height of its profile. -/
def StraightFrame.startPoint (ax : Fin (k + n)) (F : StraightFrame k n i l)
    (b : Fin (k + (n + 1))) (s : ExtSimplex l) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (F.centre s.1) (F.profile (F.centre s.1 ax, s.1)) b

/-- Equal fields at two parameters have equal points there. -/
theorem StraightFrame.startPoint_congr {m : ℕ} {F : StraightFrame k n i l}
    {F' : StraightFrame k n i m} {s : ExtSimplex l} {s' : ExtSimplex m}
    (h : F.fixed s.1 = F'.fixed s'.1) (ax : Fin (k + n)) (b : Fin (k + (n + 1))) :
    F.startPoint ax b s = F'.startPoint ax b s' := by
  have e : F.centre s.1 = F'.centre s'.1 := congrArg (fun G ↦ G.centre 0) h
  have e' : F.profile (F.centre s.1 ax, s.1) = F'.profile (F'.centre s'.1 ax, s'.1) := by
    rw [← e]
    exact congrArg (fun G ↦ G.profile (F.centre s.1 ax, 0)) h
  simp only [startPoint, e'] at *
  rw [e]

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ b, IntSimplex (K' b) l}
  {ζ : (Fin (l + 1) → ℝ) → ℝ}
  (he : IsAlongEnd p σ ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
  (hζ : ∀ s : ExtSimplex l,
    ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
  (hm : ∀ s, HasAlongMargins p σ J ζ s)
  {t₁ t₂ : C(ExtSimplex l, ℝ)}
  (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
include h hax hn hR hp he hζ

/-- **Profiles which descend at their inflections have them at the centres**, when these are the
inflections of the values along the fold. -/
theorem IsStraightFrame.inflected_centre
    (hinfl : ∀ s : ExtSimplex l, IsFoldInflection σ s (ζ s.1))
    (hdesc : ∀ s : ExtSimplex l, ∃ x₀, IsInflectedProfile (fun x ↦ F.profile (x, s.1)) x₀ ∧
      deriv (fun x ↦ F.profile (x, s.1)) x₀ ≤ 0) (s : ExtSimplex l) :
    IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
      deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0 := by
  obtain ⟨D, ψ, G, sg, g, hprof, hcax, -⟩ := h.exists_startChart hax hn hR hp he (hζ s)
  obtain ⟨x₀, hx₀, hd⟩ := hdesc s
  have e : (fun Y ↦ foldValue σ (Y, s)) =ᶠ[nhds (ζ s.1)] fun Y ↦ F.profile (Y, s.1) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (hζ s).1 (hζ s).2) fun Y hY ↦ ?_
    obtain ⟨hY₁, hY₂⟩ := hprof Y hY
    have hmem : Y ∈ foldSet σ s := (mem_foldSet_iff hn g).2 hY₁
    show foldValue σ (Y, s) = F.profile (Y, s.1)
    rw [foldValue, dif_pos hmem]
    obtain ⟨-, h₁⟩ := (mem_foldPoints_iff hn g).1 (Set.Nonempty.some_mem hmem)
    rw [← h₁, hY₂]
    exact g.last_eq _ hY₁
  have e₂ := (hinfl s).2
  rw [e.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one] at e₂
  obtain rfl : x₀ = ζ s.1 :=
    hx₀.strictMono_deriv_deriv.injective (hx₀.inflection.trans e₂.symm)
  rw [hcax]
  exact ⟨hx₀, hd⟩

variable (hdown : ∀ s : ExtSimplex l,
  IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
    deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0)
include hμ hdown

/-- **The critical values of the start are in the window.** -/
theorem IsStraightFrame.critical_mem_window_start (s : ExtSimplex l) (Y : ℝ)
    (hY : deriv (fun x ↦ F.profile (x, s.1)) Y = 0) : F.profile (Y, s.1) ∈
      Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) := by
  obtain ⟨-, -, -, -, -, -, hcax, -⟩ := h.exists_startChart hax hn hR hp he (hζ s)
  exact critical_mem_window_straightFold hμ (hdown s).1 (hcax ▸ hζ s) (hdown s).2 hY

include hm

/-- **The point over the centre is avoided and surrounded**, when the axis over the span is in
the box, and it is between the first times of the fold. -/
theorem IsStraightFrame.isSurrounded_startPoint
    (hin : ∀ s : ExtSimplex l, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) s, (F.axisPoint ax 0 Y s.1, s) ∈ boxFamily J) :
    IsSurrounded (F.startPoint ax) J ∧ Avoids (F.startPoint ax (Fin.last (k + n)))
        (J (Fin.last (k + n))) ∧
      ∀ s, F.startPoint ax (axisDir k n) s ∈ Icc (t₁ s) (t₂ s) := by
  have hv := h.critical_mem_window_start hax hn hR hp he hζ hμ hdown
  have hax' : (ax.castSucc : Fin (k + (n + 1))) = axisDir k n :=
    Fin.ext (by simp [axisDir]; omega)
  have hcast : ∀ r : Fin (k + n), F.startPoint ax r.castSucc = fun s ↦ F.centre s.1 r := fun r ↦
    funext fun s ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ r
  have hlast : F.startPoint ax (Fin.last (k + n)) =
      fun s ↦ F.profile (F.centre s.1 ax, s.1) :=
    funext fun s ↦ Fin.snoc_last (α := fun _ ↦ ℝ) _ _
  have hmid := fun s ↦
    mem_of_deriv_nonpos_straightFold hμ (hdown s).1 (hv s) (hdown s).2
  have hbox : ∀ (s : ExtSimplex l) (r : Fin (k + n)),
      F.centre s.1 r ∈ Ioo ((J r.castSucc).a 0 s) ((J r.castSucc).b (Fin.last _) s) := by
    intro s r
    obtain ⟨⟨h₁, h₂⟩, -, hwin, -⟩ := hmid s
    have hY : F.centre s.1 ax ∈
        spanFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) s := by
      intro b
      fin_cases b
      · exact ⟨(hμ.inside s).1.trans h₁, h₂.trans (hμ.inside s).2.2⟩
      · exact hwin
    have := hin s _ hY r.castSucc
    simp only [StraightFrame.axisPoint, sub_self, zero_div, zero_smul, add_zero] at this
    simpa using this
  refine ⟨⟨fun b ↦ ?_, fun b hb s j ↦ ?_, fun b hb s ↦ ?_⟩, fun s j ↦ ?_, fun s ↦ ?_⟩
  · induction b using Fin.lastCases with
    | last =>
      show Continuous (F.startPoint ax (Fin.last (k + n)))
      rw [hlast]
      exact h.contDiff_profile.continuous.comp
        (((continuous_apply ax).comp (h.contDiff_centre.continuous.comp
          continuous_subtype_val)).prodMk continuous_subtype_val)
    | cast r =>
      rw [hcast]
      exact (continuous_apply r).comp (h.contDiff_centre.continuous.comp continuous_subtype_val)
  · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 hb
    rw [hcast]
    rcases eq_or_ne r ax with rfl | hr
    · obtain ⟨-, hout, -, -⟩ := hmid s
      revert j
      rw [hax']
      exact fun j ↦ hout j
    · refine h.centre_avoid hax hn hR hp he (hζ s) (hm s) ?_ j
      have := Fin.val_ne_of_ne hr
      exact Fin.lt_def.2 (by simp [axisDir]; omega)
  · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 hb
    rw [hcast]
    exact hbox s r
  · rw [hlast]
    exact (hmid s).2.2.2 j
  · rw [← hax', hcast]
    exact Ioo_subset_Icc_self (hmid s).1

/-- **The start of walls out**: with the sides of the point over the centre the first member is
between walls within a window which covers the intervals. -/
theorem IsStraightFrame.walled_startPoint
    (hin : ∀ s : ExtSimplex l, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) s, (F.axisPoint ax 0 Y s.1, s) ∈ boxFamily J)
    (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
    {W : AxisWindow (ExtSimplex l)} {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N)
    (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s)
    (hC : CoversBox p J W N M) (s : ExtSimplex l) :
    let side := (outPlaces p (F.startPoint ax) J hN hM hN₀ hM₀).side
    let M₀ := (h.saddlePath hax hn hR hRc).member (s, (0 : unitInterval))
      (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s
    IsWalledFold side M₀ ∧
      ∃ B₀, IsWalled p side B₀ M₀ ∧ W.left s ≤ B₀.left ∧ B₀.right ≤ W.right s := by
  intro side M₀
  have hv := h.critical_mem_window_start hax hn hR hp he hζ hμ hdown
  have hax' : (ax.castSucc : Fin (k + (n + 1))) = axisDir k n :=
    Fin.ext (by simp [axisDir]; omega)
  obtain ⟨hs, hlast, hmid⟩ :=
    h.isSurrounded_startPoint hax hn hR hp he hζ hm hμ hdown hin
  have hside : ∀ b, ∀ j, (side b j = true → F.startPoint ax b s < (J b).a j s) ∧
      (side b j = false → (J b).b j s < F.startPoint ax b s) := fun b j ↦ by
    rcases eq_or_ne b (Fin.last (k + n)) with rfl | hb
    · exact hlast.sideOf_spec (hs.continuous _) s j
    · exact (hs.avoids b hb).sideOf_spec (hs.continuous b) s j
  have hprofile : M₀.profile = fun X ↦ F.profile (X, s.1) := funext fun X ↦ by
    show F.profileAt ((0 : unitInterval) : ℝ) X s.1 = _
    simp [StraightFrame.profileAt, pieceClock_zero]
  refine ⟨⟨fun r hr j X ↦ ?_, fun X hX j ↦ ?_⟩, ?_⟩
  · obtain rfl : r = ax := Fin.ext (by omega)
    obtain ⟨hp₁, hpq, hq⟩ := hμ.inside s
    obtain ⟨hl, -⟩ := hμ.left s (t₁ s) hp₁ le_rfl
    obtain ⟨hr', -⟩ := hμ.right s (t₂ s) le_rfl hq
    have hb := (hdown s).1.beyond (p := t₁ s) (q := t₂ s) (X := X) (hv s)
    have hm' := hmid s
    rw [← hax'] at hm'
    have hfirst : ∀ j, (J r.castSucc).b j s ≤ t₁ s ∨ t₂ s ≤ (J r.castSucc).a j s := by
      rw [hax']
      exact fun j ↦ hμ.first s j
    have hjlt := (J r.castSucc).lt j s
    rw [hprofile]
    refine ⟨fun e hX ↦ ?_, fun e hX ↦ ?_⟩
    · rcases hfirst j with e' | e'
      · linarith [(hside _ j).1 e, hm'.1]
      · exact hb.2 hr' (e'.trans hX)
    · rcases hfirst j with e' | e'
      · exact hb.1 hl (hX.trans e')
      · linarith [(hside _ j).2 e, hm'.2]
  · rw [hprofile] at hX ⊢
    have hval : F.startPoint ax (Fin.last (k + n)) s = F.profile (F.centre s.1 ax, s.1) :=
      Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    have hc := critical_side_straightFold hμ (hdown s).1 (hv s) hX j
    exact ⟨fun e ↦ hc.1 (hval ▸ (hside _ j).1 e), fun e ↦ hc.2 (hval ▸ (hside _ j).2 e)⟩
  · obtain ⟨B, hB, hl, hr⟩ := h.exists_isWalled_start hax hn hR hp he (hζ s) hRc (hm s)
      (side := side) fun r hr j ↦ by
        have := hside r.castSucc j
        rwa [show F.startPoint ax r.castSucc s = F.centre s.1 r from
          Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ r] at this
    have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last hn
    have hrad : outRadius p N M (axisDir k n) s = M s := by
      rw [← hax']
      have h' : ¬((ax : ℕ) < k ∨ (ax : ℕ) + p + 1 < k + n) := by omega
      simp [outRadius, outPiece, h', hax]
    refine ⟨B, hB, ?_, ?_⟩
    · rw [hl]
      linarith [hC.left s, hC.below _ hne s]
    · rw [hr]
      linarith [hC.right s, hC.above _ hne s]

end TangleGeneral.Higher
