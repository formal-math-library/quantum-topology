import Canon.TangleGeneral.Higher.Proofs.Birth.FoldCurve
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StraightWalls

/-!
# Intervals moved out keep the fold of a straight member

On the way out to walls the intervals stay on their sides, the spans grow and those of the last
time stay.  A profile with one inflection and critical values in the window has left the window
beyond a straight fold for good, so over the moving intervals it is the same straight fold, its
span in the axis is the given one, and the axis over it stays in the box.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.rising_beyond`: past the window a profile keeps rising.
* `TangleGeneral.Higher.CoversBox.outIntervals_spec`: the moving intervals are outward.
* `TangleGeneral.Higher.isStraightFold_outward`: **straight folds stay.**
* `TangleGeneral.Higher.mem_boxFamily_outIntervals`: **so does the axis in the box.**
-/

open Set Function HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStraightFold IsStarFold spanFold)

noncomputable section

namespace TangleGeneral.Higher

/-- **Past the window a profile keeps rising**, on both sides. -/
theorem IsInflectedProfile.rising_beyond {μ : ℝ → ℝ} {x₀ lo hi u X : ℝ}
    (h : IsInflectedProfile μ x₀) (hv : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) :
    (μ u ≤ lo → X ≤ u → 0 < deriv μ X) ∧ (hi ≤ μ u → u ≤ X → 0 < deriv μ X) :=
  ⟨fun hu hX ↦ lt_of_not_ge fun e ↦
      ((h.beyond hv (q := X)).1 hu hX).not_gt (h.mem_of_deriv_nonpos hv e).1,
    fun hu hX ↦ lt_of_not_ge fun e ↦
      ((h.beyond hv (p := X)).2 hu hX).not_gt (h.mem_of_deriv_nonpos hv e).2⟩

section Fold

variable {P : Type} [TopologicalSpace P] {K : Fin 2 → ℕ} {D D' : MovingGrid P K} {μ : ℝ × P → ℝ}
  {p q : C(P, ℝ)}

/-- **Straight folds stay** when the intervals of the first time move outwards. -/
theorem isStraightFold_outward (h : IsStraightFold D μ p q)
    (hlast : ∀ s j, D'.lo 1 j s = D.lo 1 j s ∧ D'.hi 1 j s = D.hi 1 j s)
    (hspan : ∀ s, D'.lo 0 0 s ≤ D.lo 0 0 s ∧ D.hi 0 (Fin.last _) s ≤ D'.hi 0 (Fin.last _) s)
    (hside : ∀ s j, D'.hi 0 j s ≤ p s ∨ q s ≤ D'.lo 0 j s)
    (hi : ∀ s, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 →
      μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) :
    IsStraightFold D' μ p q ∧ ∀ s, spanFold D' μ s = spanFold D μ s := by
  have hl : ∀ s X, X ≤ p s → μ (X, s) ≤ D.lo 1 0 s ∧ 0 < deriv (fun x ↦ μ (x, s)) X := by
    intro s X hX
    obtain ⟨h₁, -⟩ := h.left s (p s) (h.inside s).1 le_rfl
    obtain ⟨x₀, hx₀⟩ := hi s
    exact ⟨((hx₀.beyond (hv s) (p := p s) (q := q s) (X := X))).1 h₁ hX,
      (hx₀.rising_beyond (hv s)).1 h₁ hX⟩
  have hr : ∀ s X, q s ≤ X →
      D.hi 1 (Fin.last _) s ≤ μ (X, s) ∧ 0 < deriv (fun x ↦ μ (x, s)) X := by
    intro s X hX
    obtain ⟨h₁, -⟩ := h.right s (q s) le_rfl (h.inside s).2.2
    obtain ⟨x₀, hx₀⟩ := hi s
    exact ⟨((hx₀.beyond (hv s) (p := p s) (q := q s) (X := X))).2 h₁ hX,
      (hx₀.rising_beyond (hv s)).2 h₁ hX⟩
  refine ⟨⟨h.smooth, h.third, fun s ↦ ⟨(hspan s).1.trans_lt (h.inside s).1, (h.inside s).2.1,
    (h.inside s).2.2.trans_le (hspan s).2⟩, hside, fun s X _ hX ↦ ?_, fun s X hX _ ↦ ?_,
    fun s X hX j hj ↦ h.rise s X hX j (by rwa [(hlast s j).1, (hlast s j).2] at hj),
    fun s X hX hd ↦ ?_⟩, fun s ↦ Set.ext fun X ↦ ?_⟩
  · rw [(hlast s 0).1]
    exact hl s X hX
  · rw [(hlast s _).2]
    exact hr s X hX
  · rw [(hlast s 0).1, (hlast s _).2]
    exact h.window s X hX hd
  · constructor <;> intro hX r <;> fin_cases r
    · have h₁ : D.lo 1 0 s < μ (X, s) ∧ μ (X, s) < D.hi 1 (Fin.last _) s := by
        obtain ⟨e₁, e₂⟩ := hX 1
        exact ⟨(hlast s 0).1.symm.trans_lt e₁, e₂.trans_eq (hlast s _).2⟩
      refine ⟨(h.inside s).1.trans ?_, lt_trans ?_ (h.inside s).2.2⟩
      · exact lt_of_not_ge fun e ↦ (hl s X e).1.not_gt h₁.1
      · exact lt_of_not_ge fun e ↦ (hr s X e).1.not_gt h₁.2
    · exact ⟨(hlast s 0).1.symm.trans_lt (hX 1).1, (hX 1).2.trans_eq (hlast s _).2⟩
    · exact ⟨(hspan s).1.trans_lt (hX 0).1, (hX 0).2.trans_le (hspan s).2⟩
    · exact ⟨(hlast s 0).1.trans_lt (hX 1).1, (hX 1).2.trans_eq (hlast s _).2.symm⟩

end Fold

variable {k n l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ}
  {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  {W : AxisWindow (ExtSimplex l)} {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N)
  (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s)
  (w : Fin (l + 1) → ℝ)

/-- **The moving intervals are outward**: their ends go away from the point on their sides. -/
theorem CoversBox.outIntervals_spec (hC : CoversBox p J W N M) (h : IsSurrounded c J)
    (i : Fin (k + (n + 1))) (s : ExtSimplex l) :
    let J' := outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i
    (J'.a 0 s ≤ (J i).a 0 s ∧ (J i).b (Fin.last _) s ≤ J'.b (Fin.last _) s) ∧
      ∀ j, (sideOf (c i) (J i) j = true → (J i).a j s ≤ J'.a j s) ∧
        (sideOf (c i) (J i) j = false → J'.b j s ≤ (J i).b j s) := by
  intro J'
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · simp [J', outIntervals]
  have ho := hC.isOutward hN hM hN₀ hM₀ h s
  obtain ⟨hθ₀, hθ₁⟩ : outTime (k := k) p w i s ∈ Icc (0 : ℝ) 1 := pieceClock_mem _ _
  have e : ∀ j, J'.a j s = (1 - outTime p w i s) * (J i).a j s + outTime p w i s *
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).a j s ∧
      J'.b j s = (1 - outTime p w i s) * (J i).b j s + outTime p w i s *
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).b j s := fun j ↦ by
    obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hi j s
    rw [ea, eb]
    exact outIntervals_apply p _ J w hi j s
  refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
  · rw [(e 0).1]
    nlinarith [mul_le_mul_of_nonneg_left (ho.span i).1 hθ₀]
  · rw [(e _).2]
    nlinarith [mul_le_mul_of_nonneg_left (ho.span i).2 hθ₀]
  · rw [(e j).1]
    nlinarith [mul_le_mul_of_nonneg_left (ho.up i j hj) hθ₀]
  · rw [(e j).2]
    nlinarith [mul_le_mul_of_nonneg_left (ho.down i j hj) hθ₀]

/-- **The straight fold of a profile stays** while the intervals move out, with the same span,
when the point on the axis lies between its first times. -/
theorem CoversBox.isStraightFold_outIntervals (hC : CoversBox p J W N M) (h : IsSurrounded c J)
    {μ : ℝ × ExtSimplex l → ℝ} {t t' : C(ExtSimplex l, ℝ)}
    (hμ : IsStraightFold (lastTwoIntervals J) μ t t')
    (hc : ∀ s, c (axisDir k n) s ∈ Icc (t s) (t' s)) (hpos : 0 < n)
    (hi : ∀ s, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈
      Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s)) :
    let J' := outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w
    IsStraightFold (lastTwoIntervals J') μ t t' ∧
      ∀ s, spanFold (lastTwoIntervals J') μ s = spanFold (lastTwoIntervals J) μ s := by
  intro J'
  have hne : axisDir k n ≠ Fin.last (k + n) := fun e ↦ by
    have := Fin.ext_iff.1 e
    simp [axisDir] at this
    omega
  refine isStraightFold_outward hμ (fun s j ↦ ?_)
    (fun s ↦ (hC.outIntervals_spec hN hM hN₀ hM₀ w h _ s).1)
    (fun s j ↦ ?_) hi hv
  · show (J' (Fin.last (k + n))).a j s = _ ∧ (J' (Fin.last (k + n))).b j s = _
    simp only [J', outIntervals, if_true]
    exact ⟨rfl, rfl⟩
  · obtain ⟨-, hs⟩ := hC.outIntervals_spec hN hM hN₀ hM₀ w h (axisDir k n) s
    obtain ⟨h₁, h₂⟩ := (h.avoids _ hne).sideOf_spec (h.continuous _) s j
    show (J' (axisDir k n)).b j s ≤ t s ∨ t' s ≤ (J' (axisDir k n)).a j s
    cases hj : sideOf (c (axisDir k n)) (J (axisDir k n)) j
    · refine Or.inl (((hs j).2 hj).trans ((hμ.first s j).resolve_right fun e ↦ ?_))
      have := (J (axisDir k n)).lt j s
      exact ((hc s).2.trans e).not_gt (this.trans (h₂ hj))
    · refine Or.inr (le_trans ((hμ.first s j).resolve_left fun e ↦ ?_) ((hs j).1 hj))
      have := (J (axisDir k n)).lt j s
      exact (e.trans (hc s).1).not_gt ((h₁ hj).trans this)

/-- **A point of the box stays in the box** while the intervals move out. -/
theorem mem_boxFamily_outIntervals (hC : CoversBox p J W N M) (h : IsSurrounded c J)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l} (hy : (y, s) ∈ boxFamily J) :
    (y, s) ∈ boxFamily (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w) := fun i ↦
  Ioo_subset_Ioo (hC.outIntervals_spec hN hM hN₀ hM₀ w h i s).1.1
    (hC.outIntervals_spec hN hM hN₀ hM₀ w h i s).1.2 (hy i)

end TangleGeneral.Higher
