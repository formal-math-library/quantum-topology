import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ChainCoordinate
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves

/-!
# Bending a straight segment in a chart off itself

In a chart of a surface that covers a box around the segment `[-1/6, 1/6]`, the move that pushes the
points over the segment sideways by a small function, less and less away from it, and fixes the
points outside the box.

## Main definitions

* `Canon.StringNet.IsChainChart`: charts covering a box.
* `Canon.StringNet.bendMove`: the move.

## Main results

* `Canon.StringNet.IsChainChart.isMoveFamily_bend`: the move is the end of a family of moves.
-/

open Set Function

noncomputable section

namespace Canon.StringNet

universe s

/-- The box of half-width `1/5` and half-height `δ` around `0`. -/
def chainBox (δ : ℝ) : Set ℂ := Icc (-(1 / 5)) (1 / 5) ×ℂ Icc (-δ) δ

/-- Membership of the box in coordinates. -/
theorem mem_chainBox {δ : ℝ} {w : ℂ} : w ∈ chainBox δ ↔ |w.re| ≤ 1 / 5 ∧ |w.im| ≤ δ := by
  simp [chainBox, Complex.mem_reProdIm, abs_le]

/-- A point of the segment is in the box. -/
theorem ofReal_mem_chainBox {δ x : ℝ} (hδ : 0 ≤ δ) (hx : |x| ≤ 1 / 6) : (x : ℂ) ∈ chainBox δ :=
  mem_chainBox.2 ⟨by simpa using hx.trans (by norm_num), by simpa using hδ⟩

variable {S : Type s} [TopologicalSpace S]

/-- A positive chart that covers the box of height `δ` and carries it into `V`. -/
structure IsChainChart (o : SurfaceOrientation S) (V : Set S) (R : OpenPartialHomeomorph ℂ S)
    (δ : ℝ) : Prop where
  /-- The box has positive height. -/
  pos : 0 < δ
  /-- The chart covers it. -/
  subset_source : chainBox δ ⊆ R.source
  /-- The chart is positive. -/
  positive : ∀ z ∈ R.source, o.IsPositiveAt R z
  /-- The box goes into `V`. -/
  mapsTo : MapsTo R (chainBox δ) V

/-- The map of the plane that pushes the segment `[-1/6, 1/6]` to the graph of `ε f`. -/
def bend (ε : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  z + ((ε * f z.re * max 0 (1 - |z.im| / (2 * ε)) : ℝ) : ℂ) * Complex.I

/-- The move of the surface that is `bend` in the chart `R`. -/
def bendMove (R : OpenPartialHomeomorph ℂ S) (ε : ℝ) (f : ℝ → ℝ) : S → S :=
  chartTransfer R (bend ε f)

variable {ε δ : ℝ} {f : ℝ → ℝ}

/-- A point of the segment goes to the graph. -/
theorem bend_ofReal (x : ℝ) : bend ε f x = ⟨x, ε * f x⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [bend]

/-- A point that is moved lies over the segment, near it. -/
theorem bend_eq_self (hε : 0 < ε) (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) {z : ℂ}
    (hz : 1 / 6 ≤ |z.re| ∨ 2 * ε ≤ |z.im|) : bend ε f z = z := by
  rcases hz with h | h
  · simp [bend, hf0 _ h]
  · have : max 0 (1 - |z.im| / (2 * ε)) = 0 := max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ (by linarith)]; linarith)
    simp [bend, this]

/-- The maps with a factor in front of the function form a continuous family. -/
theorem continuous_bend_smul (hf : Continuous f) {τ : ℝ → ℝ} (hτ : Continuous τ) :
    Continuous fun x : ℝ × ℂ => bend ε (fun y => τ x.1 * f y) x.2 := by
  unfold bend
  fun_prop

/-- Small pushes are injective. -/
theorem bend_injective (hε : 0 < ε) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Injective (bend ε f) := by
  intro z w h
  simp [bend, Complex.ext_iff] at h
  obtain ⟨hr, hi⟩ := h
  rw [hr] at hi
  refine Complex.ext hr ?_
  have key : |max 0 (1 - |z.im| / (2 * ε)) - max 0 (1 - |w.im| / (2 * ε))| ≤
      |z.im - w.im| / (2 * ε) := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show (1 - |z.im| / (2 * ε)) - (1 - |w.im| / (2 * ε)) = (|w.im| - |z.im|) / (2 * ε) by ring,
      abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub _ _
  by_contra hne
  have hpos : 0 < |z.im - w.im| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨f0, f1⟩ := hf1 w.re
  have hd : z.im - w.im = -(ε * f w.re *
      (max 0 (1 - |z.im| / (2 * ε)) - max 0 (1 - |w.im| / (2 * ε)))) := by linarith
  have : |z.im - w.im| ≤ |z.im - w.im| / 2 := by
    conv_lhs => rw [hd, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hε.le f0)]
    calc ε * f w.re * |max 0 (1 - |z.im| / (2 * ε)) - max 0 (1 - |w.im| / (2 * ε))|
        ≤ ε * 1 * (|z.im - w.im| / (2 * ε)) := by gcongr
      _ = |z.im - w.im| / 2 := by field_simp
  linarith

/-- Outside the box nothing is moved. -/
theorem bend_eq_self_of_notMem_box (hε : 0 < ε) (hδ : 2 * ε ≤ δ)
    (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) {z : ℂ} (hz : z ∉ chainBox δ) : bend ε f z = z := by
  refine bend_eq_self hε hf0 ?_
  by_contra h
  rw [not_or, not_le, not_le] at h
  exact hz (mem_chainBox.2 ⟨h.1.le.trans (by norm_num), h.2.le.trans hδ⟩)

variable {o : SurfaceOrientation S} {U Q : Set S} {R : OpenPartialHomeomorph ℂ S}

/-- In the chart the move is `bend`. -/
theorem bendMove_apply {z : ℂ} (hz : z ∈ R.source) : bendMove R ε f (R z) = R (bend ε f z) :=
  chartTransfer_apply R hz

/-- A point off the image of the box stays. -/
theorem bendMove_of_notMem (hε : 0 < ε) (hδ : 2 * ε ≤ δ) (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0)
    {x : S} (hx : x ∉ R '' chainBox δ) : bendMove R ε f x = x :=
  chartTransfer_of_notMem R (fun _ hz => bend_eq_self_of_notMem_box hε hδ hf0 hz) hx

/-- A point of the segment goes to the graph. -/
theorem IsChainChart.bendMove_ofReal {V : Set S} (hR : IsChainChart o V R δ) {x : ℝ}
    (hx : |x| ≤ 1 / 6) : bendMove R ε f (R x) = R ⟨x, ε * f x⟩ := by
  rw [bendMove_apply (hR.subset_source (ofReal_mem_chainBox hR.pos.le hx)), bend_ofReal]

variable [T2Space S]

/-- Growing pushes make a family of moves that fixes `Q`. -/
theorem IsChainChart.isMoveFamily_bend (hR : IsChainChart o (U \ Q) R δ) (hε : 0 < ε)
    (hδ : 2 * ε ≤ δ) (hf : Continuous f) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) :
    IsMoveFamily o U Q fun t => bendMove R ε fun x => max 0 (min t 1) * f x := by
  have hτ : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact exists_isMoveFamily_chartTransfer R hR.positive hR.subset_source
    (isCompact_Icc.reProdIm isCompact_Icc) hR.mapsTo.image_subset
    (continuous_bend_smul hf (τ := fun t => max 0 (min t 1)) (by fun_prop))
    (fun t => bend_injective hε fun x => ⟨mul_nonneg (hτ t).1 (hf1 x).1,
      mul_le_one₀ (hτ t).2 (hf1 x).1 (hf1 x).2⟩)
    (fun z => by simp [bend]) fun t z hz =>
      bend_eq_self_of_notMem_box hε hδ (fun x hx => by simp [hf0 x hx]) hz

/-- The push is a move that fixes `Q`. -/
theorem IsChainChart.isMove_bend (hR : IsChainChart o (U \ Q) R δ) (hε : 0 < ε)
    (hδ : 2 * ε ≤ δ) (hf : Continuous f) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hf0 : ∀ x, 1 / 6 ≤ |x| → f x = 0) : IsMove o U Q (bendMove R ε f) := by
  simpa using (hR.isMoveFamily_bend hε hδ hf hf1 hf0).isMove 1

end Canon.StringNet

end
