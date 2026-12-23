import Canon.Other.Proofs.Lemmas.Skein.Bigon.RightTurn

/-!
# The curves of a finger in a slot

At a slot on the side of its arms a finger that crosses the cut is two straight arms, on the other
side a cap with both ends on the edge; one that stops short of the cut turns back before the edge.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet rightHeight graphCurve uCurve)

/-- The two straight arms of a finger at a slot. -/
def fingerArms (bl bt : ℝ) : Fin 2 → StripCurve :=
  ![graphCurve (fun _ => -(1 / 4)) fun _ => bl, graphCurve (fun _ => 1 / 4) fun _ => bt]

/-- The cap of a finger that crosses to the other side. -/
def fingerCap (bl bt : ℝ) : StripCurve :=
  uCurve (fun v => 1 / 2 - v ^ 2 / 2) (fun v => turnWidth (2 * v))
    fun v => rightHeight bl bt (turnWidth (2 * v))

/-- A finger that stops short of the edge. -/
def fingerBend (bl bt : ℝ) : StripCurve :=
  uCurve (fun v => 1 / 2 + v ^ 2 / 2) (fun v => turnWidth (2 * v))
    fun v => rightHeight bl bt (turnWidth (2 * v))

/-- The parameter interval of a curve run from `-1` to `1`. -/
lemma exists_uCurve_time {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 = v :=
  ⟨(v + 1) / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, by ring⟩

/-- The coordinates of one arc. -/
lemma coordSet_single (a : StripCurve) :
    coordSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) = a.coord '' Icc 0 1 := by
  simp [coordSet, iUnion_const]

/-- The coordinates of two arcs. -/
lemma coordSet_pair (a c : StripCurve) :
    coordSet (fun i : Fin 0 => i.elim0) ![a, c] = a.coord '' Icc 0 1 ∪ c.coord '' Icc 0 1 := by
  ext q
  simp [coordSet, Fin.exists_fin_two]

variable {bl bt : ℝ}

/-- The coordinates of an arm. -/
lemma fingerArms_coord (bl bt : ℝ) (i : Fin 2) (t : ℝ) :
    (fingerArms bl bt i).coord t = (t, ![-(1 / 4), 1 / 4] i, ![bl, bt] i) := by
  fin_cases i <;> rfl

/-- The ends of a cap on the edge. -/
lemma fingerCap_coord_end (bl bt : ℝ) :
    (fingerCap bl bt).coord 0 = (0, -(1 / 4), bl) ∧
      (fingerCap bl bt).coord 1 = (0, 1 / 4, bt) := by
  norm_num [StripCurve.coord, fingerCap, uCurve, turnWidth_of_le, turnWidth_of_ge, rightHeight]
  constructor <;> ring

/-- A finger that stops short of the edge does not meet it. -/
lemma fingerBend_x_pos (bl bt t : ℝ) : 0 < (fingerBend bl bt).x t := by
  show 0 < 1 / 2 + (2 * t - 1) ^ 2 / 2
  positivity

/-- The turn of a finger, at the sign `σ` and with both ends at `e`, is an arc. -/
lemma isArc_fingerTurn (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {σ e : ℝ} (hσ : σ * σ = 1) (he : e = 1 / 2 + σ / 2) :
    (uCurve (fun v => 1 / 2 + σ * v ^ 2 / 2) (fun v => turnWidth (2 * v))
      fun v => rightHeight bl bt (turnWidth (2 * v))).IsArc := by
  have hY : ContDiff ℝ ∞ fun v : ℝ => turnWidth (2 * v) :=
    contDiff_turnWidth.comp (contDiff_const.mul contDiff_id)
  have hX : ∀ s, deriv (fun v : ℝ => 1 / 2 + σ * v ^ 2 / 2) s = σ * s := fun s => by
    refine
      ((((hasDerivAt_id' s).pow 2).const_mul σ).div_const 2 |>.const_add (1 / 2)).deriv.trans ?_
    ring
  have hσ' := mul_self_eq_one_iff.1 hσ
  have h : Bigon.IsUShape (1 / 4) σ e (fun v => 1 / 2 + σ * v ^ 2 / 2)
      (fun v => turnWidth (2 * v)) fun v => rightHeight bl bt (turnWidth (2 * v)) := by
    refine ⟨⟨by fun_prop, hY, contDiff_const.add (contDiff_const.mul hY)⟩,
      ⟨by rw [he]; ring, by rw [he]; ring⟩, fun s hs => ?_,
      fun s _ => Bigon.rightHeight_mem hl ht (abs_turnWidth_le _), fun s _ => ?_, fun s hs => ?_,
      fun s _ hs => ?_⟩
    · have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      rcases hσ' with rfl | rfl <;> constructor <;> nlinarith
    · rw [Bigon.deriv_comp_scale contDiff_turnWidth]
      exact mul_nonneg (by norm_num) (deriv_turnWidth_nonneg _)
    · rw [Bigon.deriv_comp_scale contDiff_turnWidth]
      refine mul_pos (by norm_num) (deriv_turnWidth_pos ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [hX, show σ * (s * (σ * s)) = σ * σ * (s * s) by ring, hσ, one_mul]
      exact mul_self_pos.2 (fun h0 => by rw [h0, abs_zero] at hs; norm_num at hs)
  refine h.isArc ⟨by norm_num, by norm_num⟩ ?_ ?_
  · rcases hσ' with rfl | rfl <;> norm_num [he]
  · simp only [turnWidth_of_le (show 2 * (-1 : ℝ) ≤ -1 by norm_num),
      turnWidth_of_ge (show (1 : ℝ) ≤ 2 * 1 by norm_num), Bigon.rightHeight_bot,
      Bigon.rightHeight_top]
    exact hne

/-- The cap of a finger is a tangle in the slot. -/
lemma isStripTangle_fingerCap (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) :
    Bigon.IsStripTangle (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fingerCap bl bt := by
  refine Bigon.isStripTangle_single ?_
  have := isArc_fingerTurn (σ := -1) hl ht hne (by norm_num) rfl
  simpa only [fingerCap, neg_mul, one_mul, neg_div, ← sub_eq_add_neg] using this

/-- A finger that stops short of the edge is a tangle in the slot. -/
lemma isStripTangle_fingerBend (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) :
    Bigon.IsStripTangle (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fingerBend bl bt := by
  refine Bigon.isStripTangle_single ?_
  have := isArc_fingerTurn (σ := 1) hl ht hne (by norm_num) rfl
  simpa only [fingerBend, one_mul] using this

/-- The arms of a finger are a tangle in the slot. -/
lemma isStripTangle_fingerArms (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) :
    Bigon.IsStripTangle (fun i : Fin 0 => i.elim0) (fingerArms bl bt) := by
  have harc : ∀ y b : ℝ, b ∈ Ioo (0 : ℝ) 1 → (graphCurve (fun _ => y) fun _ => b).IsArc :=
    fun y b hb =>
    { smooth := ⟨contDiff_id, contDiff_const, contDiff_const⟩
      ends := fun c => by cases c <;> simp [graphCurve, endTime]
      interior := fun _ h => h
      height := fun _ _ => hb
      transverse := fun c => by simp [graphCurve]
      regular := fun _ _ => .inl (by simp [graphCurve])
      injective := fun _ _ _ _ e => congrArg Prod.fst e
      ends_ne := fun e => by simp [graphCurve, endTime] at e }
  have hd : StripCurve.AreDisjoint (fingerArms bl bt 0) (fingerArms bl bt 1) :=
    ⟨fun s _ t _ e => by simp [fingerArms_coord] at e; norm_num at e,
      fun c c' _ => by simpa [fingerArms, graphCurve] using hne⟩
  refine ⟨fun i => i.elim0, fun i => ?_, fun i => i.elim0, fun i => i.elim0, fun i j hij => ?_⟩
  · fin_cases i
    exacts [harc _ _ hl, harc _ _ ht]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hd | exact hd.symm

end Canon.Skein.Splitting

end
