/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneBraid
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem
import Canon.Lemmas.SkeinStructure.Meridian.RotatedLoop

/-!
# The twist of a root system

A blow-up multiplies the roots by `x = T ^ N`.  A loop of points multiplied by `exp (iθ)` makes one
more counterclockwise turn, so the braid is multiplied by the positive full twist.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.twist`: the roots multiplied by `T ^ N`.

## Main results

* `SkeinStructure.PlaneCurve.HasPlaneBraid.turn`: a turn of a loop of points.
* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.twist`: the braid of the twisted system.
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid ClosedBraid Meridian

/-- One more counterclockwise turn of a loop of points. -/
def turnLoop {A : Type*} (Y : A → ℝ → ℂ) (a : A) (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) * Y a θ

variable {A : Type*} {π : Equiv.Perm A} {Y Y' : A → ℝ → ℂ}

/-- A turned loop of points is a loop of points. -/
theorem IsPlaneLoop.turn (h : IsPlaneLoop π Y) : IsPlaneLoop π (turnLoop Y) where
  contDiff a := ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).mul (h.contDiff a)
  injective θ a b hab := h.injective θ a b (mul_left_cancel₀ (Complex.exp_ne_zero _) hab)
  shift a θ := by
    simp only [turnLoop, h.shift, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Homotopic loops stay homotopic after a turn. -/
theorem PlaneHomotopic.turn (h : PlaneHomotopic π Y Y') :
    PlaneHomotopic π (turnLoop Y) (turnLoop Y') := by
  obtain ⟨H, hs, hl, rfl, rfl⟩ := h
  exact ⟨fun u => turnLoop (H u), fun a => (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
    contDiff_const).cexp).mul (hs a), fun u hu => (hl u hu).turn, rfl, rfl⟩

/-- Shifting and exponentiating keeps the order. -/
theorem sub_mul_exp_sub_pos (C : ℝ) {x y : ℝ} (h : x ≠ y) :
    0 < (x - y) * (Real.exp (x - C) - Real.exp (y - C)) := by
  rcases h.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (Real.exp_lt_exp.2 (by linarith)))
  · exact mul_pos (sub_pos.2 h) (sub_pos.2 (Real.exp_lt_exp.2 (by linarith)))

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {Z : Fin n → ℝ → ℂ} {β : BraidGroup n}

/-- **A counterclockwise turn of the points is a positive full twist.** -/
theorem HasPlaneBraid.turn (hZ : IsPlaneLoop ρ Z) (h : HasPlaneBraid ρ Z β) :
    HasPlaneBraid ρ (turnLoop Z) (garside n ^ 2 * β) := by
  rcases n with _ | m
  · obtain ⟨β', hβ'⟩ := hZ.turn.exists_hasPlaneBraid
    refine hβ'.of_isConj ?_
    obtain ⟨w, hw⟩ := Homfly.LoopBands.exists_word β'
    obtain ⟨w', hw'⟩ := Homfly.LoopBands.exists_word (garside 0 ^ 2 * β)
    rcases w with _ | ⟨a, _⟩
    · rcases w' with _ | ⟨a, _⟩
      · rw [← hw, ← hw']
      · exact a.1.elim0
    · exact a.1.elim0
  obtain ⟨e, w, hw, hperm, hh⟩ := h.exists_confHomotopic_strandPos
  obtain ⟨C, hC⟩ := exists_isFarCentre w
  let V : Fin (m + 1) → ℝ → ℂ := fun a θ =>
    ((strandPos w a θ).2 : ℂ) + (((strandPos w a θ).1 - C : ℝ) : ℂ) * Complex.I
  have hVr : pageRadius V = fun a θ => Real.exp ((strandPos w a θ).1 - C) := by
    funext a θ
    simp [V, pageRadius]
  have hVz : pageHeight V = fun a θ => (strandPos w a θ).2 := by
    funext a θ
    simp [V, pageHeight]
  have hV : ConfHomotopic (strandPerm w) (fun a θ => (strandPos w a θ).1)
      (fun a θ => (strandPos w a θ).2) (pageRadius V) (pageHeight V) := by
    rw [hVr, hVz]
    refine ConfHomotopic.of_pattern (isConfLoop_strandPos w)
      (fun a => ((contDiff_fst.comp (contDiff_strandPos w a)).sub contDiff_const).exp)
      (fun a => contDiff_snd.comp (contDiff_strandPos w a)) (fun _ _ => Real.exp_pos _)
      (fun a θ => by simp [strandPos_add_two_pi]) (fun a θ => by simp [strandPos_add_two_pi])
      fun θ a b hab => ?_
    rcases (isConfLoop_strandPos w).ne_or_ne θ hab with hr | hz
    · exact Or.inl (sub_mul_exp_sub_pos C hr)
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hz))
  have hP := (planeHomotopic_of_confHomotopic (hh.trans hV)).turn
  have hl := hP.isPlaneLoop_right.isConfLoop
  have hTr : ∀ a θ, pageRadius (turnLoop V) a θ =
      Real.exp ((turnedPos C (((-1 : ℤ) : ℝ) * θ) (strandPos w a θ)).1 - C) := fun a θ => by
    simp [V, pageRadius, turnLoop, turnedPos, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hTz : ∀ a θ, pageHeight (turnLoop V) a θ =
      (turnedPos C (((-1 : ℤ) : ℝ) * θ) (strandPos w a θ)).2 := fun a θ => by
    simp [V, pageHeight, turnLoop, turnedPos, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hT : ConfHomotopic (strandPerm w)
      (fun a θ => (turnedPos C (((-1 : ℤ) : ℝ) * θ) (strandPos w a θ)).1)
      (fun a θ => (turnedPos C (((-1 : ℤ) : ℝ) * θ) (strandPos w a θ)).2)
      (pageRadius (turnLoop V)) (pageHeight (turnLoop V)) := by
    refine ConfHomotopic.of_pattern (isConfLoop_turned hC (-1)) hl.contDiff_r hl.contDiff_z hl.pos
      hl.shift_r hl.shift_z fun θ a b hab => ?_
    simp only [hTr, hTz]
    rcases (isConfLoop_turned hC (-1)).ne_or_ne θ hab with hr | hz
    · exact Or.inl (sub_mul_exp_sub_pos C hr)
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hz))
  obtain ⟨r', z', hhom, hhol⟩ := exists_confHomotopic_turned w hC (-1)
  refine HasPlaneBraid.of_relabel e hperm
    (HasPlaneBraid.of_holonomy ((hP.confHomotopic.trans hT.symm).trans hhom) hhol ?_)
  obtain ⟨c, hc⟩ := isConj_iff.1 hw
  have hcen : ∀ x, garside (m + 1) ^ 2 * x = x * garside (m + 1) ^ 2 := fun x =>
    (Subgroup.mem_center_iff.1 (garside_sq_mem_center (m + 1)) x).symm
  refine isConj_iff.2 ⟨c, ?_⟩
  rw [neg_neg, zpow_one, ← hcen, ← mul_assoc c, ← hcen c, ← hc]
  simp only [mul_assoc]

namespace RootSystem

variable {n : ℕ} (S : RootSystem n)

/-- The roots multiplied by `x = T ^ N`. -/
def twist (S : RootSystem n) : RootSystem n where
  N := S.N
  N_pos := S.N_pos
  root i T := T ^ S.N * S.root i T
  perm := S.perm
  analyticAt i := (analyticAt_id.pow S.N).mul (S.analyticAt i)
  shift i := (S.shift i).mono fun T hT => by
    have hN : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.N_pos.ne'
    rw [hT, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hN,
      Complex.exp_two_pi_mul_I, one_mul]
  distinct i j hij := ((S.distinct i j hij).and self_mem_nhdsWithin).mono fun T hT h =>
    hT.1 (mul_left_cancel₀ (pow_ne_zero _ hT.2) h)

/-- The roots of the twisted system. -/
theorem twist_root (i : Fin n) : S.twist.root i = fun T => T ^ S.N * S.root i T := rfl

variable {S}

/-- **The twist multiplies the braid by the positive full twist.** -/
theorem HasBraid.twist {β : BraidGroup n} (h : S.HasBraid β) :
    S.twist.HasBraid (garside n ^ 2 * β) := by
  obtain ⟨δ, hδ⟩ := S.exists_isRadius
  filter_upwards [h, Ioo_mem_nhdsGT hδ.pos] with r hr hrδ
  have hl := S.isPlaneLoop_loop hδ hrδ.1 hrδ.2
  have hpos : (0 : ℝ) < r ^ S.N := pow_pos hrδ.1 _
  have heq : S.twist.loop r = fun i θ => ((r ^ S.N : ℝ) : ℂ) * turnLoop (S.loop r) i θ := by
    funext i θ
    show S.param r θ ^ S.N * S.root i (S.param r θ) = _
    simp [turnLoop, loop, param_pow, mul_assoc]
  refine (hr.turn hl).of_homotopic ?_
  rw [heq]
  refine PlaneHomotopic.of_segment hl.turn
    ⟨fun i => contDiff_const.mul (hl.turn.contDiff i), fun θ i j e => hl.turn.injective θ i j
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') e),
      fun i θ => by simp only [hl.turn.shift]⟩ fun u hu θ i j e => ?_
  have hne : ((1 - u + u * r ^ S.N : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp
    · linarith [mul_pos hu0 hpos, hu.2]
  refine hl.turn.injective θ i j (mul_left_cancel₀ hne ?_)
  push_cast at e ⊢
  linear_combination e

end RootSystem

end SkeinStructure.PlaneCurve
