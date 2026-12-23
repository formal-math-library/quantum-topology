/-
The solid tori of the cut of a hollow ball.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HoleMap

/-!
# The solid tori about the inner boundaries

About the inner boundary `{z = 0, |w - c i|² = q}` of a hole the zero set of the cut is an open
solid torus.  Off its core it is the image of the punctured round tube about the circle `{w = c i}`
of the sphere, the two angles exchanged.

## Main definitions and results

* `HandleCalculus.holeSolid`: the solid torus.
* `HandleCalculus.holeMap_eq_holeSolid`, `HandleCalculus.exists_holeSolid_eq`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Kirby Kirby.Straightening
open Canon (unitPoint)
open HandleCalculus.Cerf (squash unsquash)

namespace HandleCalculus

variable {n : ℕ}

/-- The solid torus in the hole `i`: the angle turns in the plane of `w`, the disc lies in that of
`z`. -/
def holeSolid (A m : ℝ → ℝ) (c : Fin n → ℂ) (ν ρ : ℝ) (i : Fin n) (p : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  join ((√((ρ ^ 2 - ‖c i + √(A (ν * ‖squash p.2‖ ^ 2)) • unitPoint p.1‖ ^ 2) *
      m (ν * ‖squash p.2‖ ^ 2)) * √ν) • squash p.2)
    (c i + √(A (ν * ‖squash p.2‖ ^ 2)) • unitPoint p.1)

variable {g A B m : ℝ → ℝ} {c : Fin n → ℂ} {ν q ρ : ℝ}

section

variable (hc : IsHoleSystem c ν ρ) (hg : IsHoleProfile g ν q) (hA : IsRadialChange g ν q A B m)

omit hg hA in
include hc in
/-- The squared radius in the disc lies in the hole. -/
theorem mul_norm_sq_squash_mem (z : ℂ) : ν * ‖squash z‖ ^ 2 ∈ Ico 0 ν := by
  refine ⟨mul_nonneg hc.pos.le (sq_nonneg _), ?_⟩
  exact mul_lt_of_lt_one_right hc.pos
    ((sq_lt_one_iff₀ (norm_nonneg _)).2 (Cerf.norm_squash_lt_one z))

include hc hg hA

omit hg in
/-- The changed squared radius in the disc lies between the inner boundary and the outside. -/
theorem change_mem (z : ℂ) : A (ν * ‖squash z‖ ^ 2) ∈ Ico q ν := by
  obtain ⟨h0, hlt⟩ := mul_norm_sq_squash_mem hc z
  exact ⟨hA.map_zero ▸ hA.strictMono.monotone h0,
    (hA.strictMono hlt).trans_eq (hA.eq_self ν le_rfl)⟩

/-- The squared distance of the solid torus from the centre. -/
theorem norm_sq_sub_holeSolid (i : Fin n) (p : ℝ × ℂ) :
    ‖secondCoord (holeSolid A m c ν ρ i p) - c i‖ ^ 2 = A (ν * ‖squash p.2‖ ^ 2) := by
  rw [holeSolid, secondCoord_join, add_sub_cancel_left, norm_smul, Canon.norm_unitPoint, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hg.pos.le.trans (change_mem hc hA p.2).1)]

/-- The solid torus is over the open disc. -/
theorem norm_secondCoord_holeSolid_lt (i : Fin n) (p : ℝ × ℂ) :
    ‖secondCoord (holeSolid A m c ν ρ i p)‖ < ρ :=
  hc.norm_lt ((norm_sq_sub_holeSolid hc hg hA i p).trans_le (change_mem hc hA p.2).2.le)

/-- The radicand of the solid torus is positive. -/
theorem holeSolid_radicand_pos (i : Fin n) (p : ℝ × ℂ) :
    0 < (ρ ^ 2 - ‖secondCoord (holeSolid A m c ν ρ i p)‖ ^ 2) * m (ν * ‖squash p.2‖ ^ 2) := by
  refine mul_pos ?_ (hA.factor_pos _ (mul_norm_sq_squash_mem hc p.2).1)
  nlinarith [norm_secondCoord_holeSolid_lt hc hg hA i p,
    norm_nonneg (secondCoord (holeSolid A m c ν ρ i p))]

/-- The solid torus is smooth. -/
theorem contDiff_holeSolid (i : Fin n) : ContDiff ℝ ∞ (holeSolid A m c ν ρ i) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => squash p.2 := Cerf.contDiff_squash.comp contDiff_snd
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => ν * ‖squash p.2‖ ^ 2 := contDiff_const.mul (hs.norm_sq ℝ)
  have hw : ContDiff ℝ ∞
      fun p : ℝ × ℂ => c i + √(A (ν * ‖squash p.2‖ ^ 2)) • unitPoint p.1 :=
    contDiff_const.add (((hA.contDiff.comp hq).sqrt fun p =>
      (hg.pos.trans_le (change_mem hc hA p.2).1).ne').smul
        (Canon.contDiff_unitPoint.comp contDiff_fst))
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      √((ρ ^ 2 - ‖c i + √(A (ν * ‖squash p.2‖ ^ 2)) • unitPoint p.1‖ ^ 2) *
        m (ν * ‖squash p.2‖ ^ 2)) * √ν := by
    refine ContDiff.mul (((contDiff_const.sub (hw.norm_sq ℝ)).mul
      (hA.contDiff_factor.comp hq)).sqrt fun p => ?_) contDiff_const
    have := holeSolid_radicand_pos hc hg hA i p
    rw [holeSolid, secondCoord_join] at this
    exact this.ne'
  exact contDiff_join.comp ((hr.smul hs).prodMk hw)

omit hc hg hA in
/-- The solid torus has period one. -/
theorem holeSolid_add_one (i : Fin n) (t : ℝ) (z : ℂ) :
    holeSolid A m c ν ρ i (t + 1, z) = holeSolid A m c ν ρ i (t, z) := by
  simp [holeSolid, Canon.unitPoint_add_one]

/-- The core lies on the inner boundary. -/
theorem norm_sq_sub_holeSolid_core (i : Fin n) (t : ℝ) :
    ‖secondCoord (holeSolid A m c ν ρ i (t, 0)) - c i‖ ^ 2 = q := by
  rw [norm_sq_sub_holeSolid hc hg hA, Cerf.squash_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
    hA.map_zero]

/-- Two points of cores agree only in one hole and modulo the period. -/
theorem holeSolid_core_eq_imp {i j : Fin n} {s t : ℝ}
    (h : holeSolid A m c ν ρ i (s, 0) = holeSolid A m c ν ρ j (t, 0)) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hij : i = j := by
    by_contra hne
    have h1 := norm_sq_sub_holeSolid_core hc hg hA i s
    rw [h] at h1
    have h2 := hc.lt_of_le (h1.trans_le hg.lt.le) (Ne.symm hne)
    rw [norm_sq_sub_holeSolid_core hc hg hA j t] at h2
    exact lt_asymm hg.lt h2
  subst hij
  have h1 := congrArg secondCoord h
  simp only [holeSolid, secondCoord_join, Cerf.squash_zero, norm_zero, zero_pow two_ne_zero,
    mul_zero, hA.map_zero] at h1
  have h2 : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := Circle.ext
    (smul_right_injective ℂ (Real.sqrt_pos.2 hg.pos).ne' (add_left_cancel h1))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
  refine ⟨rfl, -k, ?_⟩
  push_cast
  field_simp at hk
  linarith

/-- The differential of the solid torus is injective. -/
theorem fderiv_holeSolid_injective (i : Fin n) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (holeSolid A m c ν ρ i) p) := by
  -- a left inverse, up to the exponential
  set Φ : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun y =>
    ((√(‖secondCoord y - c i‖ ^ 2))⁻¹ • (secondCoord y - c i),
      unsquash ((√((ρ ^ 2 - ‖secondCoord y‖ ^ 2) *
        m (B (‖secondCoord y - c i‖ ^ 2))) * √ν)⁻¹ • firstCoord y))
  have hΦ : Φ ∘ holeSolid A m c ν ρ i = fun p => (unitPoint p.1, p.2) := funext fun p => by
    have h1 := hg.pos.trans_le (change_mem hc hA p.2).1
    have h2 := holeSolid_radicand_pos hc hg hA i p
    have h3 := norm_sq_sub_holeSolid hc hg hA i p
    simp only [Φ, comp_apply, h3, hA.leftInverse (ν * ‖squash p.2‖ ^ 2)]
    simp only [holeSolid, firstCoord_join, secondCoord_join, add_sub_cancel_left] at h2 ⊢
    rw [inv_smul_smul₀ (Real.sqrt_pos.2 h1).ne',
      inv_smul_smul₀ (mul_pos (Real.sqrt_pos.2 h2) (Real.sqrt_pos.2 hc.pos)).ne',
      Cerf.unsquash_squash]
  set y := holeSolid A m c ν ρ i p
  have hy := norm_sq_sub_holeSolid hc hg hA i p
  have hy1 := hg.pos.trans_le (change_mem hc hA p.2).1
  have hΦd : ContDiffAt ℝ ∞ Φ y := by
    have hw := contDiff_secondCoord.contDiffAt (x := y)
    have hd : ContDiffAt ℝ ∞ (fun v => ‖secondCoord v - c i‖ ^ 2) y :=
      (hw.sub contDiffAt_const).norm_sq ℝ
    have hpos : 0 < (ρ ^ 2 - ‖secondCoord y‖ ^ 2) * m (B (‖secondCoord y - c i‖ ^ 2)) := by
      rw [hy, hA.leftInverse]
      exact holeSolid_radicand_pos hc hg hA i p
    refine ContDiffAt.prodMk ?_ ?_
    · exact ((hd.sqrt (hy.trans_ne hy1.ne')).inv
        (Real.sqrt_pos.2 (hy1.trans_eq hy.symm)).ne').smul (hw.sub contDiffAt_const)
    · have hs : ContDiffAt ℝ ∞ (fun v => √((ρ ^ 2 - ‖secondCoord v‖ ^ 2) *
          m (B (‖secondCoord v - c i‖ ^ 2)))) y :=
        ((contDiffAt_const.sub (hw.norm_sq ℝ)).mul
          ((hA.contDiff_factor.comp hA.contDiff_inv).contDiffAt.comp y hd)).sqrt hpos.ne'
      refine ContDiffAt.comp (g := unsquash) y (Cerf.contDiffAt_unsquash ?_)
        (((hs.mul contDiffAt_const).inv
          (mul_pos (Real.sqrt_pos.2 hpos) (Real.sqrt_pos.2 hc.pos)).ne').smul
            contDiff_firstCoord.contDiffAt)
      rw [hy, hA.leftInverse]
      have h2 := holeSolid_radicand_pos hc hg hA i p
      simp only [y, holeSolid, firstCoord_join, secondCoord_join] at h2 ⊢
      rw [inv_smul_smul₀ (mul_pos (Real.sqrt_pos.2 h2) (Real.sqrt_pos.2 hc.pos)).ne']
      exact Cerf.norm_squash_lt_one p.2
  have h := (hΦd.differentiableAt (by simp)).hasFDerivAt.comp p
    ((contDiff_holeSolid hc hg hA i).differentiable (by simp) p).hasFDerivAt
  rw [hΦ] at h
  have h' := h.unique (((Canon.hasDerivAt_unitPoint p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ × ℂ => L v) h'
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e
  refine Prod.ext ?_ (congrArg Prod.snd e).symm
  have e1 := (congrArg Prod.fst e).symm
  simpa [Canon.unitPoint, Real.pi_ne_zero] using e1

/-- The punctured tube about the circle `{w = c i}` goes onto the punctured solid torus, the two
angles exchanged. -/
theorem holeMap_eq_holeSolid (i : Fin n) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    holeMap g A c ν ρ
      (join (√(ρ ^ 2 - ‖c i + √ν • squash (r * unitPoint t)‖ ^ 2) • unitPoint u)
        (c i + √ν • squash (r * unitPoint t))) =
      holeSolid A m c ν ρ i (t, r * unitPoint u) := by
  set a : ℝ := r / √(1 + r ^ 2)
  have ha : 0 < a := by positivity
  have hsq : ∀ x, squash (r * unitPoint x) = a • unitPoint x := fun x => by
    rw [squash, norm_mul, Canon.norm_unitPoint, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le, ← Complex.real_smul, smul_smul]
    simp [a, div_eq_inv_mul]
  set w := c i + √ν • squash (r * unitPoint t)
  have hq : ‖w - c i‖ ^ 2 = ν * ‖squash (r * unitPoint u)‖ ^ 2 := by
    simp only [w, add_sub_cancel_left, hsq, norm_smul, Canon.norm_unitPoint, mul_one, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.pos.le]
  have hmem := mul_norm_sq_squash_mem hc (r * unitPoint u)
  have h0 : 0 < ‖w - c i‖ ^ 2 := by
    rw [hq, hsq, norm_smul, Canon.norm_unitPoint, mul_one, Real.norm_of_nonneg ha.le]
    exact mul_pos hc.pos (pow_pos ha 2)
  have hle : ‖w - c i‖ ^ 2 ≤ ν := hq.trans_le hmem.2.le
  have hA0 := hg.pos.trans_le (change_mem hc hA (r * unitPoint u)).1
  have hpush : holePush A c w =
      c i + √(A (ν * ‖squash (r * unitPoint u)‖ ^ 2)) • unitPoint t := by
    rw [hc.holePush_eq hA.eq_self (fun j hj => (hc.lt_of_le hle hj).le),
      show w - c i = (√ν * a) • unitPoint t by simp [w, hsq, mul_assoc], smul_smul]
    congr 2
    rw [show (√ν * a) • unitPoint t = w - c i by simp [w, hsq, mul_assoc], hq,
      Real.sqrt_div hA0.le, hsq, norm_smul, Canon.norm_unitPoint, mul_one,
      Real.norm_of_nonneg ha.le, Real.sqrt_mul hc.pos.le, Real.sqrt_sq ha.le,
      div_mul_cancel₀ _ (mul_pos (Real.sqrt_pos.2 hc.pos) ha).ne']
  have hF := holeFactor_eq hc hg hA (fun j hj => (hc.lt_of_le hle hj).le) (hc.norm_lt hle)
  have hw : 0 < ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hc.norm_lt hle]
  have hrad := holeSolid_radicand_pos hc hg hA i (t, r * unitPoint u)
  simp only [holeSolid, secondCoord_join] at hrad
  simp only [holeMap, holeSolid, firstCoord_join, secondCoord_join, hpush]
  congr 1
  rw [hF, hpush, hq, hA.one_sub_eq, hsq u, smul_smul, smul_smul]
  congr 1
  rw [hsq u] at hrad
  simp only [norm_smul, Canon.norm_unitPoint, mul_one, Real.norm_of_nonneg ha.le] at hrad ⊢
  have key : ∀ G M : ℝ, G * (ν * a ^ 2 * M) / (ρ ^ 2 - ‖w‖ ^ 2) =
      G * M * ν * a ^ 2 / (ρ ^ 2 - ‖w‖ ^ 2) := fun G M => by ring
  rw [key, ← Real.sqrt_mul (div_nonneg (by have := hc.pos; positivity) hw.le),
    div_mul_cancel₀ _ hw.ne',
    Real.sqrt_mul (mul_nonneg hrad.le hc.pos.le), Real.sqrt_mul hrad.le, Real.sqrt_sq ha.le]

end

section Cut

variable (hc : IsHoleSystem c ν ρ) (hg : IsHoleProfile (HollowCut.bump q ν) ν q)
  (hA : IsRadialChange (HollowCut.bump q ν) ν q A B m)

include hc hg hA

/-- The solid torus lies in the zero set. -/
theorem cutFun_holeSolid (i : Fin n) (p : ℝ × ℂ) :
    HollowCut.cutFun c q ν ρ (holeSolid A m c ν ρ i p) = 0 := by
  have hq := norm_sq_sub_holeSolid hc hg hA i p
  have hle : ‖secondCoord (holeSolid A m c ν ρ i p) - c i‖ ^ 2 ≤ ν :=
    hq.trans_le (change_mem hc hA p.2).2.le
  have hpos := holeSolid_radicand_pos hc hg hA i p
  rw [cutFun_eq_coords, sum_profile_eq hg (fun j hj => (hc.lt_of_le hle hj).le), hq, hA.one_sub_eq]
  simp only [holeSolid, firstCoord_join, secondCoord_join] at hpos ⊢
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hpos.le,
    Real.sq_sqrt hc.pos.le]
  ring

/-- A zero of the cut not beyond all inner boundaries lies on a core. -/
theorem exists_holeSolid_eq {y : EuclideanSpace ℝ (Fin 4)} (hy : HollowCut.cutFun c q ν ρ y = 0)
    {i : Fin n} (hi : ‖secondCoord y - c i‖ ^ 2 ≤ q) :
    ∃ t, holeSolid A m c ν ρ i (t, 0) = y := by
  have hle : ‖secondCoord y - c i‖ ^ 2 ≤ ν := hi.trans hg.lt.le
  have hw : 0 < ρ ^ 2 - ‖secondCoord y‖ ^ 2 := by
    nlinarith [norm_nonneg (secondCoord y), hc.norm_lt hle]
  rw [cutFun_eq_coords, sum_profile_eq hg (fun j hj => (hc.lt_of_le hle hj).le)] at hy
  have heq : ‖secondCoord y - c i‖ ^ 2 = q := hi.eq_or_lt.resolve_right fun hlt => by
    nlinarith [hg.one_lt _ (sq_nonneg _) hlt, sq_nonneg ‖firstCoord y‖]
  rw [heq, hg.eq_one, sub_self, mul_zero, sub_zero, sq_eq_zero_iff, norm_eq_zero] at hy
  refine ⟨(secondCoord y - c i).arg / (2 * Real.pi), ?_⟩
  have h1 : √q • unitPoint ((secondCoord y - c i).arg / (2 * Real.pi)) = secondCoord y - c i := by
    rw [← heq, Real.sqrt_sq (norm_nonneg _), Complex.real_smul, Canon.norm_mul_unitPoint_arg]
  conv_rhs => rw [← join_coords y, hy]
  simp [holeSolid, hA.map_zero, h1]

end Cut

end HandleCalculus

end
