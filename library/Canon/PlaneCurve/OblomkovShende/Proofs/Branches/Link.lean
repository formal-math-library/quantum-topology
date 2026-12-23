/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Radius
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Rotation
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The link of the branches at a small radius

Each cycle of the monodromy gives a closed curve on the sphere of radius `ε`: a branch followed
through as many turns as the cycle is long.  These curves are disjoint, run positively, exhaust
the zeros on the sphere and depend smoothly on `ε`.

## Main declarations

* `SkeinStructure.PlaneCurve.RootDisc.Branches.spherePoint`: the curve of a branch.
* `SkeinStructure.PlaneCurve.RootDisc.exists_linkFamily`: the links at all small radii, a smooth
  family.
-/

open Metric Set Complex Topology
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

namespace RootDisc

variable {G : ℂ × ℂ → ℂ} {D : RootDisc G}

namespace Branches

variable (B : D.Branches) (i : Fin B.m)

/-- The number of turns after which the branch returns. -/
def turns : ℕ := MulAction.period B.monodromy i

/-- A branch closes after a positive number of turns. -/
theorem turns_pos : 0 < B.turns i :=
  MulAction.period_pos_of_orderOf_pos (orderOf_pos B.monodromy) i

/-- A power of the monodromy fixes a branch exactly at the multiples of its number of turns. -/
theorem zpow_apply_eq_iff {k : ℤ} : (B.monodromy ^ k) i = i ↔ (B.turns i : ℤ) ∣ k := by
  rw [← Equiv.Perm.smul_def, MulAction.zpow_smul_eq_iff_period_dvd, turns]

/-- The logarithm of the first coordinate of the point of the branch at radius `ε` and angle
`s`. -/
def curveLog (ε s : ℝ) : ℂ := logPoint (B.radiusLog i ε s) s

/-- The point of the branch at radius `ε` and angle `s`. -/
def curvePoint (ε s : ℝ) : ℂ × ℂ := point (B.curveLog i ε s, B.v i (B.curveLog i ε s))

variable {ε : ℝ}

/-- The logarithmic curve of a branch lies deep in the half plane. -/
theorem curveLog_mem (s : ℝ) (hε : ε ∈ radii D) : B.curveLog i ε s ∈ D.deep :=
  logPoint_mem s (B.radiusLog_lt i s hε)

/-- The squared norm of a point of a branch is the squared distance. -/
theorem herm_point_self (ζ : ℂ) :
    (herm (point (ζ, B.v i ζ)) (point (ζ, B.v i ζ))).re = B.sqDist i ζ := by
  simp only [herm, point, Complex.conj_mul', ← ofReal_pow, ← ofReal_add, ofReal_re, sqDist,
    norm_mul, norm_exp]
  rw [two_mul ζ.re, Real.exp_add]
  ring

/-- The curve of a branch lies on the sphere of radius `ε`. -/
theorem herm_curvePoint_self (s : ℝ) (hε : ε ∈ radii D) :
    (herm (B.curvePoint i ε s) (B.curvePoint i ε s)).re = ε ^ 2 :=
  (B.herm_point_self i _).trans (B.sqDist_radiusLog i s hε)

/-- A whole number of turns moves the curve by that power of the monodromy. -/
theorem curvePoint_add_int_period (s : ℝ) (k : ℤ) (hε : ε ∈ radii D) :
    B.curvePoint i ε (s + k * (2 * Real.pi)) = B.curvePoint ((B.monodromy ^ k) i) ε s := by
  have h : B.curveLog i ε (s + k * (2 * Real.pi)) =
      B.curveLog ((B.monodromy ^ k) i) ε s + k * (2 * Real.pi * I) := by
    rw [curveLog, curveLog, B.radiusLog_add_int_period i s k hε]
    simp [logPoint]
    ring
  rw [curvePoint, curvePoint, h,
    B.shift_zpow k i _ (deep_subset_halfPlane (B.curveLog_mem _ s hε))]
  simp [point, exp_add, exp_int_mul_two_pi_mul_I]

/-- The logarithmic curve is smooth in radius and angle. -/
theorem contDiffAt_curveLog {s : ℝ} (hε : ε ∈ radii D) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => B.curveLog i p.1 p.2) (ε, s) :=
  contDiff_logPoint.contDiffAt.comp (ε, s) ((B.contDiffAt_radiusLog i s hε).prodMk contDiffAt_snd)

/-- The curve of a branch is smooth in radius and angle. -/
theorem contDiffAt_curvePoint {s : ℝ} (hε : ε ∈ radii D) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => B.curvePoint i p.1 p.2) (ε, s) := by
  have hl := B.contDiffAt_curveLog i (s := s) hε
  exact (contDiff_point.restrict_scalars ℝ).contDiffAt.comp (ε, s) (hl.prodMk
    ((B.contDiffAt_v i (deep_subset_halfPlane (B.curveLog_mem i s hε))).comp (ε, s) hl))

/-- The closed curve of a branch on the unit sphere, at radius `ε`, in the coordinates given by
the unit vector `w`. -/
def spherePoint (w : ℂ × ℂ) (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ε⁻¹ • toReal (rotate w (B.curvePoint i ε (B.turns i * t)))

variable {w : ℂ × ℂ}

/-- The complex coordinates of the rescaled rotated curve. -/
theorem complexCoords_spherePoint (t : ℝ) :
    complexCoords (B.spherePoint i w ε t) =
      ![(ε : ℂ)⁻¹ * (rotate w (B.curvePoint i ε (B.turns i * t))).1,
        (ε : ℂ)⁻¹ * (rotate w (B.curvePoint i ε (B.turns i * t))).2] := by
  rw [spherePoint, ← map_smul, complexCoords_toReal]
  simp [Complex.real_smul]

/-- The rescaled rotated curve lies on the unit sphere. -/
theorem spherePoint_mem (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (t : ℝ) (hε : ε ∈ radii D) :
    B.spherePoint i w ε t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖toReal (rotate w (B.curvePoint i ε (B.turns i * t)))‖ = ε := by
    refine (pow_left_inj₀ (norm_nonneg _) hε.1.le two_ne_zero).1 ?_
    rw [norm_toReal_sq, herm_rotate hw, B.herm_curvePoint_self i _ hε]
  rw [mem_sphere_zero_iff_norm, spherePoint, norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, h,
    inv_mul_cancel₀ hε.1.ne']

/-- The rescaled curve closes up with period `2 π`. -/
theorem periodic_spherePoint (hε : ε ∈ radii D) :
    Function.Periodic (B.spherePoint i w ε) (2 * Real.pi) := fun t => by
  have h := B.curvePoint_add_int_period i (B.turns i * t) (B.turns i : ℤ) hε
  rw [(B.zpow_apply_eq_iff i).2 dvd_rfl] at h
  rw [spherePoint, spherePoint,
    show (B.turns i : ℝ) * (t + 2 * Real.pi) =
        B.turns i * t + ((B.turns i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, h]

/-- The rescaled curve is smooth in radius and angle. -/
theorem contDiffAt_spherePoint (hε : ε ∈ radii D) {t : ℝ} :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => B.spherePoint i w p.1 p.2) (ε, t) := by
  have h := (B.contDiffAt_curvePoint i (s := B.turns i * t) hε).comp (ε, t)
    (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, (B.turns i : ℝ) * p.2)) (ε, t))
  exact (contDiffAt_fst.inv hε.1.ne').smul
    ((toReal.comp ((rotate w).restrictScalars ℝ)).contDiff.contDiffAt.comp (ε, t) h)

/-- The rescaled curve is smooth. -/
theorem contDiff_spherePoint (hε : ε ∈ radii D) : ContDiff ℝ ∞ (B.spherePoint i w ε) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (B.contDiffAt_spherePoint i hε).comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- **The curves run positively.** -/
theorem isPositiveCurve_spherePoint (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hε : ε ∈ radii D) :
    IsPositiveCurve (B.spherePoint i w ε) := by
  intro t
  set ℓ : ℝ := (B.turns i : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by simpa [hℓ] using B.turns_pos i
  have hl : HasDerivAt (fun t => B.curveLog i ε (ℓ * t))
      (deriv (fun t => B.curveLog i ε (ℓ * t)) t) t :=
    (ContDiffAt.differentiableAt (ContDiffAt.comp (g := fun p : ℝ × ℝ => B.curveLog i p.1 p.2)
      (f := fun t => (ε, ℓ * t)) t (B.contDiffAt_curveLog i (s := ℓ * t) hε)
      (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))) 
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasDerivAt
  set a := deriv (fun t => B.curveLog i ε (ℓ * t)) t with ha
  set ζ := B.curveLog i ε (ℓ * t) with hζ
  have hdeep : ζ ∈ D.deep := B.curveLog_mem i _ hε
  have him : a.im = ℓ := by
    have h1 : HasDerivAt (fun t => (B.curveLog i ε (ℓ * t)).im) a.im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t hl
    have h2 : HasDerivAt (fun t => (B.curveLog i ε (ℓ * t)).im) ℓ t :=
      ((hasDerivAt_id t).const_mul ℓ).congr_deriv (mul_one ℓ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [curveLog, logPoint])
    exact h1.unique h2
  have hre : (B.speed i ζ * a).re = 0 := by
    have h1 := B.hasDerivAt_sqDist i hl (deep_subset_halfPlane hdeep)
    have h2 : (fun s => B.sqDist i (B.curveLog i ε (ℓ * s))) = fun _ => ε ^ 2 :=
      funext fun s => B.sqDist_radiusLog i _ hε
    rw [h2] at h1
    have h := h1.unique (hasDerivAt_const t _)
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  have hpos : 0 < (B.speed i ζ * a).im := by
    have hA := B.re_speed_pos i hdeep
    rw [mul_re, him] at hre
    rw [mul_im, him]
    have e : (B.speed i ζ).re * ((B.speed i ζ).re * ℓ + (B.speed i ζ).im * a.re) =
        ((B.speed i ζ).re ^ 2 + (B.speed i ζ).im ^ 2) * ℓ := by
      linear_combination (B.speed i ζ).im * hre
    by_contra hneg
    have hlt : 0 < ((B.speed i ζ).re ^ 2 + (B.speed i ζ).im ^ 2) * ℓ := by positivity
    nlinarith
  have he : HasDerivAt (fun t => exp (B.curveLog i ε (ℓ * t))) (exp ζ * a) t := hl.cexp
  have hv : HasDerivAt (fun t => B.v i (B.curveLog i ε (ℓ * t))) (a * deriv (B.v i) ζ) t :=
    (B.hasDerivAt_v i (deep_subset_halfPlane hdeep)).scomp t hl
  have hP : HasDerivAt (fun t => B.curvePoint i ε (ℓ * t))
      (exp ζ * a, a * deriv (B.v i) ζ * exp ζ + B.v i ζ * (exp ζ * a)) t :=
    he.prodMk (hv.mul he)
  have hd : HasDerivAt (B.spherePoint i w ε) (ε⁻¹ • toReal (rotate w
      (exp ζ * a, a * deriv (B.v i) ζ * exp ζ + B.v i ζ * (exp ζ * a)))) t :=
    (((toReal.comp ((rotate w).restrictScalars ℝ)).hasFDerivAt).comp_hasDerivAt t hP).const_smul ε⁻¹
  rw [hd.deriv, spherePoint]
  simp only [← map_smul, sum_conj_complexCoords_toReal]
  have hh : herm (ε⁻¹ • rotate w (B.curvePoint i ε (ℓ * t)))
      (ε⁻¹ • rotate w (exp ζ * a, a * deriv (B.v i) ζ * exp ζ + B.v i ζ * (exp ζ * a))) =
      ((ε⁻¹ ^ 2 * ‖exp ζ‖ ^ 2 : ℝ) : ℂ) * (B.speed i ζ * a) := by
    have h : ∀ q q' : ℂ × ℂ, herm (ε⁻¹ • q) (ε⁻¹ • q') = ((ε⁻¹ ^ 2 : ℝ) : ℂ) * herm q q' := by
      intro q q'
      simp [herm, Complex.real_smul]
      ring
    rw [h, herm_rotate hw]
    push_cast
    rw [← Complex.conj_mul']
    simp only [herm, curvePoint, point, speed, ← hζ, map_mul]
    ring
  rw [← hℓ, hh, im_ofReal_mul]
  exact mul_pos (mul_pos (pow_pos (inv_pos.2 hε.1) 2) (pow_pos (norm_pos_iff.2 (exp_ne_zero _)) 2))
    hpos

/-- The rescaled curve is regular: its velocity never vanishes. -/
theorem deriv_spherePoint_ne_zero (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hε : ε ∈ radii D) (t : ℝ) :
    deriv (B.spherePoint i w ε) t ≠ 0 := fun h => by
  have h' := B.isPositiveCurve_spherePoint i hw hε t
  simp [h, complexCoords, show (⟨0, 0⟩ : ℂ) = 0 from rfl, Fin.sum_univ_two] at h'

/-- Two branches meet only in the same cycle, and then at equal parameters modulo the period. -/
theorem spherePoint_eq_iff (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hε : ε ∈ radii D) {j : Fin B.m}
    {s t : ℝ} (h : B.spherePoint i w ε s = B.spherePoint j w ε t) :
    B.monodromy.SameCycle i j ∧ (i = j → ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  have hP : B.curvePoint i ε (B.turns i * s) = B.curvePoint j ε (B.turns j * t) := by
    have h' := toReal_injective (smul_right_injective _ (inv_ne_zero hε.1.ne') h)
    rw [← unrotate_rotate hw (B.curvePoint i ε (B.turns i * s)), h', unrotate_rotate hw]
  set α := B.curveLog i ε (B.turns i * s) with hα
  set β := B.curveLog j ε (B.turns j * t) with hβ
  simp only [curvePoint, point, ← hα, ← hβ, Prod.mk.injEq] at hP
  obtain ⟨he, hv⟩ := hP
  rw [he] at hv
  have hv' := mul_right_cancel₀ (exp_ne_zero _) hv
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have hβh : β ∈ D.halfPlane := deep_subset_halfPlane (B.curveLog_mem j _ hε)
  rw [hn, B.shift_zpow n i β hβh] at hv'
  have hj : (B.monodromy ^ n) i = j := B.injective _ _ β hβh hv'
  refine ⟨⟨n, hj⟩, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ := (B.zpow_apply_eq_iff i).1 hj
  refine ⟨q, ?_⟩
  have him := congrArg Complex.im hn
  simp [hα, hβ, curveLog, logPoint] at him
  have hne : (B.turns i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (B.turns_pos i).ne'
  refine mul_left_cancel₀ hne ?_
  rw [hq] at him
  push_cast at him
  linarith

/-- Every small zero lies on some branch. -/
theorem exists_curvePoint_eq (hε : ε ∈ radii D) {q : ℂ × ℂ} (hq : (herm q q).re = ε ^ 2)
    (h0 : G q = 0) : ∃ i s, B.curvePoint i ε s = q := by
  have hε0 := hε.1
  have hle : ‖q‖ ≤ ε := norm_le_of_herm_le hε0.le hq.le
  have hne : q ≠ 0 := fun h => by
    simp [h, herm] at hq
    nlinarith
  have hδ : Real.exp D.reach < D.δ := by
    refine (Real.exp_lt_exp.2 (?_ : D.reach < Real.log D.δ)).trans_eq (Real.exp_log D.δ_pos)
    rw [reach]
    linarith [D.one_le]
  have hεδ : ε < D.δ := hε.2.trans hδ
  have hcone := D.cone q hne
    (hle.trans_lt (hεδ.trans_le (le_mul_of_one_le_left D.δ_pos.le D.one_le))) h0
  have hx : q.1 ≠ 0 := fun h => by
    rw [h, norm_zero, mul_zero] at hcone
    exact (norm_nonneg _).not_gt hcone
  set ζ := log q.1 with hζ
  have hre : ζ.re < D.reach + 1 := by
    rw [hζ, log_re]
    have := (Real.log_le_log (norm_pos_iff.2 hx) ((norm_fst_le q).trans hle)).trans_lt
      ((Real.log_lt_iff_lt_exp hε0).2 hε.2)
    linarith
  have hhalf : ζ ∈ D.halfPlane := deep_subset_halfPlane hre
  have hpt : point (ζ, q.2 / q.1) = q := by
    simp [point, hζ, exp_log hx, div_mul_cancel₀ _ hx]
  have hv : ‖q.2 / q.1‖ ≤ D.C := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]
    exact hcone.le
  obtain ⟨i, hi⟩ := B.exhaust ζ hhalf _ hv (by rw [slopeEq, hpt]; exact h0)
  refine ⟨i, ζ.im, ?_⟩
  have hlog : logPoint ζ.re ζ.im = ζ := by simp [logPoint]
  have hrad : ζ.re = B.radiusLog i ε ζ.im := by
    refine B.eq_radiusLog i hε hre ?_
    rw [hlog, ← B.herm_point_self i, hi, hpt, hq]
  rw [curvePoint, curveLog, ← hrad, hlog, hi, hpt]

/-- The germ vanishes on the curve of a branch. -/
theorem slopeEq_curvePoint (s : ℝ) (hε : ε ∈ radii D) : G (B.curvePoint i ε s) = 0 :=
  B.slopeEq_eq_zero i _ (deep_subset_halfPlane (B.curveLog_mem i s hε))

end Branches

/-- **The links of the germ at all small radii, as one smooth family.** -/
theorem exists_linkFamily {f : convergentSeries} {w : ℂ × ℂ}
    (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (D : RootDisc (germFun f ∘ rotate w)) :
    ∃ (k : ℕ)
      (L : Branches.radii D → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      (∀ ε : Branches.radii D, IsLinkAtRadius f ε (L ε)) ∧
      ∀ (i : Fin k.succ) (c : ℝ → ℝ) (hc : ∀ u, c u ∈ Branches.radii D), ContDiff ℝ ∞ c →
        ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          ((L ⟨c p.1, hc p.1⟩ i p.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) := by
  classical
  obtain ⟨B⟩ := D.exists_branches
  let s := Equiv.Perm.SameCycle.setoid B.monodromy
  obtain ⟨N, ⟨idx⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero
    (Fin.pos_iff_nonempty.2 ⟨idx ⟦⟨0, B.m_pos⟩⟧⟩).ne'
  let rep : Fin (k + 1) → Fin B.m := fun c => (idx.symm c).out
  have hrep : ∀ c d, B.monodromy.SameCycle (rep c) (rep d) → c = d := fun c d h =>
    idx.symm.injective (by simpa [rep] using Quotient.sound (s := s) h)
  have hinj : ∀ ε ∈ Branches.radii D, ∀ (c d : Fin (k + 1)) (x y : ℝ),
      B.spherePoint (rep c) w ε x = B.spherePoint (rep d) w ε y →
        c = d ∧ ∃ n : ℤ, x - y = n * (2 * Real.pi) := by
    intro ε hε c d x y h
    obtain ⟨h1, h2⟩ := B.spherePoint_eq_iff (rep c) hw hε h
    obtain rfl := hrep c d h1
    exact ⟨rfl, h2 rfl⟩
  let L : Branches.radii D → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ :=
    fun ε =>
    Knot.Link.ofSphereCurve (fun c => B.spherePoint (rep c) w ε)
      (fun c => B.contDiff_spherePoint (rep c) ε.2)
      (fun c t => B.spherePoint_mem (rep c) hw t ε.2)
      (fun c => B.periodic_spherePoint (rep c) ε.2)
      (fun c t => B.deriv_spherePoint_ne_zero (rep c) hw ε.2 t)
      (hinj ε ε.2)
  refine ⟨k, L, fun ε => ⟨?_, fun c => B.isPositiveCurve_spherePoint (rep c) hw ε.2⟩,
    fun c γ hγ hγs => ?_⟩
  · obtain ⟨ε, hε⟩ := ε
    have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.1.ne'
    ext p
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, zeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, t, rfl⟩
      show germFun f ((ε : ℂ) * complexCoords (B.spherePoint (rep c) w ε t) 0,
        (ε : ℂ) * complexCoords (B.spherePoint (rep c) w ε t) 1) = 0
      rw [B.complexCoords_spherePoint]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, mul_inv_cancel₀ hε',
        one_mul, Prod.mk.eta]
      exact B.slopeEq_curvePoint (rep c) _ hε
    · intro hp
      set z : ℂ × ℂ := ((ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
        (ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) with hz
      have hzero : (germFun f ∘ rotate w) (unrotate w z) = 0 := by
        rw [Function.comp_apply, rotate_unrotate hw]
        exact hp
      have hnorm : (herm (unrotate w z) (unrotate w z)).re = ε ^ 2 := by
        rw [← herm_rotate hw, rotate_unrotate hw]
        have h := norm_sq_complexCoords (p : EuclideanSpace ℝ (Fin 4))
        rw [mem_sphere_zero_iff_norm.1 p.2, one_pow] at h
        have e : herm z z = ((ε ^ 2 : ℝ) : ℂ) *
            herm (complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
              complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1)
              (complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
                complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) := by
          simp [hz, herm]
          ring
        rw [e, re_ofReal_mul, h, mul_one]
      obtain ⟨j, θ, hj⟩ := B.exists_curvePoint_eq hε hnorm hzero
      set c := idx ⟦j⟧ with hc
      obtain ⟨n, hn⟩ : B.monodromy.SameCycle (rep c) j :=
        Quotient.exact (s := s) (by simp [rep, hc])
      have hturns : (B.turns (rep c) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (B.turns_pos _).ne'
      refine ⟨c, (θ + n * (2 * Real.pi)) / B.turns (rep c), Subtype.ext ?_⟩
      show B.spherePoint (rep c) w ε _ = _
      rw [Branches.spherePoint, mul_div_cancel₀ _ hturns, B.curvePoint_add_int_period _ θ n hε,
        hn, hj, rotate_unrotate hw,
        show z = (ε : ℂ) • (complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
          complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) by simp [hz]]
      rw [show ∀ v : ℂ × ℂ, (ε : ℂ) • v = ε • v from fun v => Complex.coe_smul ε v, map_smul,
        smul_smul, inv_mul_cancel₀ hε.1.ne', one_smul, toReal_complexCoords]
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => B.spherePoint (rep c) w (γ p.1) p.2) p
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ => B.spherePoint (rep c) w q.1 q.2)
      (f := fun q : ℝ × ℝ => (γ q.1, q.2)) p (B.contDiffAt_spherePoint (rep c) (hγ p.1))
      ((hγs.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

end RootDisc

end SkeinStructure.PlaneCurve
