import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TunnelSlide
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndCentral
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# The standard curves of the four-punctured sphere in a half plane

The half plane `x - y > -3/2` without the three points `(-1, -1)`, `(1, -1)` and `(1, 1)` is a
model of the sphere with four punctures that is carried to itself by the half twists of the plat
model about `(0, -1)` and `(1, 0)`. The circles of radius `8/5` about these two centres and the
small circles about the three points are exactly fixed or exchanged by the twists, as is a curve
around all three.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.markedPlane`: the surface.
* `Canon.Skein.FourPuncturedSphere.twistMap`: the half twists.
* `Canon.Skein.FourPuncturedSphere.pairLoop`: the loops around two neighbouring points.
* `Canon.Skein.FourPuncturedSphere.holeLoop`, `Canon.Skein.FourPuncturedSphere.outerLoop`: the
  peripheral loops, which are central in the skein algebra.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.PlatModel

/-- The three punctures in the half plane. -/
def puncture : Fin 3 → ℝ × ℝ := ![(-1, -1), (1, -1), (1, 1)]

/-- The half plane without the three punctures. -/
def markedPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p | -(3 / 2) < p.1 - p.2} ∩ (range puncture)ᶜ,
    (isOpen_lt continuous_const (by fun_prop)).inter (finite_range _).isClosed.isOpen_compl⟩

lemma mem_markedPlane {p : ℝ × ℝ} :
    p ∈ markedPlane ↔ -(3 / 2) < p.1 - p.2 ∧ ∀ i, p ≠ puncture i := by
  show p ∈ {p : ℝ × ℝ | -(3 / 2) < p.1 - p.2} ∩ (range puncture)ᶜ ↔ _
  simp [eq_comm]

/-- The orientation of the plane. -/
def orientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  Torus.planeManifoldOrientation.restrict markedPlane

/-- The centres of the two half twists. -/
def centre : Fin 2 → ℝ × ℝ := ![(0, -1), (1, 0)]

/-- The two punctures that a half twist exchanges. -/
def swapped : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]

lemma planeTwist_of_le {c p : ℝ × ℝ} {k : ℤ} (hk : k = 1 ∨ k = -1)
    (h : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ 5 / 4) :
    planeTwist c k p = (2 * c.1 - p.1, 2 * c.2 - p.2) := by
  have : twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  rcases hk with rfl | rfl
  · exact planeTwist_one_of_le h
  · simp only [planeTwist_apply, twistFun, this, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      mul_one, cos_neg, sin_neg, cos_pi, sin_pi]
    ext <;> ring

lemma planeTwist_puncture (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) (i : Fin 3) :
    planeTwist (centre v) k (puncture i) = puncture (swapped v i) := by
  fin_cases v <;> fin_cases i
  all_goals first
    | (rw [planeTwist_of_le hk (by norm_num [centre, puncture])]
       simp [centre, puncture, swapped, Equiv.swap_apply_def, Fin.ext_iff]; norm_num; done)
    | (rw [planeTwist_of_two_le _ (by norm_num [centre, puncture])]
       simp [puncture, swapped, Equiv.swap_apply_def, Fin.ext_iff])

lemma exists_puncture_eq (v : Fin 2) (k : ℤ) (i : Fin 3) :
    ∃ j, planeTwist (centre v) k (puncture i) = puncture j := by
  induction k using Int.induction_on generalizing i with
  | zero => exact ⟨i, twistFun_zero _ _⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih (swapped v i)
    exact ⟨j, by rw [← planeTwist_planeTwist, planeTwist_puncture v (.inl rfl), hj]⟩
  | pred n ih =>
    obtain ⟨j, hj⟩ := ih (swapped v i)
    exact ⟨j, by
      rw [sub_eq_add_neg, ← planeTwist_planeTwist, planeTwist_puncture v (.inr rfl), hj]⟩

lemma centre_sub (v : Fin 2) : (centre v).1 - (centre v).2 = 1 := by
  fin_cases v <;> norm_num [centre]

lemma planeTwist_mem (v : Fin 2) (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ markedPlane) :
    planeTwist (centre v) k p ∈ markedPlane := by
  rw [mem_markedPlane] at hp ⊢
  refine ⟨?_, fun i h => ?_⟩
  · by_cases hd : 2 ≤ (p.1 - (centre v).1) ^ 2 + (p.2 - (centre v).2) ^ 2
    · rw [planeTwist_of_two_le k hd]
      exact hp.1
    · have hr := twistFun_radius (centre v) k p
      rw [← planeTwist_apply] at hr
      nlinarith [centre_sub v, sq_nonneg ((planeTwist (centre v) k p).1 - (centre v).1 +
        ((planeTwist (centre v) k p).2 - (centre v).2))]
  · obtain ⟨j, hj⟩ := exists_puncture_eq v (-k) i
    refine hp.2 j ?_
    rw [← hj, ← h, planeTwist_planeTwist, neg_add_cancel]
    exact (twistFun_zero _ _).symm

/-- A power of a half twist of the marked plane. -/
def twistMap (v : Fin 2) (k : ℤ) (p : markedPlane) : markedPlane :=
  ⟨planeTwist (centre v) k p, planeTwist_mem v k p.2⟩

lemma contMDiff_twistMap (v : Fin 2) (k : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (twistMap v k) :=
  (ContMDiff.subtypeVal_comp_iff markedPlane _).1
    ((planeTwist (centre v) k).contMDiff.comp contMDiff_subtype_val)

lemma twistMap_twistMap (v : Fin 2) (j k : ℤ) (p : markedPlane) :
    twistMap v j (twistMap v k p) = twistMap v (j + k) p :=
  Subtype.ext (planeTwist_planeTwist _ _ _ _)

@[simp] lemma twistMap_zero (v : Fin 2) : twistMap v 0 = id :=
  funext fun _ => Subtype.ext (twistFun_zero _ _)

lemma twistMap_injective (v : Fin 2) (k : ℤ) : Injective (twistMap v k) :=
  LeftInverse.injective (g := twistMap v (-k)) fun p => by
    rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]

lemma mfderiv_twistMap (v : Fin 2) (k : ℤ) (p : markedPlane) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (twistMap v k) p = fderiv ℝ (planeTwist (centre v) k) p := by
  have hv := (contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℝ × ℝ)) (U := markedPlane)
    ).mdifferentiable (by simp)
  have h₁ := mfderiv_comp p (hv (twistMap v k p))
    ((contMDiff_twistMap v k).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp p
    ((planeTwist (centre v) k).contMDiff.mdifferentiableAt (by simp)) (hv p)
  rw [mfderiv_opens_val] at h₁
  rw [mfderiv_opens_val, mfderiv_eq_fderiv] at h₂
  exact ContinuousLinearMap.ext fun w =>
    (DFunLike.congr_fun h₁ w).symm.trans (DFunLike.congr_fun h₂ w)

lemma isOrientationPreserving_twistMap (v : Fin 2) (k : ℤ) :
    IsOrientationPreserving orientation orientation (twistMap v k) := fun p => by
  rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (twistMap v k) p =
      fderiv ℝ (planeTwist (centre v) k) p from mfderiv_twistMap v k p]
  simp only [orientation, Torus.planeManifoldOrientation,
    ManifoldOrientation.restrict_ofVectorSpace_orient]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_planeTwist_pos _ _ _)

/-- A smooth periodic immersion of the plane with values in an open set and injective up to the
period, as a simple closed curve. -/
def planeCurve {U : TopologicalSpace.Opens (ℝ × ℝ)} (f : ℝ → ℝ × ℝ) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ t, f t ∈ U)
    (hper : Periodic f 1) (hinj : ∀ s t, f s = f t → ∃ n : ℤ, t = s + n)
    (himm : ∀ t, deriv f t ≠ 0) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U where
  toFun t := ⟨f t, hm t⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1 hf.contMDiff
  periodic t := Subtype.ext (hper t)
  injective_mod s t h := hinj s t (congrArg Subtype.val h)
  immersion t h0 := by
    apply himm t
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t => (⟨f t, hm t⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U _).1 hf.contMDiff
    have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp) (x := t))
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f t (1 : ℝ) = 0 := by
      rw [show f = Subtype.val ∘ (fun t => (⟨f t, hm t⟩ : U)) from rfl, hd]
      exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Subtype.val
        (⟨f t, hm t⟩ : U) w) h0).trans (ContinuousLinearMap.map_zero _)
    rw [mfderiv_eq_fderiv] at h1
    exact h1

@[simp] lemma coe_planeCurve {U : TopologicalSpace.Opens (ℝ × ℝ)} {f : ℝ → ℝ × ℝ}
    {hf : ContDiff ℝ ∞ f} {hm hper hinj himm} (t : ℝ) :
    (planeCurve (U := U) f hf hm hper hinj himm t : ℝ × ℝ) = f t := rfl

/-- The point at angle `2 π t` of the ellipse with centre `O` and conjugate semi-diameters `U`
and `V`. -/
def ellipsePoint (O U V : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  O + cos (2 * π * t) • U + sin (2 * π * t) • V

lemma contDiff_ellipsePoint (O U V : ℝ × ℝ) : ContDiff ℝ ∞ (ellipsePoint O U V) := by
  unfold ellipsePoint; fun_prop

lemma periodic_ellipsePoint (O U V : ℝ × ℝ) : Periodic (ellipsePoint O U V) 1 := fun t => by
  simp only [ellipsePoint, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

lemma exists_int_of_cos_eq_sin_eq {s t : ℝ} (hc : cos (2 * π * s) = cos (2 * π * t))
    (hs : sin (2 * π * s) = sin (2 * π * t)) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs.symm)
  exact ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hn)⟩

section

variable {O U V : ℝ × ℝ} (h : U.1 * V.2 - U.2 * V.1 ≠ 0)
include h

lemma eq_zero_of_smul_add_smul {a b : ℝ} (e : a • U + b • V = 0) : a = 0 ∧ b = 0 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e
  exact ⟨by simpa [h] using (by linear_combination V.2 * e.1 - V.1 * e.2 :
      a * (U.1 * V.2 - U.2 * V.1) = 0),
    by simpa [h] using (by linear_combination U.1 * e.2 - U.2 * e.1 :
      b * (U.1 * V.2 - U.2 * V.1) = 0)⟩

lemma ellipsePoint_injective (s t : ℝ) (e : ellipsePoint O U V s = ellipsePoint O U V t) :
    ∃ n : ℤ, t = s + n := by
  have e' : (cos (2 * π * s) - cos (2 * π * t)) • U + (sin (2 * π * s) - sin (2 * π * t)) • V = 0 :=
      by
    simp only [ellipsePoint] at e
    linear_combination (norm := module) e
  obtain ⟨hc, hs⟩ := eq_zero_of_smul_add_smul h e'
  exact exists_int_of_cos_eq_sin_eq (sub_eq_zero.1 hc) (sub_eq_zero.1 hs)

lemma deriv_ellipsePoint_ne (t : ℝ) : deriv (ellipsePoint O U V) t ≠ 0 := by
  have ht := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at ht
  have hd : HasDerivAt (ellipsePoint O U V)
      ((-sin (2 * π * t) * (2 * π)) • U + (cos (2 * π * t) * (2 * π)) • V) t :=
    ((ht.cos.smul_const U).const_add O).add (ht.sin.smul_const V)
  rw [hd.deriv]
  intro e
  obtain ⟨hs, hc⟩ := eq_zero_of_smul_add_smul h e
  simp [Real.pi_ne_zero] at hs hc
  simpa [hs, hc] using Real.sin_sq_add_cos_sq (2 * π * t)

end

/-- A circle in the marked plane. -/
def roundLoop (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (hm : ∀ t, ellipsePoint c (r, 0) (0, r) t ∈ markedPlane) :
    SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  planeCurve (ellipsePoint c (r, 0) (0, r)) (contDiff_ellipsePoint _ _ _) hm
    (periodic_ellipsePoint _ _ _)
    (ellipsePoint_injective (by simp [hr.ne'])) (deriv_ellipsePoint_ne (by simp [hr.ne']))

lemma ellipsePoint_round (c : ℝ × ℝ) (r t : ℝ) :
    ((ellipsePoint c (r, 0) (0, r) t).1 - c.1) ^ 2 +
      ((ellipsePoint c (r, 0) (0, r) t).2 - c.2) ^ 2 = r ^ 2 := by
  simp [ellipsePoint]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)

/-- A circle lies in the marked plane if it is inside the half plane and no puncture is on it. -/
lemma round_mem {c : ℝ × ℝ} {r : ℝ} (hh : (c.1 - c.2 + 3 / 2) ^ 2 > 2 * r ^ 2)
    (hc : -(3 / 2) < c.1 - c.2)
    (hp : ∀ i, ((puncture i).1 - c.1) ^ 2 + ((puncture i).2 - c.2) ^ 2 ≠ r ^ 2) (t : ℝ) :
    ellipsePoint c (r, 0) (0, r) t ∈ markedPlane := by
  have e := ellipsePoint_round c r t
  set q := ellipsePoint c (r, 0) (0, r) t
  refine mem_markedPlane.2 ⟨?_, fun i h => hp i (h ▸ e)⟩
  by_contra hq
  nlinarith [sq_nonneg (q.1 - c.1 + (q.2 - c.2))]

/-- The loop around the two punctures that a half twist exchanges. -/
def pairLoop (v : Fin 2) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  roundLoop (centre v) (r := 8 / 5) (by norm_num) (round_mem (by rw [centre_sub]; norm_num)
    (by rw [centre_sub]; norm_num)
    fun i => by fin_cases v <;> fin_cases i <;> norm_num [centre, puncture])

/-- The small loop around a puncture. -/
def holeLoop (i : Fin 3) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  roundLoop (puncture i) (r := 1 / 10) (by norm_num)
    (round_mem (by fin_cases i <;> norm_num [puncture]) (by fin_cases i <;> norm_num [puncture])
      fun j => by fin_cases i <;> fin_cases j <;> norm_num [puncture])

/-- Coordinates of the half plane: `x + y` and a logarithm of the distance to its edge, both
zero at `(1, -1)`. -/
def halfPlanePoint (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + 7 / 2 * exp q.2 - 3 / 2) / 2, (q.1 - 7 / 2 * exp q.2 + 3 / 2) / 2)

lemma contDiff_halfPlanePoint : ContDiff ℝ ∞ halfPlanePoint := by
  unfold halfPlanePoint; fun_prop

/-- The inverse coordinates. -/
def halfPlaneCoord (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, log (2 / 7 * (p.1 - p.2 + 3 / 2)))

lemma halfPlaneCoord_point (q : ℝ × ℝ) : halfPlaneCoord (halfPlanePoint q) = q := by
  refine Prod.ext ?_ ?_
  · simp [halfPlaneCoord, halfPlanePoint]; ring
  · simp only [halfPlaneCoord, halfPlanePoint]
    rw [show 2 / 7 * ((q.1 + 7 / 2 * exp q.2 - 3 / 2) / 2 - (q.1 - 7 / 2 * exp q.2 + 3 / 2) / 2 +
      3 / 2) = exp q.2 by ring, log_exp]

lemma halfPlanePoint_coord {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) :
    halfPlanePoint (halfPlaneCoord p) = p := by
  simp only [halfPlanePoint, halfPlaneCoord, exp_log
      (show 0 < 2 / 7 * (p.1 - p.2 + 3 / 2) by linarith)]
  ext <;> ring

lemma abs_log_lt_two {u : ℝ} (h₁ : 1 / 7 ≤ u) (h₂ : u ≤ 9 / 7) : |log u| < 2 := by
  have e : (7 : ℝ) < exp 2 := by
    have h' := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h'
    linarith
  rw [abs_lt, lt_log_iff_exp_lt (by linarith), log_lt_iff_lt_exp (by linarith)]
  refine ⟨lt_of_lt_of_le ?_ h₁, by linarith⟩
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  linarith

/-- The discs of the two twists have small half plane coordinates. -/
lemma halfPlaneCoord_lt {v : Fin 2} {p : ℝ × ℝ}
    (h : (p.1 - (centre v).1) ^ 2 + (p.2 - (centre v).2) ^ 2 ≤ 2) :
    (halfPlaneCoord p).1 ^ 2 + (halfPlaneCoord p).2 ^ 2 < 16 := by
  have hc := centre_sub v
  have hs : (centre v).1 + (centre v).2 = 1 ∨ (centre v).1 + (centre v).2 = -1 := by
    fin_cases v <;> norm_num [centre]
  have h₁ : |p.1 + p.2| ≤ 3 := by
    rw [abs_le]
    rcases hs with e | e <;> constructor <;>
      nlinarith [sq_nonneg (p.1 - (centre v).1 - (p.2 - (centre v).2))]
  have h₂ := abs_log_lt_two (u := 2 / 7 * (p.1 - p.2 + 3 / 2))
    (by nlinarith [sq_nonneg (p.1 - (centre v).1 + (p.2 - (centre v).2))])
    (by nlinarith [sq_nonneg (p.1 - (centre v).1 + (p.2 - (centre v).2))])
  simp only [halfPlaneCoord]
  nlinarith [sq_abs (p.1 + p.2), sq_abs (log (2 / 7 * (p.1 - p.2 + 3 / 2))),
    abs_nonneg (p.1 + p.2), abs_nonneg (log (2 / 7 * (p.1 - p.2 + 3 / 2)))]

lemma puncture_coord_lt (i : Fin 3) :
    (halfPlaneCoord (puncture i)).1 ^ 2 + (halfPlaneCoord (puncture i)).2 ^ 2 < 16 := by
  fin_cases i
  · exact halfPlaneCoord_lt (v := 0) (by norm_num [centre, puncture])
  · exact halfPlaneCoord_lt (v := 0) (by norm_num [centre, puncture])
  · exact halfPlaneCoord_lt (v := 1) (by norm_num [centre, puncture])

lemma halfPlanePoint_mem {q : ℝ × ℝ} (hq : 16 ≤ q.1 ^ 2 + q.2 ^ 2) :
    halfPlanePoint q ∈ markedPlane := by
  refine mem_markedPlane.2 ⟨?_, fun i h => ?_⟩
  · simp only [halfPlanePoint]; linarith [exp_pos q.2]
  · have := puncture_coord_lt i
    rw [← h, halfPlaneCoord_point] at this
    linarith

/-- The loop around all three punctures. -/
def outerLoop : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  planeCurve (fun t => halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t))
    (contDiff_halfPlanePoint.comp (contDiff_ellipsePoint _ _ _))
    (fun t => halfPlanePoint_mem (by
      have := ellipsePoint_round 0 4 t; simp at this; linarith))
    ((periodic_ellipsePoint _ _ _).comp halfPlanePoint)
    (fun s t e => ellipsePoint_injective (O := 0) (U := (4, 0)) (V := (0, 4)) (by simp) s t
      (by simpa [halfPlaneCoord_point] using congrArg halfPlaneCoord e))
    fun t e => by
      apply deriv_ellipsePoint_ne (O := 0) (U := (4, 0)) (V := (0, 4)) (by simp) t
      have he : ellipsePoint 0 (4, 0) (0, 4) =
          halfPlaneCoord ∘ fun t => halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t) :=
        funext fun t => (halfPlaneCoord_point _).symm
      have hd : DifferentiableAt ℝ halfPlaneCoord
          (halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)) := by
        have : 2 / 7 * ((halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)).1 -
            (halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)).2 + 3 / 2) ≠ 0 := by
          simp only [halfPlanePoint]; ring_nf; exact (exp_pos _).ne'
        unfold halfPlaneCoord
        fun_prop (disch := exact this)
      have hg : DifferentiableAt ℝ (fun t => halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)) t :=
        (contDiff_halfPlanePoint.comp (contDiff_ellipsePoint _ _ _)).differentiable (by simp) t
      rw [he, ← fderiv_apply_one_eq_deriv, fderiv_comp t hd hg,
        ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, e, map_zero]

/-- The coordinates of the half plane vanish only at `(1, -1)`. -/
lemma halfPlaneCoord_ne_zero (p : markedPlane) : halfPlaneCoord p ≠ 0 := fun h => by
  have h' := halfPlanePoint_coord (mem_markedPlane.1 p.2).1
  rw [h] at h'
  exact (mem_markedPlane.1 p.2).2 1 (h'.symm.trans (by norm_num [halfPlanePoint, puncture]))

/-- The point of the plane of a complex number. -/
private abbrev planePoint (z : ℂ) : ℝ × ℝ := Complex.equivRealProdCLM z

private lemma planePoint_sq (z : ℂ) : (planePoint z).1 ^ 2 + (planePoint z).2 ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [planePoint, Complex.equivRealProdCLM_apply]
  ring

/-- A loop is peripheral if a punctured disc with boundary on it embeds with a continuous
retraction. -/
private lemma isPeripheral_of_retraction {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (f : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} → markedPlane) (g : markedPlane → {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1})
    (hf : Continuous f) (hg : Continuous g) (hgf : LeftInverse g f)
    (hγ : ∀ z : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}, ∀ t, (z : ℂ) = (cos (2 * π * t) : ℝ) +
      (sin (2 * π * t) : ℝ) * Complex.I → f z = γ t) :
    γ.IsPeripheral := by
  refine ⟨f, hgf.isClosedEmbedding hg hf, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z / (2 * π), (hγ z _ ?_).symm⟩
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    have := Complex.norm_mul_cos_add_sin_mul_I (z : ℂ)
    rw [show ‖(z : ℂ)‖ = 1 from hz, Complex.ofReal_one, one_mul] at this
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact this.symm
  · rintro _ ⟨t, rfl⟩
    set w : ℂ := (cos (2 * π * t) : ℝ) + (sin (2 * π * t) : ℝ) * Complex.I
    have hw : ‖w‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm,
        Complex.normSq_add_mul_I]
      exact cos_sq_add_sin_sq _
    exact ⟨⟨w, norm_pos_iff.1 (hw ▸ one_pos), hw.le⟩, hw, hγ _ t rfl⟩

/-- The small loops are peripheral. -/
lemma isPeripheral_holeLoop (i : Fin 3) : (holeLoop i).IsPeripheral := by
  have hm : ∀ z : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1},
      puncture i + (1 / 10 : ℝ) • planePoint z ∈ markedPlane := by
    rintro ⟨z, hz0, hz1⟩
    have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    refine mem_markedPlane.2 ⟨?_, fun j hj => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      fin_cases i <;> simp [puncture] <;>
        nlinarith [sq_nonneg (1 + z.re), sq_nonneg (1 - z.im)]
    · have h0 : 0 < ‖z‖ ^ 2 := by positivity
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hj
      fin_cases i <;> fin_cases j <;> simp [puncture] at hj <;> nlinarith
  have hne : ∀ p : markedPlane, Complex.equivRealProdCLM.symm
      ((10 : ℝ) • ((p : ℝ × ℝ) - puncture i)) ≠ 0 := fun p h => (mem_markedPlane.1 p.2).2 i <| by
    simpa [sub_eq_zero] using h
  refine isPeripheral_of_retraction (fun z => ⟨_, hm z⟩)
      (fun p => ⟨(1 / max 1 ‖Complex.equivRealProdCLM.symm
      ((10 : ℝ) • ((p : ℝ × ℝ) - puncture i))‖) • Complex.equivRealProdCLM.symm
      ((10 : ℝ) • ((p : ℝ × ℝ) - puncture i)), smul_ne_zero (by positivity) (hne p), ?_⟩)
    (by fun_prop) ?_ ?_ ?_
  · rw [norm_smul, norm_div, norm_one, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
  · refine Continuous.subtype_mk ?_ _
    fun_prop (disch := intro; positivity)
  · rintro ⟨z, hz0, hz1⟩
    apply Subtype.ext
    have e : Complex.equivRealProdCLM.symm
        ((10 : ℝ) • (puncture i + (1 / 10 : ℝ) • planePoint z - puncture i)) = z := by
      rw [add_sub_cancel_left, smul_smul]
      norm_num [planePoint, Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_apply,
        Complex.re_add_im]
    simp only [e, max_eq_left hz1, div_one, one_smul]
  · rintro z t hz
    apply Subtype.ext
    show puncture i + (1 / 10 : ℝ) • planePoint z =
      ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t
    rw [hz, ellipsePoint]
    generalize cos (2 * π * t) = c, sin (2 * π * t) = s
    simp [planePoint, Complex.equivRealProdCLM_apply, add_assoc]
    constructor <;> ring

/-- The loop around all three punctures is peripheral. -/
lemma isPeripheral_outerLoop : outerLoop.IsPeripheral := by
  have hm : ∀ z : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1},
      halfPlanePoint ((4 / ‖(z : ℂ)‖ ^ 2) • planePoint z) ∈ markedPlane := by
    rintro ⟨z, hz0, hz1⟩
    refine halfPlanePoint_mem ?_
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, planePoint_sq]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hz1 hn.le, pow_pos hn 2]
  have hc : Continuous fun p : markedPlane => Complex.equivRealProdCLM.symm (halfPlaneCoord p) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop)
      (Continuous.log (by fun_prop) fun p => ?_))
    have := (mem_markedPlane.1 p.2).1
    linarith
  refine isPeripheral_of_retraction (fun z => ⟨_, hm z⟩) (fun p =>
      ⟨(4 / max 16 (‖Complex.equivRealProdCLM.symm (halfPlaneCoord p)‖ ^ 2)) •
        Complex.equivRealProdCLM.symm (halfPlaneCoord p),
        smul_ne_zero (by positivity) (by simpa using halfPlaneCoord_ne_zero p), ?_⟩)
    ?_ ?_ ?_ ?_
  · rw [norm_smul, norm_div, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one (by positivity)]
    rcases le_total ‖Complex.equivRealProdCLM.symm (halfPlaneCoord p)‖ 4 with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by nlinarith)
  · refine Continuous.subtype_mk (contDiff_halfPlanePoint.continuous.comp ?_) _
    fun_prop (disch := exact fun z => pow_ne_zero _ (norm_ne_zero_iff.2 z.2.1))
  · refine Continuous.subtype_mk ?_ _
    fun_prop (disch := intro; positivity)
  · rintro ⟨z, hz0, hz1⟩
    apply Subtype.ext
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    simp only [halfPlaneCoord_point, map_smul]
    rw [show Complex.equivRealProdCLM.symm (planePoint z) = z from
      Complex.equivRealProdCLM.symm_apply_apply z, norm_smul, Real.norm_of_nonneg (by positivity),
      max_eq_right ?_, smul_smul]
    · rw [show 4 / (4 / ‖z‖ ^ 2 * ‖z‖) ^ 2 * (4 / ‖z‖ ^ 2) = 1 by field_simp, one_smul]
    · rw [show 4 / ‖z‖ ^ 2 * ‖z‖ = 4 / ‖z‖ by field_simp, div_pow, le_div_iff₀ (by positivity)]
      nlinarith
  · rintro z t hz
    apply Subtype.ext
    show halfPlanePoint ((4 / ‖(z : ℂ)‖ ^ 2) • planePoint z) =
      halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I, cos_sq_add_sin_sq, ellipsePoint]
    generalize cos (2 * π * t) = c, sin (2 * π * t) = s
    congr 1
    simp [planePoint, Complex.equivRealProdCLM_apply]
    constructor <;> ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The algebra map of a power of a half twist. -/
def twistHom (v : Fin 2) (k : ℤ) : SkeinAlgebra orientation R A →ₐ[R] SkeinAlgebra orientation R A
    :=
  SkeinAlgebra.inducedMap R A (contMDiff_twistMap v k) (twistMap_injective v k)
    (isOrientationPreserving_twistMap v k)

variable {R A}

lemma twistHom_twistHom (v : Fin 2) (k : ℤ) (x : SkeinAlgebra orientation R A) :
    twistHom R A v (-k) (twistHom R A v k x) = x :=
  SkeinAlgebra.map_map_of_leftInverse R A (contMDiff_twistMap v k) (twistMap_injective v k)
    (isOrientationPreserving_twistMap v k) (contMDiff_twistMap v (-k)) (twistMap_injective v (-k))
    (isOrientationPreserving_twistMap v (-k))
    (fun p => by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]) x

/-- A twist takes the skein of a loop to that of its image. -/
lemma twistHom_skein_of_range {v : Fin 2} {k : ℤ}
    {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane} (h : twistMap v k '' γ.range = δ.range) :
    twistHom R A v k (γ.skein orientation R A) = δ.skein orientation R A := by
  obtain ⟨γ', hγ'⟩ := SimpleClosedCurve.exists_image (contMDiff_twistMap v k)
    (contMDiff_twistMap v (-k))
    (fun p => by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]) γ
  refine (SkeinAlgebra.map_mk_flatLift R A (contMDiff_twistMap v k) (twistMap_injective v k)
    (isOrientationPreserving_twistMap v k) γ γ' hγ').trans
    (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_))
  rw [← h, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg range (funext hγ')

/-- A twist fixes the skein of a loop outside its disc. -/
lemma twistHom_skein_of_outside {v : Fin 2} (k : ℤ) {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (h : ∀ t, 2 ≤ ((γ t : ℝ × ℝ).1 - (centre v).1) ^ 2 + ((γ t : ℝ × ℝ).2 - (centre v).2) ^ 2) :
    twistHom R A v k (γ.skein orientation R A) = γ.skein orientation R A :=
  twistHom_skein_of_range <| by
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => Subtype.ext (planeTwist_of_two_le k (h t)))

/-- A half twist fixes the loop around the punctures that it exchanges. -/
theorem twistHom_pairLoop (v : Fin 2) (k : ℤ) :
    twistHom R A v k ((pairLoop v).skein orientation R A) =
      (pairLoop v).skein orientation R A :=
  twistHom_skein_of_outside k fun t =>
    le_of_le_of_eq (by norm_num) (ellipsePoint_round (centre v) (8 / 5) t).symm

/-- Both half twists fix the outer loop. -/
theorem twistHom_outerLoop (v : Fin 2) (k : ℤ) :
    twistHom R A v k (outerLoop.skein orientation R A) = outerLoop.skein orientation R A :=
  twistHom_skein_of_outside k fun t => by
    by_contra! h
    have := halfPlaneCoord_lt (v := v) (p := halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t))
      h.le
    rw [halfPlaneCoord_point] at this
    have e := ellipsePoint_round 0 4 t
    simp at e
    linarith

/-- A half twist exchanges the loops around the punctures that it exchanges. -/
theorem twistHom_holeLoop (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) (i : Fin 3) :
    twistHom R A v k ((holeLoop i).skein orientation R A) =
      (holeLoop (swapped v i)).skein orientation R A := by
  by_cases hi : swapped v i = i
  · rw [hi]
    refine twistHom_skein_of_outside k fun t => ?_
    have e := ellipsePoint_round (puncture i) (1 / 10) t
    show 2 ≤ ((ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t).1 - (centre v).1) ^ 2 +
      ((ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t).2 - (centre v).2) ^ 2
    set q := ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t
    fin_cases v <;> fin_cases i <;>
      simp [swapped, centre, puncture, Equiv.swap_apply_def] at hi e ⊢ <;>
      nlinarith [sq_nonneg (q.1 + 1), sq_nonneg (q.2 - 1), sq_nonneg (q.1 - 1),
        sq_nonneg (q.2 + 1)]
  refine twistHom_skein_of_range ?_
  have key : ∀ t, planeTwist (centre v) k (ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t) =
      ellipsePoint (puncture (swapped v i)) (1 / 10, 0) (0, 1 / 10) (t + 1 / 2) := by
    intro t
    have e := ellipsePoint_round (puncture i) (1 / 10) t
    set q := ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t with hq
    rw [planeTwist_of_le hk]
    · fin_cases v <;> fin_cases i <;>
        simp [swapped, Equiv.swap_apply_def] at hi <;>
        simp [hq, ellipsePoint, swapped, centre, puncture,
          show 2 * π * (t + 2⁻¹) = 2 * π * t + π by ring, cos_add_pi, sin_add_pi] <;>
        constructor <;> ring
    · fin_cases v <;> fin_cases i <;>
        simp [swapped, centre, puncture, Equiv.swap_apply_def] at hi e ⊢ <;>
        nlinarith [sq_nonneg (q.1 + 1), sq_nonneg (q.2 - 1), sq_nonneg (q.1 - 1),
          sq_nonneg (q.2 + 1)]
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨t, rfl⟩
    exact ⟨t + 1 / 2, Subtype.ext (key t).symm⟩
  · rintro - ⟨t, rfl⟩
    refine ⟨t - 1 / 2, Subtype.ext ((key _).trans ?_)⟩
    rw [sub_add_cancel]
    rfl

/-- The powers of a half twist compose by adding the exponents. -/
lemma twistHom_comp (v : Fin 2) (j k : ℤ) (x : SkeinAlgebra orientation R A) :
    twistHom R A v j (twistHom R A v k x) = twistHom R A v (j + k) x := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    rw [map_smul, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    simp only [twistHom, SkeinAlgebra.inducedMap_mk]
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)
    refine Eq.trans ?_ (tangentMap_comp_at _
      ((Skein.contMDiff_thicken (contMDiff_twistMap v j)).mdifferentiable (by simp) _)
      ((Skein.contMDiff_thicken (contMDiff_twistMap v k)).mdifferentiable (by simp) _))
    rw [show Prod.map (twistMap v j) id ∘ Prod.map (twistMap v k) id =
      Prod.map (twistMap v (j + k)) (id : openUnitInterval → openUnitInterval) from
      funext fun p => Prod.ext (twistMap_twistMap v j k p.1) rfl]
    rfl

/-- The trivial power of a half twist is the identity. -/
lemma twistHom_zero (v : Fin 2) (x : SkeinAlgebra orientation R A) : twistHom R A v 0 x = x := by
  have h := twistHom_comp (R := R) (A := A) v (-0) 0 x
  rw [twistHom_twistHom, neg_add_cancel] at h
  exact h.symm

variable (R A)

/-- The small loops are central. -/
theorem commute_holeLoop (i : Fin 3) (x : SkeinAlgebra orientation R A) :
    Commute ((holeLoop i).skein orientation R A) x :=
  SkeinAlgebra.commute_skein_of_isPeripheral (by simp) _ R A (isPeripheral_holeLoop i) x

/-- The loop around all three punctures is central. -/
theorem commute_outerLoop (x : SkeinAlgebra orientation R A) :
    Commute (outerLoop.skein orientation R A) x :=
  SkeinAlgebra.commute_skein_of_isPeripheral (by simp) _ R A isPeripheral_outerLoop x

end Canon.Skein.FourPuncturedSphere

end
