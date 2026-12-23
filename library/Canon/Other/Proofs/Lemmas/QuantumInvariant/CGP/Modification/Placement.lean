import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Graph
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Manifold.PlacedStrand

/-!
# A box round the two coupons

A copy of space in the sphere that is the identity, moved up by one, where the coupons and their
legs are, and stays to the left of the strand on the right. In it the closed diagram with two
coupons is the diagram of the two coupons, and the round curve is a vertical segment.

## Main definitions

* `Canon.ModifiedStrand.chart`, `Canon.ModifiedStrand.boxImage`

## Main results

* `Canon.ModifiedStrand.closing_inter`, `Canon.ModifiedStrand.legs_inter`
* `Canon.ModifiedStrand.strandsAlong_map`: what an image in the sphere covers.
-/

noncomputable section

open Set Real Filter Canon.SlicedTangle
open scoped Topology Manifold ContDiff

namespace Canon.ModifiedStrand

universe u v

/-! ### The chart -/

/-- A function of slope below one that is `0` up to `0` and stays below the identity by at
most one. -/
def squash (u : ℝ) : ℝ := u * expNegInvGlue u

lemma squash_of_nonpos {u : ℝ} (h : u ≤ 0) : squash u = 0 := by
  simp [squash, expNegInvGlue.zero_of_nonpos h]

lemma sub_squash_lt (u : ℝ) : u - squash u < 1 := by
  rcases le_or_gt u 0 with h | h
  · rw [squash_of_nonpos h]; linarith
  · have := add_one_lt_exp (x := -u⁻¹) (by simp [h.ne'])
    have hm := mul_inv_cancel₀ h.ne'
    simp only [squash, expNegInvGlue, not_le.2 h, if_false]
    nlinarith

lemma contDiff_squash : ContDiff ℝ ∞ squash := contDiff_id.mul expNegInvGlue.contDiff

lemma deriv_squash_lt_one (u : ℝ) : deriv squash u < 1 := by
  rcases le_or_gt u 0 with h | h
  · have h0 : HasDerivWithinAt squash 0 (Iic u) u :=
      (hasDerivWithinAt_const u (Iic u) (0 : ℝ)).congr
        (fun v hv => squash_of_nonpos ((mem_Iic.1 hv).trans h)) (squash_of_nonpos h)
    rw [(uniqueDiffWithinAt_Iic u).eq_deriv _
      ((contDiff_squash.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt) h0]
    exact one_pos
  · have hd : HasDerivAt squash (exp (-u⁻¹) * (1 + u⁻¹)) u := by
      have he : HasDerivAt (fun v : ℝ => v * exp (-v⁻¹)) (exp (-u⁻¹) * (1 + u⁻¹)) u := by
        refine ((hasDerivAt_id' u).fun_mul (hasDerivAt_inv h.ne').neg.exp).congr_deriv ?_
        simp
        field_simp
      refine he.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with v hv
      simp [squash, expNegInvGlue, not_le.2 hv]
    rw [hd.deriv, exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one]
    linarith [add_one_lt_exp (inv_ne_zero h.ne')]

lemma strictMono_sub_squash : StrictMono fun u => u - squash u :=
  strictMono_of_deriv_pos fun u => by
    rw [((hasDerivAt_id' u).fun_sub
      (contDiff_squash.differentiable (by simp) u).hasDerivAt).deriv]
    linarith [deriv_squash_lt_one u]

/-- The move of the box: up by one, and squashed to the left of the strand on the right. -/
def lift (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 - squash (x 0 - bulge (x 2) - 1), x 1, x 2 + 1]

lemma lift_of_le {x : EuclideanSpace ℝ (Fin 3)} (h : x 0 ≤ 1 + bulge (x 2)) :
    lift x = x + !₂[0, 0, 1] := by
  rw [lift, squash_of_nonpos (by linarith), sub_zero]
  ext i; fin_cases i <;> simp

lemma lift_lt (x : EuclideanSpace ℝ (Fin 3)) : lift x 0 < 2 + bulge (x 2) := by
  have := sub_squash_lt (x 0 - bulge (x 2) - 1)
  simp [lift]
  linarith

lemma contDiff_lift : ContDiff ℝ ∞ lift := by
  have hp : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [lift]
  · exact (hp 0).sub (contDiff_squash.comp
      (((hp 0).sub (contDiff_bulge.comp (hp 2))).sub contDiff_const))
  · exact hp 1
  · exact (hp 2).add contDiff_const

lemma injective_lift : Function.Injective lift := fun x y h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [lift] at h0 h1 h2
  rw [h2] at h0
  have : x 0 = y 0 := by
    have := strictMono_sub_squash.injective (a₁ := x 0 - bulge (y 2) - 1)
      (a₂ := y 0 - bulge (y 2) - 1) (by linarith)
    linarith
  ext i; fin_cases i <;> simp [this, h1, h2]

lemma fderiv_lift (x v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ lift x v =
    !₂[v 0 - deriv squash (x 0 - bulge (x 2) - 1) * (v 0 - deriv bulge (x 2) * v 2), v 1, v 2] := by
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (pr i) x := fun i =>
    (pr i).hasFDerivAt
  have hd := (contDiff_lift.differentiable (by simp) x).hasFDerivAt
  have hb := (contDiff_bulge.differentiable (by simp) (x 2)).hasDerivAt.comp_hasFDerivAt x (hp 2)
  have hq := (contDiff_squash.differentiable (by simp)
    (x 0 - bulge (x 2) - 1)).hasDerivAt.comp_hasFDerivAt x (((hp 0).fun_sub hb).sub_const 1)
  have e0 := ((pr 0).hasFDerivAt.comp x hd).unique ((hp 0).fun_sub hq)
  have e1 := ((pr 1).hasFDerivAt.comp x hd).unique (hp 1)
  have e2 := ((pr 2).hasFDerivAt.comp x hd).unique ((hp 2).add_const 1)
  have c0 := DFunLike.congr_fun e0 v
  have c1 := DFunLike.congr_fun e1 v
  have c2 := DFunLike.congr_fun e2 v
  simp [pr] at c0 c1 c2
  ext i; fin_cases i <;> simp [c0, c1, c2]

lemma fderiv_lift_of_le {x : EuclideanSpace ℝ (Fin 3)} (h : x 0 ≤ 1 + bulge (x 2))
    (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ lift x v = v := by
  have h0 : deriv squash (x 0 - bulge (x 2) - 1) = 0 := by
    refine (uniqueDiffWithinAt_Iic _).eq_deriv _
      ((contDiff_squash.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt) ?_
    exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr
      (fun w hw => squash_of_nonpos ((mem_Iic.1 hw).trans (by linarith)))
      (squash_of_nonpos (by linarith))
  rw [fderiv_lift, h0]
  ext i; fin_cases i <;> simp

lemma det_fderiv_lift (x : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ lift x).toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_lift]
  linarith [deriv_squash_lt_one (x 0 - bulge (x 2) - 1)]

/-- The copy of space in the sphere. -/
def chart : EuclideanSpace ℝ (Fin 3) → SphereThree := toSphereThree ∘ lift

lemma bijective_mfderiv_lift (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) lift x) := by
  rw [mfderiv_eq_fderiv]
  show Function.Bijective ⇑(fderiv ℝ lift x).toLinearMap
  exact (Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ lift x).toLinearMap).2
      (det_fderiv_lift x).ne'.isUnit)

lemma isLocalDiffeomorphAt_chart (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ chart x :=
  (isLocalDiffeomorphAt_of_injOn isOpen_univ (contMDiff_iff_contDiff.2 contDiff_lift).contMDiffOn
    injective_lift.injOn (fun y _ => bijective_mfderiv_lift y) (mem_univ x)).comp _ _
    (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ (lift x)))

lemma injective_chart : Function.Injective chart := toSphereThree_injective.comp injective_lift

lemma isOrientationPreserving_chart :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) chart :=
  fun x => by
    refine (preservesOrientationAt_toSphereThree (lift x)).comp ?_
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_iff_contDiff.2 contDiff_lift).mdifferentiableAt (by simp))
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) lift x = fderiv ℝ lift x by
      rw [differential, mfderiv_eq_fderiv]]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_lift x)

/-- The image of the box. -/
def boxImage : Set SphereThree :=
  chart '' {x | x 0 ∈ Icc (0 : ℝ) 3 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 2}

lemma mem_boxImage_bounds {p : EuclideanSpace ℝ (Fin 3)} (h : toSphereThree p ∈ boxImage) :
    p 2 ∈ Icc (1 : ℝ) 3 ∧ p 0 < 2 + bulge (p 2 - 1) := by
  obtain ⟨w, hw, e⟩ := h
  obtain rfl := toSphereThree_injective e
  have := lift_lt w
  simp [lift] at this ⊢
  exact ⟨⟨hw.2.2.1, by linarith [hw.2.2.2]⟩, this⟩

lemma mem_boxImage {p : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 ∈ Icc (0 : ℝ) 3) (h1 : p 1 = 0)
    (h2 : p 2 ∈ Icc (1 : ℝ) 3) (hb : p 0 ≤ 1 + bulge (p 2 - 1)) :
    toSphereThree p ∈ boxImage := by
  refine ⟨p - !₂[0, 0, 1], ?_, ?_⟩
  · simp [h1]
    exact ⟨h0, by linarith [h2.1], by linarith [h2.2]⟩
  · show toSphereThree (lift _) = _
    rw [lift_of_le (by simpa using hb), sub_add_cancel]

/-! ### What lies in the box -/

variable {κ : Type u}

/-- A point of a drawing, one layer higher. -/
def raise (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (q.1, q.2.1 + !₂[0, 0, 1], q.2.2)

lemma leg_raise (z p q : ℝ) : leg (1 + z) p q = fun u => leg z p q u + !₂[0, 0, 1] :=
  funext fun u => by ext i; fin_cases i <;> simp [leg]; ring

lemma raise_legs (P V W : κ) : legs P V W 1 = raise '' legs P V W 0 := by
  have h : ∀ (a : κ) (z p q : ℝ),
      drawn a (leg (1 + z) p q) (Icc 0 1) = raise '' drawn a (leg z p q) (Icc 0 1) := by
    intro a z p q
    rw [drawn, drawn, image_image, leg_raise]
    simp [raise, deriv_add_const]
  have h0 := fun a p q => h a 0 p q
  simp only [add_zero] at h0
  simp only [legs, image_union, zero_add, h0, h]

/-- The legs stay in the box and left of the strand on the right. -/
lemma legs_zero_bounds {P V W : κ} {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ legs P V W 0) :
    q.2.1 0 ∈ Icc (0 : ℝ) 3 ∧ q.2.1 1 = 0 ∧ q.2.1 2 ∈ Icc (0 : ℝ) 2 ∧
      q.2.1 0 ≤ 1 + bulge (q.2.1 2) := by
  have hsw : ∀ u, swell u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have easy : ∀ (a : κ) (z p r : ℝ), p ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 →
      z ∈ Icc (0 : ℝ) (5 / 3) → ∀ q ∈ drawn a (leg z p r) (Icc 0 1),
      q.2.1 0 ∈ Icc (0 : ℝ) 3 ∧ q.2.1 1 = 0 ∧ q.2.1 2 ∈ Icc (0 : ℝ) 2 ∧
        q.2.1 0 ≤ 1 + bulge (q.2.1 2) := by
    rintro a z p r hp hr hz _ ⟨u, hu, rfl⟩
    obtain ⟨s0, s1⟩ := hsw u
    simp only [leg]
    have hb := (bulge_mem (z + u / 3)).1
    have h0 : 0 ≤ p + (r - p) * swell u := by nlinarith [hp.1, hr.1, mul_nonneg hr.1 s0]
    have h1 : p + (r - p) * swell u ≤ 1 := by nlinarith [hp.2, hr.2]
    refine ⟨⟨by simpa using h0, ?_⟩, by simp, ⟨?_, ?_⟩, ?_⟩ <;> simp <;>
      linarith [hz.1, hz.2, hu.1, hu.2]
  have right : ∀ q ∈ drawn W (leg (1 + 2 / 3) (7 / 12) 2) (Icc 0 1) ∪
      drawn W (leg (1 + 1) 2 (7 / 12)) (Icc 0 1),
      q.2.1 0 ∈ Icc (0 : ℝ) 3 ∧ q.2.1 1 = 0 ∧ q.2.1 2 ∈ Icc (1 : ℝ) 3 ∧
        q.2.1 0 ≤ 1 + bulge (q.2.1 2 - 1) := by
    rw [← drawn_short, ← shortRightCurve_eq]
    rintro _ ⟨t, ht, rfl⟩
    have := shortRight_le (z := 5 / 3 + 2 * t / 3)
    have := bulge_mem (3 * (5 / 3 + 2 * t / 3) - 5)
    refine ⟨⟨?_, ?_⟩, by simp [shortRightCurve], ⟨?_, ?_⟩, ?_⟩ <;>
      simp [shortRightCurve] <;>
      first
        | linarith [ht.1, ht.2]
        | (simp only [shortRight]; linarith [this.1, this.2])
  rcases hq with ((h | h) | (h | h)) | h
  · exact easy P _ _ _ (by norm_num) (by norm_num) (by norm_num) q h
  · exact easy P _ _ _ (by norm_num) (by norm_num) (by norm_num) q h
  · exact easy V _ _ _ (by norm_num) (by norm_num) (by norm_num) q h
  · exact easy V _ _ _ (by norm_num) (by norm_num) (by norm_num) q h
  · have hraise : raise q ∈ drawn W (leg (1 + 2 / 3) (7 / 12) 2) (Icc 0 1) ∪
        drawn W (leg (1 + 1) 2 (7 / 12)) (Icc 0 1) := by
      simp only [zero_add] at h
      rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact .inl ⟨u, hu, by simp [raise, leg_raise, deriv_add_const]⟩
      · exact .inr ⟨u, hu, by simp [raise, leg_raise, deriv_add_const]⟩
    obtain ⟨a, b, c, d⟩ := right _ hraise
    simp [raise] at a b c d
    exact ⟨a, b, ⟨by linarith [c.1], by linarith [c.2]⟩, d⟩

/-- The segment and the legs lie in the box. -/
lemma legs_inter {P V W : κ} {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ legs P V W 1) : toSphereThree q.2.1 ∈ boxImage := by
  rw [raise_legs] at hq
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨h0, h1, h2, h3⟩ := legs_zero_bounds hw
  refine mem_boxImage ?_ ?_ ?_ ?_ <;> simp [raise]
  exacts [h0, h1, ⟨h2.1, by linarith [h2.2]⟩, h3]

/-- Of the closing pieces only the two ends, running up at `x₀ = 1`, lie left of the strand on
the right between the heights of the box. -/
lemma closing_bounds {a : κ} {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ closing a) (hz : q.2.1 2 ∈ Icc (1 : ℝ) 3)
    (hx : q.2.1 0 < 2 + bulge (q.2.1 2 - 1)) :
    ∃ z ∈ ({1, 3} : Set ℝ), q = (a, !₂[1, 0, z], !₂[0, 0, 1]) := by
  rw [← drawn_closing a (.inl rfl : ovalCurve = ovalCurve ∨ ovalCurve = outerCurve)] at hq
  obtain ⟨θ, hθ, rfl⟩ := hq
  simp [ovalCurve, point] at hz hx
  have hs : |sin θ| ≤ 4 / 5 := by
    obtain ⟨h1, h2⟩ := hz
    simp only [height] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc : cos θ < 0 := by
    rcases lt_trichotomy (cos θ) 0 with h | h | h
    · exact h
    · nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ), abs_nonneg (sin θ)]
    · rw [(rightward h).1, bend_of_mem hz] at hx
      linarith
  have hs' : 4 / 5 ≤ |sin θ| := by
    have hA0 : 0 ≤ arcsin (4 / 5) := arcsin_nonneg.2 (by norm_num)
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ - 2 * π))
      (show π - arcsin (4 / 5) ≤ π by linarith) (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    rw [cos_abs, cos_sub_two_pi, cos_pi_sub, cos_arcsin,
      show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
    nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ), abs_nonneg (sin θ)]
  have habs : |sin θ| = 4 / 5 := le_antisymm hs hs'
  refine ⟨height θ, ?_, ?_⟩
  · simp only [height]
    rcases abs_choice (sin θ) with e | e <;> rw [e] at habs
    · exact .inl (by linarith)
    · exact .inr (show 2 - 5 / 4 * sin θ = 3 by linarith)
  · obtain ⟨h1, -⟩ := leftward hc
    have h0 : bend (height θ) = 0 := bend_of_mem hz
    have hd : deriv oval θ = 0 := by
      refine IsLocalMin.deriv_eq_zero ?_
      filter_upwards [continuous_cos.continuousAt.eventually (eventually_lt_nhds hc)] with t ht
      rw [h1, h0, (leftward ht).1]
      linarith [bend_nonneg (height t)]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [show ovalCurve θ = !₂[oval θ, 0, height θ] from rfl, h1, h0, add_zero]
    · show directionOf (deriv ovalCurve θ) = _
      rw [ovalCurve, deriv_point contDiff_oval, hd,
        show (!₂[0, 0, -(5 / 4) * cos θ] : EuclideanSpace ℝ (Fin 3)) =
          (-(5 / 4) * cos θ) • !₂[0, 0, 1] by ext i; fin_cases i <;> simp,
        RibbonGraphExamples.directionOf_smul (by linarith), directionOf,
        show ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], inv_one, one_smul]

/-- Of the closing pieces only these two ends lie in the box. -/
lemma closing_inter {a : κ} {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ closing a) (hb : toSphereThree q.2.1 ∈ boxImage) :
    ∃ z ∈ ({1, 3} : Set ℝ), q = (a, !₂[1, 0, z], !₂[0, 0, 1]) :=
  closing_bounds hq (mem_boxImage_bounds hb).1 (mem_boxImage_bounds hb).2

/-- The two ends are legs. -/
lemma ends_mem_legs (P V W : κ) {z : ℝ} (hz : z ∈ ({1, 3} : Set ℝ)) :
    (P, !₂[1, 0, z], !₂[0, 0, 1]) ∈ legs P V W 1 := by
  have hdir : ∀ c a b u : ℝ, deriv swell u = 0 →
      directionOf (deriv (leg c a b) u) = !₂[0, 0, 1] := fun c a b u h => by
    have hd : deriv (leg c a b) u = (1 / 3 : ℝ) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      have hsw : HasDerivAt swell 0 u :=
        h ▸ (RibbonGraphExamples.contDiff_swell.differentiable (by simp) u).hasDerivAt
      refine (RibbonGraphExamples.deriv_vec ((hsw.const_mul (b - a)).const_add a)
        (hasDerivAt_const u 0) (((hasDerivAt_id' u).div_const 3).const_add c)).trans ?_
      ext i; fin_cases i <;> simp
    rw [hd, RibbonGraphExamples.directionOf_smul (by norm_num), directionOf,
      show ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], inv_one, one_smul]
  rcases hz with rfl | rfl
  · refine .inl (.inl (.inl ⟨0, left_mem_Icc.2 zero_le_one, Prod.ext rfl (Prod.ext ?_ ?_)⟩))
    · simp [leg, swell]
    · exact hdir _ _ _ _ (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [show swell 0 = 0 by simp [swell]]; exact smoothTransition.nonneg _))
  · refine .inl (.inl (.inr ⟨1, right_mem_Icc.2 zero_le_one, Prod.ext rfl (Prod.ext ?_ ?_)⟩))
    · simp [leg, swell]
      norm_num
    · exact hdir _ _ _ _ (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [show swell 1 = 1 by simp [swell]]; exact smoothTransition.le_one _))

/-! ### Images in the sphere -/

lemma planeFraming_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    planeFraming (c • w) = c • planeFraming w := by
  ext i; fin_cases i <;> simp [planeFraming]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The image of a graph framed by unit vectors in the plane covers the images of its points. -/
lemma strandsAlong_map
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hunit : ∀ e, ∀ t ∈ T.domain e, T.velocity e t ≠ 0 ∧
      (T.band e t).2 = ‖T.velocity e t‖⁻¹ • planeFraming (T.velocity e t))
    (U : Set SphereThree) :
    (T.map contMDiff_toSphereThree toSphereThree_injective
        mfderiv_toSphereThree_injective).strandsAlong (𝓡 3) id U =
      placeStrand toSphereThree ''
        {q | q ∈ T.drawnStrands ∧ toSphereThree q.2.1 ∈ U} := by
  set S := T.map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective
  have key : ∀ e, ∀ t ∈ T.domain e,
      (S.strandColour e,
        (⟨id (S.curve e t), differential (𝓡 3) (𝓡 3) id (S.curve e t) (S.band e t).2⟩ :
          TangentBundle (𝓡 3) SphereThree),
        (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) id (S.curve e t) (S.velocity e t)) '' Ioi 0) =
      placeStrand toSphereThree
        (T.strandColour e, T.curve e t, directionOf (T.velocity e t)) := by
    intro e t ht
    obtain ⟨hv, hb⟩ := hunit e t ht
    have hband : S.band e t = tangentMap (𝓡 3) (𝓡 3) toSphereThree (T.band e t) :=
      T.band_map _ _ _ e t
    have hcurve : S.curve e t = toSphereThree (T.curve e t) := T.curve_map _ _ _ e t
    have hcol : S.strandColour e = T.strandColour e := by rcases e with i | i <;> rfl
    have hvel : (S.velocity e t : EuclideanSpace ℝ (Fin 3)) =
        differential (𝓡 3) (𝓡 3) toSphereThree (T.curve e t) (T.velocity e t) :=
      T.velocity_map _ _ _ e ht
    have hid : ∀ (p : SphereThree) (w : EuclideanSpace ℝ (Fin 3)),
        differential (𝓡 3) (𝓡 3) id p w = w := fun p w => by
      rw [differential, mfderiv_id]
      rfl
    simp only [id_eq, hid, placeStrand, hcol]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [show differential (𝓡 3) (𝓡 3) id (S.curve e t) (S.band e t).2 = (S.band e t).2
        from hid _ _]
      rw [show (⟨S.curve e t, (S.band e t).2⟩ : TangentBundle (𝓡 3) SphereThree) = S.band e t
        from rfl, hband, tangentMap, directionOf, planeFraming_smul, ← hb]
      rfl
    · have hn := norm_pos_iff.2 hv
      simp only [hvel, directionOf, map_smul, smul_smul]
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a * ‖T.velocity e t‖, mul_pos ha hn,
          by simp only; rw [mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a * ‖T.velocity e t‖⁻¹, mul_pos ha (inv_pos.2 hn), rfl⟩
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    refine ⟨_, ⟨⟨e, t, ht, rfl⟩, ?_⟩, (key e t ht).symm⟩
    rwa [← show S.curve e t = toSphereThree (T.curve e t) from T.curve_map _ _ _ e t]
  · rintro ⟨_, ⟨⟨e, t, ht, rfl⟩, hU⟩, rfl⟩
    refine ⟨e, t, ht, ?_, (key e t ht).symm⟩
    rwa [show S.curve e t = toSphereThree (T.curve e t) from T.curve_map _ _ _ e t]

/-- In the chart a raised point is the point itself. -/
lemma placeStrand_raise {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h : q.2.1 0 ≤ 1 + bulge (q.2.1 2)) :
    placeStrand toSphereThree (raise q) = placeStrand chart q := by
  have hd : ∀ w, differential (𝓡 3) (𝓡 3) chart q.2.1 w =
      differential (𝓡 3) (𝓡 3) toSphereThree (q.2.1 + !₂[0, 0, 1]) w := fun w => by
    rw [differential, differential, chart, mfderiv_comp q.2.1
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_iff_contDiff.2 contDiff_lift).mdifferentiableAt (by simp)),
      lift_of_le h, mfderiv_eq_fderiv]
    exact congrArg _ (fderiv_lift_of_le h w)
  have hp : chart q.2.1 = toSphereThree (q.2.1 + !₂[0, 0, 1]) :=
    congrArg toSphereThree (lift_of_le h)
  simp only [placeStrand, raise, hd]
  exact Prod.ext rfl (Prod.ext (congrArg (fun p => (⟨p, _⟩ : TangentBundle (𝓡 3) SphereThree))
    hp.symm) rfl)

end Canon.ModifiedStrand

end
