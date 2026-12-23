import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Curves
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Pillow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Pillowcase coordinates of the marked half plane

The point `(x, y)` of the pillowcase goes to the point `(X, Y, W)` with `X = sin (x/2)`,
`Y = sin (y/2)`, `W = cos (x/2) cos (y/2)` of a convex surface with corners, and from there by
central projection and stereographic projection from one corner to the plane without the points
`(-1, 0)`, `(0, 0)`, `(1, 0)`, which a change of coordinates carries to the marked half plane.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.levelPoint`: the plane as the half plane, the three points
  going to the punctures.
* `Canon.Skein.FourPuncturedSphere.pillowMap`: the pillow map.

## Main results

* `Canon.Skein.FourPuncturedSphere.isPillowMap_pillowMap`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.QuantumCommutation

/-- Coordinates of the half plane in which the punctures are at `(-1, 0)`, `(0, 0)` and
`(1, 0)`. -/
def levelPoint (w : ℝ × ℝ) : ℝ × ℝ := halfPlanePoint (2 * w.1, log (3 / 7) * w.1 ^ 2 - w.2)

/-- The inverse coordinates. -/
def levelCoord (p : ℝ × ℝ) : ℝ × ℝ :=
  ((halfPlaneCoord p).1 / 2, log (3 / 7) * ((halfPlaneCoord p).1 / 2) ^ 2 - (halfPlaneCoord p).2)

lemma levelCoord_point (w : ℝ × ℝ) : levelCoord (levelPoint w) = w := by
  simp [levelCoord, levelPoint, halfPlaneCoord_point]

lemma levelPoint_coord {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) :
    levelPoint (levelCoord p) = p := by
  conv_rhs => rw [← halfPlanePoint_coord hp]
  simp [levelCoord, levelPoint, mul_div_cancel₀]

lemma contDiff_levelPoint : ContDiff ℝ ∞ levelPoint :=
  contDiff_halfPlanePoint.comp (by fun_prop)

lemma levelCoord_puncture (i : Fin 3) : levelCoord (puncture i) = ((i : ℝ) - 1, 0) := by
  fin_cases i <;> norm_num [levelCoord, halfPlaneCoord, puncture]

lemma levelPoint_mem {w : ℝ × ℝ} (h : w.2 ≠ 0 ∨ w.1 ≠ -1 ∧ w.1 ≠ 0 ∧ w.1 ≠ 1) :
    levelPoint w ∈ markedPlane := by
  refine mem_markedPlane.2 ⟨?_, fun i hi => ?_⟩
  · simp only [levelPoint, halfPlanePoint]
    linarith [exp_pos (log (3 / 7) * w.1 ^ 2 - w.2)]
  · have e := levelCoord_puncture i
    rw [← hi, levelCoord_point] at e
    rw [e] at h
    fin_cases i <;> norm_num at h

/-- The derivative of the coordinates. -/
lemma det_fderiv_levelPoint_pos (w : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ levelPoint w).toLinearMap := by
  set l := log (3 / 7)
  set ds : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set dt : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  set e := exp (l * w.1 ^ 2 - w.2)
  have hq : HasFDerivAt (fun x : ℝ × ℝ => exp (l * x.1 ^ 2 - x.2))
      (e • (l • ((2 * w.1) • ds) - dt)) w :=
    (((((hasDerivAt_pow 2 w.1).congr_deriv (by ring : _ = 2 * w.1)).comp_hasFDerivAt w
      ds.hasFDerivAt).const_mul l).fun_sub dt.hasFDerivAt).exp
  have h : HasFDerivAt levelPoint ((((1 / 2 : ℝ)) • ((2 : ℝ) • ds + (7 / 2 : ℝ) •
      (e • (l • ((2 * w.1) • ds) - dt)))).prod
      (((1 / 2 : ℝ)) • ((2 : ℝ) • ds - (7 / 2 : ℝ) • (e • (l • ((2 * w.1) • ds) - dt))))) w := by
    have h1 := (((ds.hasFDerivAt (x := w)).const_mul 2).fun_add (hq.const_mul (7 / 2))).sub_const
      (3 / 2 : ℝ)
    have h2 := (((ds.hasFDerivAt (x := w)).const_mul 2).fun_sub (hq.const_mul (7 / 2))).add_const
      (3 / 2 : ℝ)
    refine ((h1.const_mul (1 / 2)).prodMk (h2.const_mul (1 / 2))).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    simp [levelPoint, halfPlanePoint, ds, l]
    constructor <;> ring
  rw [h.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ds, dt]
  nlinarith [exp_pos (l * w.1 ^ 2 - w.2)]

variable (v : ℝ × ℝ)

/-- The first coordinate of a point of the pillow. -/
def pillowX : ℝ := sin (v.1 / 2)

/-- The second coordinate of a point of the pillow. -/
def pillowY : ℝ := sin (v.2 / 2)

/-- The third coordinate of a point of the pillow. -/
def pillowW : ℝ := cos (v.1 / 2) * cos (v.2 / 2)

/-- `√2` times the norm of a point of the pillow. -/
def pillowNorm : ℝ := √(2 + 2 * pillowX v ^ 2 * pillowY v ^ 2)

/-- The denominator of the projection from the corner `(-1, 1, 0)`. -/
def pillowDen : ℝ := pillowNorm v + pillowX v - pillowY v

/-- The projection of the pillow to the plane. -/
def stereo : ℝ × ℝ :=
  ((pillowX v + pillowY v) / pillowDen v, √2 * pillowW v / pillowDen v)

lemma pillowNorm_sq : pillowNorm v ^ 2 = 2 + 2 * pillowX v ^ 2 * pillowY v ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma pillowW_sq : pillowW v ^ 2 = (1 - pillowX v ^ 2) * (1 - pillowY v ^ 2) := by
  rw [pillowW, mul_pow, cos_sq', cos_sq']; rfl

lemma cos_half_eq_zero {x : ℝ} (h : cos (x / 2) = 0) : ∃ m : ℤ, x = (2 * m + 1) * π := by
  obtain ⟨m, hm⟩ := cos_eq_zero_iff.1 h
  exact ⟨m, by linarith⟩

variable {v}

/-- In the domain no point is a corner. -/
lemma pillowX_sq_mul_sq_lt_one (hv : v ∈ pillowDomain) : pillowX v ^ 2 * pillowY v ^ 2 < 1 := by
  have hx : pillowX v ^ 2 ≤ 1 := sin_sq_le_one _
  have hy : pillowY v ^ 2 ≤ 1 := sin_sq_le_one _
  by_contra! h
  have hx' : pillowX v ^ 2 = 1 := by nlinarith [sq_nonneg (pillowX v)]
  have hy' : pillowY v ^ 2 = 1 := by nlinarith [sq_nonneg (pillowY v)]
  rw [pillowX, sin_sq, sub_eq_self, sq_eq_zero_iff] at hx'
  rw [pillowY, sin_sq, sub_eq_self, sq_eq_zero_iff] at hy'
  obtain ⟨m, hm⟩ := cos_half_eq_zero hx'
  obtain ⟨n, hn⟩ := cos_half_eq_zero hy'
  exact mem_pillowDomain_iff.1 hv m n ⟨hm, hn⟩

lemma pillowDen_pos (hv : v ∈ pillowDomain) : 0 < pillowDen v := by
  have h := pillowX_sq_mul_sq_lt_one hv
  have hR : 0 ≤ pillowNorm v := Real.sqrt_nonneg _
  have e : pillowNorm v ^ 2 - (pillowY v - pillowX v) ^ 2 =
      (1 + pillowX v * pillowY v) ^ 2 + pillowW v ^ 2 := by
    rw [pillowNorm_sq, pillowW_sq]; ring
  have hpos : 0 < (1 + pillowX v * pillowY v) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 => ?_
    nlinarith
  have := abs_lt_of_sq_lt_sq (show (pillowY v - pillowX v) ^ 2 < pillowNorm v ^ 2 by
    nlinarith [sq_nonneg (pillowW v)]) hR
  rw [abs_lt] at this
  simp only [pillowDen]
  linarith

lemma stereo_mem (hv : v ∈ pillowDomain) : levelPoint (stereo v) ∈ markedPlane := by
  refine levelPoint_mem (or_iff_not_imp_left.2 fun ht => ?_)
  have hD := pillowDen_pos hv
  have h := pillowX_sq_mul_sq_lt_one hv
  have hW : pillowW v = 0 := by
    simpa [stereo, hD.ne', Real.sqrt_ne_zero'] using ht
  have hsq := pillowW_sq v
  rw [hW, zero_pow two_ne_zero] at hsq
  have hR := pillowNorm_sq v
  have hD' : pillowDen v = pillowNorm v + pillowX v - pillowY v := rfl
  simp only [stereo, Ne, div_eq_iff hD.ne']
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [hD'] at e
    rw [show pillowNorm v = -2 * pillowX v by linarith] at hR
    rcases mul_eq_zero.1 hsq.symm with h0 | h0 <;> nlinarith
  · rw [show pillowX v = -pillowY v by linarith] at hsq h
    rcases mul_eq_zero.1 hsq.symm with h0 | h0 <;> nlinarith
  · rw [hD'] at e
    rw [show pillowNorm v = 2 * pillowY v by linarith] at hR
    rcases mul_eq_zero.1 hsq.symm with h0 | h0 <;> nlinarith

lemma pillow_eq_of_rel {w : ℝ × ℝ} (h : PillowRel v w) :
    pillowX v = pillowX w ∧ pillowY v = pillowY w ∧ pillowW v = pillowW w := by
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h <;> simp only [pillowX, pillowY, pillowW, h₁, h₂]
  · have e : ∀ (x : ℝ) (k : ℤ), (x + k * (4 * π)) / 2 = x / 2 + k * (2 * π) := fun x k => by ring
    simp [e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  · have e : ∀ (x : ℝ) (k : ℤ), (2 * π - x + k * (4 * π)) / 2 = π - x / 2 + k * (2 * π) :=
      fun x k => by ring
    simp [e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_pi_sub, cos_pi_sub]

lemma exists_int_four_pi {x y : ℝ} (hc : cos (x / 2) = cos (y / 2))
    (hs : sin (x / 2) = sin (y / 2)) : ∃ m : ℤ, x = y + m * (4 * π) := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, by linarith⟩

/-- Points with equal projections are the same point of the pillowcase. -/
lemma pillowRel_of_stereo_eq {w : ℝ × ℝ} (hv : v ∈ pillowDomain) (hw : w ∈ pillowDomain)
    (h : stereo v = stereo w) : PillowRel v w := by
  have hDv := pillowDen_pos hv
  have hDw := pillowDen_pos hw
  simp only [stereo, Prod.ext_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  set μ := pillowDen w / pillowDen v with hμdef
  have hμ : 0 < μ := div_pos hDw hDv
  have key : ∀ u : ℝ × ℝ, pillowDen u ^ 2 - 2 * pillowDen u * (pillowX u - pillowY u) =
      (pillowX u + pillowY u) ^ 2 + (√2 * pillowW u) ^ 2 := fun u => by
    rw [mul_pow, Real.sq_sqrt zero_le_two, pillowW_sq, pillowDen]
    linear_combination pillowNorm_sq u
  have e₁ : pillowX w + pillowY w = μ * (pillowX v + pillowY v) := by
    rw [hμdef]; field_simp at h₁ ⊢; linarith
  have e₂ : √2 * pillowW w = μ * (√2 * pillowW v) := by
    rw [hμdef]; field_simp at h₂ ⊢; linarith
  have e₃ : pillowX w - pillowY w = μ * (pillowX v - pillowY v) := by
    have kv := key v
    have kw := key w
    have hD : pillowDen w = μ * pillowDen v := by rw [hμdef]; field_simp
    rw [e₁, e₂, hD] at kw
    refine mul_left_cancel₀ (a := 2 * (μ * pillowDen v)) (by positivity) ?_
    linear_combination μ ^ 2 * kv - kw
  have eX : pillowX w = μ * pillowX v := by linear_combination (e₁ + e₃) / 2
  have eY : pillowY w = μ * pillowY v := by linear_combination (e₁ - e₃) / 2
  have eW : pillowW w = μ * pillowW v :=
    mul_left_cancel₀ (Real.sqrt_ne_zero'.2 two_pos) (e₂.trans (by ring))
  have hμ1 : μ = 1 := by
    have a := pillowW_sq w
    rw [eX, eY, eW] at a
    have b := pillowW_sq v
    have c : (μ ^ 2 - 1) * (1 - μ ^ 2 * (pillowX v * pillowY v) ^ 2) = 0 := by
      linear_combination a - μ ^ 2 * b
    rcases mul_eq_zero.1 c with c | c
    · nlinarith
    · exfalso
      have l₁ := pillowX_sq_mul_sq_lt_one hv
      have l₂ := pillowX_sq_mul_sq_lt_one hw
      rw [eX, eY] at l₂
      nlinarith [mul_lt_mul'' l₁ l₂ (by positivity) (by positivity)]
  rw [hμ1, one_mul] at eX eY eW
  simp only [pillowX, pillowY, pillowW] at eX eY eW
  have sign : cos (v.1 / 2) = cos (w.1 / 2) ∧ cos (v.2 / 2) = cos (w.2 / 2) ∨
      cos (v.1 / 2) = -cos (w.1 / 2) ∧ cos (v.2 / 2) = -cos (w.2 / 2) := by
    have ha : cos (v.1 / 2) ^ 2 = cos (w.1 / 2) ^ 2 := by rw [cos_sq', cos_sq', eX]
    have hb : cos (v.2 / 2) ^ 2 = cos (w.2 / 2) ^ 2 := by rw [cos_sq', cos_sq', eY]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha with a | a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb with b | b <;> rw [a, b] at eW
    · exact .inl ⟨a, b⟩
    · rcases mul_eq_zero.1 (show cos (w.1 / 2) * cos (w.2 / 2) = 0 by linarith) with z | z
      · exact .inr ⟨by rw [a, z, neg_zero], b⟩
      · exact .inl ⟨a, by rw [b, z, neg_zero]⟩
    · rcases mul_eq_zero.1 (show cos (w.1 / 2) * cos (w.2 / 2) = 0 by linarith) with z | z
      · exact .inl ⟨by rw [a, z, neg_zero], b⟩
      · exact .inr ⟨a, by rw [b, z, neg_zero]⟩
    · exact .inr ⟨a, b⟩
  rcases sign with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨m, hm⟩ := exists_int_four_pi a eX.symm
    obtain ⟨n, hn⟩ := exists_int_four_pi b eY.symm
    exact ⟨m, n, .inl ⟨hm, hn⟩⟩
  · have r : ∀ x : ℝ, (2 * π - x) / 2 = π - x / 2 := fun x => by ring
    obtain ⟨m, hm⟩ := exists_int_four_pi (x := v.1) (y := 2 * π - w.1) (by rw [r, cos_pi_sub, a])
      (by rw [r, sin_pi_sub, eX])
    obtain ⟨n, hn⟩ := exists_int_four_pi (x := v.2) (y := 2 * π - w.2) (by rw [r, cos_pi_sub, b])
      (by rw [r, sin_pi_sub, eY])
    exact ⟨m, n, .inr ⟨hm, hn⟩⟩

/-- The derivative of the projection has positive determinant. -/
lemma exists_hasFDerivAt_stereo (hv : v ∈ pillowDomain) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt stereo L v ∧ 0 < LinearMap.det L.toLinearMap := by
  set da : ℝ × ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  set db : ℝ × ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha : HasFDerivAt (fun u : ℝ × ℝ => u.1 / 2) da v :=
    (da.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun u => by simp [da]; ring)
  have hb : HasFDerivAt (fun u : ℝ × ℝ => u.2 / 2) db v :=
    (db.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun u => by simp [db]; ring)
  set c := cos (v.1 / 2) with hc
  set d := cos (v.2 / 2) with hd
  set X := pillowX v with hX
  set Y := pillowY v with hY
  set R := pillowNorm v with hR
  set D := pillowDen v with hD
  have hD₀ : 0 < D := pillowDen_pos hv
  have hR₀ : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hXd : HasFDerivAt pillowX (c • da) v := ha.sin
  have hYd : HasFDerivAt pillowY (d • db) v := hb.sin
  have hWd : HasFDerivAt pillowW (c • ((-Y) • db) + d • ((-X) • da)) v := ha.cos.fun_mul hb.cos
  have hRd : HasFDerivAt pillowNorm
      ((1 / (2 * R)) • ((4 * (X * Y ^ 2)) • (c • da) + (4 * (X ^ 2 * Y)) • (d • db))) v := by
    have h := ((((hasDerivAt_pow 2 X).comp_hasFDerivAt v hXd).fun_mul
      ((hasDerivAt_pow 2 Y).comp_hasFDerivAt v hYd)).const_mul 2).const_add 2
    have hne : 2 + 2 * (X ^ 2 * Y ^ 2) ≠ 0 := by positivity
    refine ((h.sqrt hne).congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_fderiv ?_
    · simp [pillowNorm, mul_assoc]
    · refine ContinuousLinearMap.ext fun u => ?_
      simp [R, pillowNorm, mul_assoc]
      ring
  set dD := (1 / (2 * R)) • ((4 * (X * Y ^ 2)) • (c • da) + (4 * (X ^ 2 * Y)) • (d • db)) +
    c • da - d • db
  have hDd : HasFDerivAt pillowDen dD v := (hRd.fun_add hXd).fun_sub hYd
  have hinv := (hasDerivAt_inv hD₀.ne').comp_hasFDerivAt v hDd
  refine ⟨_, ((hXd.fun_add hYd).fun_mul hinv).prodMk ((hWd.const_mul √2).fun_mul hinv), ?_⟩
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, dD, da, db, ← hX, ← hY, ← hD]
  rw [show pillowW v = c * d from rfl]
  have hΔ := pillowX_sq_mul_sq_lt_one hv
  rw [← hX, ← hY] at hΔ
  have hc2 : c ^ 2 = 1 - X ^ 2 := cos_sq' _
  have hd2 : d ^ 2 = 1 - Y ^ 2 := cos_sq' _
  have hR2 : R ^ 2 = 2 + 2 * X ^ 2 * Y ^ 2 := pillowNorm_sq v
  have hT : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hD' : D = R + X - Y := rfl
  have h₁ : 2 * X * Y * (X + Y) * (Y ^ 2 * c ^ 2 - X ^ 2 * d ^ 2) -
      2 * X * Y * (X - Y) * (c ^ 2 * d ^ 2) + R ^ 2 * (X * d ^ 2 - Y * c ^ 2) =
      2 * (X - Y) * (1 - X ^ 2 * Y ^ 2) := by
    linear_combination (2 * X * Y * (X + Y) * Y ^ 2 - 2 * X * Y * (X - Y) * d ^ 2 - R ^ 2 * Y) * hc2
      + (-2 * X * Y * (X + Y) * X ^ 2 - 2 * X * Y * (X - Y) * (1 - X ^ 2) + R ^ 2 * X) * hd2
      + (X * (1 - Y ^ 2) - Y * (1 - X ^ 2)) * hR2
  have h₂ : (X + Y) * (Y * c ^ 2 + X * d ^ 2) + 2 * (c ^ 2 * d ^ 2) +
      (X - Y) * (X * d ^ 2 - Y * c ^ 2) = 2 * (1 - X ^ 2 * Y ^ 2) := by
    linear_combination (2 * Y ^ 2 + 2 * d ^ 2) * hc2 + 2 * hd2
  have key : 0 < √2 * (2 * (1 - X ^ 2 * Y ^ 2)) * D / (4 * R * D ^ 3) := by
    have : 0 < 1 - X ^ 2 * Y ^ 2 := by linarith
    positivity
  rw [← sub_pos]
  refine key.trans_le (le_of_eq ?_)
  field_simp
  rw [hD']
  linear_combination -(16 * (R + X - Y) * R) * h₁ - (16 * (R + X - Y) * R ^ 2) * h₂

open scoped Classical in
/-- The pillow map of the marked plane; off its domain the value is `(0, 0)`. -/
def pillowMap (v : ℝ × ℝ) : markedPlane :=
  if h : v ∈ pillowDomain then ⟨levelPoint (stereo v), stereo_mem h⟩
  else ⟨(0, 0), mem_markedPlane.2 ⟨by norm_num, fun i => by fin_cases i <;> simp [puncture]⟩⟩

lemma coe_pillowMap (hv : v ∈ pillowDomain) :
    (pillowMap v : ℝ × ℝ) = levelPoint (stereo v) := by
  simp [pillowMap, hv]

lemma contMDiffAt_pillowMap (hv : v ∈ pillowDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ pillowMap v := by
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ v).1 (ContDiffAt.contMDiffAt ?_)
  have hX : ContDiff ℝ ∞ pillowX := by unfold pillowX; fun_prop
  have hY : ContDiff ℝ ∞ pillowY := by unfold pillowY; fun_prop
  have hW : ContDiff ℝ ∞ pillowW := by unfold pillowW; fun_prop
  have hR : ContDiff ℝ ∞ pillowNorm :=
    (contDiff_const.add ((contDiff_const.mul (hX.pow 2)).mul (hY.pow 2))).sqrt
      fun u => ne_of_gt (by positivity)
  have hD : ContDiffAt ℝ ∞ pillowDen v := ((hR.add hX).sub hY).contDiffAt
  have hs : ContDiffAt ℝ ∞ stereo v :=
    ((hX.add hY).contDiffAt.div hD (pillowDen_pos hv).ne').prodMk
      ((contDiff_const.mul hW).contDiffAt.div hD (pillowDen_pos hv).ne')
  refine (contDiff_levelPoint.contDiffAt.comp v hs).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_pillowDomain.mem_nhds hv] with u hu
  exact coe_pillowMap hu

/-- The pillow map is a pillow map. -/
theorem isPillowMap_pillowMap : IsPillowMap orientation pillowMap where
  smooth v hv := (contMDiffAt_pillowMap hv).contMDiffWithinAt
  positive v hv := by
    obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_stereo hv
    have h := contMDiffAt_pillowMap hv
    have hc := mfderiv_comp v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp))
    have he : (Subtype.val ∘ pillowMap) =ᶠ[𝓝 v] levelPoint ∘ stereo := by
      filter_upwards [isOpen_pillowDomain.mem_nhds hv] with u hu
      exact coe_pillowMap hu
    have hd : HasFDerivAt (Subtype.val ∘ pillowMap)
        ((fderiv ℝ levelPoint (stereo v)).comp L) v :=
      ((contDiff_levelPoint.differentiable (by simp) _).hasFDerivAt.comp v hL).congr_of_eventuallyEq
        he
    rw [mfderiv_opens_val, mfderiv_eq_fderiv, hd.fderiv] at hc
    show PreservesOrientation (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) pillowMap v).toLinearMap _ _
    rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) pillowMap v =
      (fderiv ℝ levelPoint (stereo v)).comp L from ContinuousLinearMap.ext fun w =>
        (DFunLike.congr_fun hc w).symm]
    simp only [orientation, Torus.planeManifoldOrientation,
      ManifoldOrientation.restrict_ofVectorSpace_orient]
    refine (preservesOrientation_self_iff_det_pos
      ((fderiv ℝ levelPoint (stereo v)).comp L).toLinearMap Torus.planeOrientation).2 ?_
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_levelPoint_pos _) hdet
  eq_iff v hv w hw := by
    refine ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · have h' := congrArg Subtype.val h
      rw [coe_pillowMap hv, coe_pillowMap hw] at h'
      exact pillowRel_of_stereo_eq hv hw
        ((levelCoord_point _).symm.trans ((congrArg levelCoord h').trans (levelCoord_point _)))
    · obtain ⟨hX, hY, hW⟩ := pillow_eq_of_rel h
      rw [coe_pillowMap hv, coe_pillowMap hw]
      simp only [stereo, pillowDen, pillowNorm, hX, hY, hW]

end Canon.Skein.FourPuncturedSphere

end
