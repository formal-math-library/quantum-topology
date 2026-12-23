import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RowTwist

/-!
# The sheet of a vertex

The sheet of a vertex puts a drawing plane on the vertical cylinder about a point, downwards, and
turns it near each integer `j`, after moving it vertically by `h`, into the vertical plane through
the direction `σ j`: there the first coordinate becomes the height and the second runs along the
direction, inwards or outwards as a given sign says.

## Main definitions

* `Canon.Skein.sheetShear`, `Canon.Skein.cylinderMap`, `Canon.Skein.sheetSpace`.

## Main statements

* `Canon.Skein.isPositiveEmbedding_sheetSpace`
* `Canon.Skein.sheetSpace_of_le`: the sheet near an integer.
-/

noncomputable section

open Set Filter Real Canon.GraphSplitting
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The vertical shear of the drawing plane by `h`. -/
def sheetShear (h : ℝ → ℝ) (z : StarCube.Space) : StarCube.Space :=
  !₂[z 0, z 1 - h (z 0), z 2]

/-- The radius of the cylinder over the depth `w`, at most `r₀` times `exp (7 / 4)`. -/
def cylinderRadius (r₀ w : ℝ) : ℝ := r₀ * exp (-squashTo 1 (1 / 4) w)

/-- The downward cylinder: the first coordinate gives the direction, the second the height and the
third the radius. -/
def cylinderMap (σ : ℝ → ℝ) (r₀ η B : ℝ) (z : StarCube.Space) : StarCube.Space :=
  cylinderRadius r₀ (z 2) • radialVector (σ (z 0)) + (-η * squashTo B 1 (z 1)) • !₂[0, 0, 1]

/-- The sheet of a vertex in the coordinates of its ball. -/
def sheetSpace (σ h : ℝ → ℝ) (ε : ℤ → ℝ) (r₀ η B : ℝ) : StarCube.Space → StarCube.Space :=
  cylinderMap σ r₀ η B ∘ sideTwist ε ∘ drawingTwist (fun _ => -1) ∘ sheetShear h

variable {σ h : ℝ → ℝ} {ε : ℤ → ℝ} {r₀ η B θ : ℝ}

/-- The radius is positive and bounded. -/
lemma cylinderRadius_mem (hr : 0 < r₀) (w : ℝ) :
    0 < cylinderRadius r₀ w ∧ cylinderRadius r₀ w < r₀ * exp (7 / 4) := by
  refine ⟨mul_pos hr (exp_pos _), mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) hr⟩
  linarith [(abs_lt.1 (abs_squashTo_lt (a := 1) (δ := 1 / 4) one_pos.le (by norm_num) w)).1]

/-- The coordinates of the cylinder. -/
lemma cylinderMap_apply (z : StarCube.Space) :
    cylinderMap σ r₀ η B z 0 = cylinderRadius r₀ (z 2) * cos (σ (z 0)) ∧
      cylinderMap σ r₀ η B z 1 = cylinderRadius r₀ (z 2) * sin (σ (z 0)) ∧
        cylinderMap σ r₀ η B z 2 = -η * squashTo B 1 (z 1) := by
  simp [cylinderMap, radialVector]

/-- The height of a point of the sheet. -/
theorem sheetSpace_two (z : StarCube.Space) :
    sheetSpace σ h ε r₀ η B z 2 =
      -η * squashTo B 1 (rowTwist 1 (fun _ => -1) (z 0, z 1 - h (z 0))).2 := by
  simp [sheetSpace, (cylinderMap_apply _).2.2, sideTwist, drawingTwist, sheetShear]

/-- The sheet stays near the centre and the plane. -/
theorem sheetSpace_bounds (hr : 0 < r₀) (hη : 0 < η) (hB : 0 ≤ B) (z : StarCube.Space) :
    sheetSpace σ h ε r₀ η B z 0 ^ 2 + sheetSpace σ h ε r₀ η B z 1 ^ 2 < (r₀ * exp (7 / 4)) ^ 2 ∧
      |sheetSpace σ h ε r₀ η B z 2| ≤ η * (B + 3) := by
  set q := sideTwist ε (drawingTwist (fun _ => -1) (sheetShear h z))
  obtain ⟨e0, e1, e2⟩ := cylinderMap_apply (σ := σ) (r₀ := r₀) (η := η) (B := B) q
  show cylinderMap σ r₀ η B q 0 ^ 2 + cylinderMap σ r₀ η B q 1 ^ 2 < _ ∧
    |cylinderMap σ r₀ η B q 2| ≤ _
  obtain ⟨h0, h1⟩ := cylinderRadius_mem hr (q 2)
  refine ⟨?_, ?_⟩
  · rw [e0, e1]
    calc (cylinderRadius r₀ (q 2) * cos (σ (q 0))) ^ 2 +
          (cylinderRadius r₀ (q 2) * sin (σ (q 0))) ^ 2
        = cylinderRadius r₀ (q 2) ^ 2 := by
          linear_combination cylinderRadius r₀ (q 2) ^ 2 * sin_sq_add_cos_sq (σ (q 0))
      _ < _ := pow_lt_pow_left₀ h1 h0.le two_ne_zero
  · rw [e2, abs_mul, abs_neg, abs_of_pos hη]
    have := abs_squashTo_lt (a := B) (δ := 1) hB one_pos (q 1)
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le

/-- Near an integer the sheet is the vertical plane through its direction. -/
theorem sheetSpace_of_le {z : StarCube.Space} {j : ℤ} {e : ℝ} (he : ε j = e)
    (he1 : e = 1 ∨ e = -1) (hB : 1 ≤ B) (hz2 : z 2 = 0) (hh : h (z 0) = h j)
    (hz : (z 0 - j) ^ 2 + (z 1 - h j) ^ 2 ≤ 1 / 16) (hY20 : (z 1 - h j) ^ 2 ≤ 1 / 20) :
    sheetSpace σ h ε r₀ η B z =
      (r₀ * exp (-(e * (z 1 - h j)))) • radialVector (σ j) + (η * (z 0 - j)) • !₂[0, 0, 1] := by
  set u := z 0 - j with hu
  set Y := z 1 - h j with hY
  have h1 : rowTwist 1 (fun _ => -1) (z 0, z 1 - h (z 0)) = ((j : ℝ) + Y, -u) := by
    rw [rowTwist_of_le (j := j) le_rfl (by rw [hh, one_mul]; exact hz)]
    simp [hh, hu, hY]
  have h2 : rowTwist (5 / 4) ε ((j : ℝ) + Y, z 2) = ((j : ℝ), e * Y) := by
    rw [rowTwist_of_le (j := j)
        (by norm_num) (by rw [hz2]; simp only [add_sub_cancel_left]; linarith)]
    rcases he1 with rfl | rfl <;> simp [he, hz2]
  have hY1 : |Y| ≤ 1 / 4 := by
    rw [← abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), ← sq_le_sq]
    nlinarith [sq_nonneg u]
  have hu1 : |u| ≤ 1 / 4 := by
    rw [← abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), ← sq_le_sq]
    nlinarith [sq_nonneg Y]
  have heY : squashTo 1 (1 / 4) (e * Y) = e * Y := squashTo_eq_self (by norm_num) (by
    rcases he1 with rfl | rfl <;> simp <;> linarith)
  have hsu : squashTo B 1 (-u) = -u := squashTo_eq_self one_pos (by rw [abs_neg]; linarith)
  rw [one_div] at heY
  simp [sheetSpace, cylinderMap, cylinderRadius, sideTwist, drawingTwist, sheetShear, h1, h2, heY,
    hsu]

/-- The shear is a positive embedding. -/
theorem isPositiveEmbedding_sheetShear (hh : ContDiff ℝ ∞ h) :
    IsPositiveEmbedding (standardOrientation 3) (sheetShear h) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun z : StarCube.Space => z i := fun i =>
    contDiff_piLp_apply (p := 2) (i := i)
  have hs : ContDiff ℝ ∞ (sheetShear h) := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [hp 0, (hp 1).sub (hh.comp (hp 0)), hp 2]
  refine isPositiveEmbedding_of_isOrientationPreserving hs.contMDiff (fun a b hab => ?_)
    fun q => ?_
  · have e : ∀ i, sheetShear h a i = sheetShear h b i := fun i => by rw [hab]
    have e0 : a 0 = b 0 := by simpa [sheetShear] using e 0
    ext i; fin_cases i
    exacts [e0, by simpa [sheetShear, e0] using e 1, by simpa [sheetShear] using e 2]
  have hd : HasFDerivAt (fun z : StarCube.Space => h (z 0))
      (deriv h (q 0) • (EuclideanSpace.proj (0 : Fin 3) : StarCube.Space →L[ℝ] ℝ)) q :=
    ((hh.differentiable (by simp) (q 0)).hasDerivAt).comp_hasFDerivAt q
      (EuclideanSpace.proj (0 : Fin 3) : StarCube.Space →L[ℝ] ℝ).hasFDerivAt
  have hD : ∀ i, HasFDerivAt (fun z => sheetShear h z i)
      (![(EuclideanSpace.proj 0 : StarCube.Space →L[ℝ] ℝ),
        EuclideanSpace.proj 1 - deriv h (q 0) • EuclideanSpace.proj 0,
        EuclideanSpace.proj 2] i) q := fun i => by
    fin_cases i
    exacts [(EuclideanSpace.proj (0 : Fin 3) : StarCube.Space →L[ℝ] ℝ).hasFDerivAt,
      (EuclideanSpace.proj (1 : Fin 3) : StarCube.Space →L[ℝ] ℝ).hasFDerivAt.sub hd,
      (EuclideanSpace.proj (2 : Fin 3) : StarCube.Space →L[ℝ] ℝ).hasFDerivAt]
  rw [Closure.differential_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have he : ∀ i v, fderiv ℝ (sheetShear h) q v i =
      (![(EuclideanSpace.proj 0 : StarCube.Space →L[ℝ] ℝ),
        EuclideanSpace.proj 1 - deriv h (q 0) • EuclideanSpace.proj 0,
        EuclideanSpace.proj 2] i) v := fun i v => by
    rw [← (hD i).fderiv]
    exact ((DFunLike.congr_fun ((EuclideanSpace.proj (i : Fin 3) :
      StarCube.Space →L[ℝ] ℝ).hasFDerivAt.comp q (hs.differentiable (by simp) q).hasFDerivAt).fderiv
        v)).symm
  simp [LinearMap.toMatrix_apply, he]

/-- The cylinder is smooth. -/
lemma contDiff_cylinderMap (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (cylinderMap σ r₀ η B) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun z : StarCube.Space => z i := fun i =>
    contDiff_piLp_apply (p := 2) (i := i)
  have hrv : ContDiff ℝ ∞ radialVector := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [radialVector] <;> fun_prop
  exact ((contDiff_const.mul ((contDiff_squashTo.comp (hp 2)).neg.exp)).smul
    (hrv.comp (hσ.comp (hp 0)))).add
      ((contDiff_const.mul (contDiff_squashTo.comp (hp 1))).smul contDiff_const)

/-- The derivative of the cylinder in the coordinates. -/
lemma det_cylinderMap_pos (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ x, 0 < deriv σ x) (hr : 0 < r₀)
    (hη : 0 < η) (q : StarCube.Space) :
    0 < Matrix.det (Matrix.of fun i j =>
      fderiv ℝ (cylinderMap σ r₀ η B) q (EuclideanSpace.single j 1) i) := by
  let P : Fin 3 → StarCube.Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hP : ∀ i, HasFDerivAt (fun z : StarCube.Space => z i) (P i) q := fun i => (P i).hasFDerivAt
  set a := σ (q 0)
  set r := cylinderRadius r₀ (q 2)
  have hrpos : 0 < r := (cylinderRadius_mem hr _).1
  set d2 := deriv (squashTo 1 (1 / 4)) (q 2)
  set d1 := deriv (squashTo B 1) (q 1)
  have hd2 : 0 < d2 := deriv_squashTo_pos (by norm_num) _
  have hd1 : 0 < d1 := deriv_squashTo_pos one_pos _
  have hs : HasFDerivAt (fun z : StarCube.Space => σ (z 0)) (deriv σ (q 0) • P 0) q :=
    ((hσ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt q (hP 0)
  have hR : HasFDerivAt (fun z : StarCube.Space => cylinderRadius r₀ (z 2))
      ((-(r * d2)) • P 2) q := by
    have h0 : HasDerivAt (cylinderRadius r₀) (-(r * d2)) (q 2) := by
      have := (((contDiff_squashTo (a := 1) (δ := 1 / 4)).differentiable (by simp)
        (q 2)).hasDerivAt.neg.exp).const_mul r₀
      exact this.congr_deriv (by simp only [r, cylinderRadius, d2, Pi.neg_apply]; ring)
    exact HasDerivAt.comp_hasFDerivAt (f := fun z : StarCube.Space => z 2) q h0 (hP 2)
  have h0 := hR.mul hs.cos
  have h1 := hR.mul hs.sin
  have h2 : HasFDerivAt (fun z : StarCube.Space => -η * squashTo B 1 (z 1))
      ((-η * d1) • P 1) q :=
    HasDerivAt.comp_hasFDerivAt (f := fun z : StarCube.Space => z 1) q
      (((contDiff_squashTo (a := B) (δ := 1)).differentiable (by simp) (q 1)).hasDerivAt.const_mul
        (-η)) (hP 1)
  have he : ∀ (i : Fin 3) (D : StarCube.Space →L[ℝ] ℝ),
      HasFDerivAt (fun z => cylinderMap σ r₀ η B z i) D q →
        ∀ v, fderiv ℝ (cylinderMap σ r₀ η B) q v i = D v := fun i D hD v => by
    rw [← hD.fderiv]
    exact ((DFunLike.congr_fun ((P i).hasFDerivAt.comp q
      ((contDiff_cylinderMap hσ).differentiable (by simp) q).hasFDerivAt).fderiv v)).symm
  have e0 := he 0 _ (h0.congr_of_eventuallyEq (.of_forall fun z => (cylinderMap_apply z).1))
  have e1 := he 1 _ (h1.congr_of_eventuallyEq (.of_forall fun z => (cylinderMap_apply z).2.1))
  have e2 := he 2 _ (h2.congr_of_eventuallyEq (.of_forall fun z => (cylinderMap_apply z).2.2))
  rw [Matrix.det_fin_three]
  simp [e0, e1, e2, P]
  have : 0 < η * d1 * (r * d2) * (r * deriv σ (q 0)) := by have := hσ' (q 0); positivity
  refine this.trans_le (le_of_eq ?_)
  linear_combination -(η * d1 * (r * d2) * (r * deriv σ (q 0))) * sin_sq_add_cos_sq a

/-- The cylinder is injective if the directions stay within one turn. -/
lemma injective_cylinderMap (hσ' : ∀ x, 0 < deriv σ x)
    (hrange : ∀ x, σ x ∈ Ioo θ (θ + 2 * π)) (hr : 0 < r₀) (hη : 0 < η) :
    Function.Injective (cylinderMap σ r₀ η B) := fun a b hab => by
  obtain ⟨a0, a1, a2⟩ := cylinderMap_apply (σ := σ) (r₀ := r₀) (η := η) (B := B) a
  obtain ⟨b0, b1, b2⟩ := cylinderMap_apply (σ := σ) (r₀ := r₀) (η := η) (B := B) b
  rw [hab] at a0 a1 a2
  rw [a0] at b0
  rw [a1] at b1
  rw [a2] at b2
  set ra := cylinderRadius r₀ (a 2)
  set rb := cylinderRadius r₀ (b 2)
  have hra : 0 < ra := (cylinderRadius_mem hr _).1
  have hrb : 0 < rb := (cylinderRadius_mem hr _).1
  have hr2 : ra = rb := by
    refine (pow_left_inj₀ hra.le hrb.le two_ne_zero).1 ?_
    linear_combination (ra * cos (σ (a 0)) + rb * cos (σ (b 0))) * b0 +
      (ra * sin (σ (a 0)) + rb * sin (σ (b 0))) * b1 - ra ^ 2 * sin_sq_add_cos_sq (σ (a 0)) +
      rb ^ 2 * sin_sq_add_cos_sq (σ (b 0))
  rw [← hr2] at b0 b1
  have hang : σ (a 0) = σ (b 0) := by
    have h1 := Real.Angle.cos_sin_inj (mul_left_cancel₀ hra.ne' b0) (mul_left_cancel₀ hra.ne' b1)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    obtain ⟨la, ua⟩ := hrange (a 0)
    obtain ⟨lb, ub⟩ := hrange (b 0)
    have hk0 : k = 0 := by
      have h2 : |(k : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    subst hk0
    simpa [sub_eq_zero] using hk
  have hsq := squashTo_injective (a := B) (δ := 1) one_pos
      (mul_left_cancel₀ (neg_ne_zero.2 hη.ne') b2)
  have hsq2 : a 2 = b 2 := by
    refine squashTo_injective (a := 1) (δ := 1 / 4) (by norm_num) ?_
    simpa [ra, rb, cylinderRadius, hr.ne'] using hr2
  ext i; fin_cases i
  exacts [(strictMono_of_deriv_pos hσ').injective hang, hsq, hsq2]

/-- The sheet of a vertex is a positive embedding of space. -/
theorem isPositiveEmbedding_sheetSpace (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ x, 0 < deriv σ x)
    (hrange : ∀ x, σ x ∈ Ioo θ (θ + 2 * π)) (hh : ContDiff ℝ ∞ h) (hr : 0 < r₀) (hη : 0 < η) :
    IsPositiveEmbedding (standardOrientation 3) (sheetSpace σ h ε r₀ η B) := by
  have h0 : IsPositiveEmbedding (standardOrientation 3) (id : StarCube.Space → StarCube.Space) :=
    isPositiveEmbedding_of_leftInverse contDiff_id contDiff_id (fun _ => rfl)
      (x := 0) EventuallyEq.rfl
  have hc := h0.comp_of_det_pos (contDiff_cylinderMap (r₀ := r₀) (η := η) (B := B) hσ)
    (injective_cylinderMap hσ' hrange hr hη) (det_cylinderMap_pos hσ hσ' hr hη)
  have step : ∀ {f g : StarCube.Space → StarCube.Space},
      IsPositiveEmbedding (standardOrientation 3) f →
      IsPositiveEmbedding (standardOrientation 3) g →
      IsPositiveEmbedding (standardOrientation 3) (f ∘ g) := fun hf hg =>
    hg.comp hf.2.1 hf.1.injective hf.isOrientationPreserving
  exact step hc (step (isPositiveEmbedding_sideTwist ε)
    (step (isPositiveEmbedding_drawingTwist _) (isPositiveEmbedding_sheetShear hh)))

end Canon.Skein

end
