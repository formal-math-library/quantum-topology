/-
The action of the isometries of hyperbolic space on the sphere at infinity.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Published3.Hyperbolic.LightCone
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# The sphere at infinity

The linear maps that preserve hyperbolic space, as a sheet of the hyperboloid, permute the rays of
the light cone.  So the isometries act on the sphere at infinity, by homeomorphisms.  Seen from a
point of hyperbolic space the sphere at infinity has a metric, given by the angles between the rays
from that point.

## Main definitions

* `Published3.HyperboloidModel.sphereAction n`: the action on the unit sphere of `ℝⁿ`.
* `Published3.HyperboloidModel.riemannSphere`: the Riemann sphere as the unit sphere of `ℝ³`.
* `Published3.HyperboloidModel.boundaryAction`: the action on `ℂ ∪ {∞}`.
* `Published3.HyperboloidModel.pointsAtInfinity S`: the points at infinity at which `S` accumulates.
* `Published3.HyperboloidModel.expBusemann`: the exponential of the Busemann function.
* `Published3.HyperboloidModel.direction`: the direction of a point at infinity seen from a point.
* `Published3.HyperboloidModel.visualDist`: the metric seen from a point.
-/

noncomputable section

open Complex Matrix Hyperboloid Filter
open scoped OnePoint Topology

namespace Published3.HyperboloidModel

variable {n : ℕ}

/-- The product of a vector of hyperbolic space and a vector of the light cone is negative. -/
theorem minkowskiForm_neg {x v : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) (hv : v ∈ lightCone n) :
    minkowskiForm x v < 0 := by
  obtain ⟨hx, hx0⟩ := hx
  obtain ⟨hv, hv0⟩ := hv
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => x i.succ) fun i => v i.succ
  simp only [minkowskiForm, ← sq] at hx hv ⊢
  have h1 : (∑ i : Fin n, x i.succ * v i.succ) ^ 2 < (x 0 * v 0) ^ 2 := by
    refine h.trans_lt ?_
    rw [show ∑ i : Fin n, x i.succ ^ 2 = x 0 ^ 2 - 1 by linarith,
      show ∑ i : Fin n, v i.succ ^ 2 = v 0 ^ 2 by linarith]
    nlinarith [sq_pos_of_pos hv0]
  have h2 := lt_of_abs_lt (sq_lt_sq.1 h1 |>.trans_eq (abs_of_pos (mul_pos hx0 hv0)))
  linarith

/-- A Lorentz transformation carries the light cone to itself. -/
theorem mulVec_mem_lightCone (A : lorentzGroup n) (v : lightCone n) :
    A.1.1 *ᵥ v.1 ∈ lightCone n := by
  refine ⟨(A.2.1 _ _).trans v.2.1, ?_⟩
  have he : (Fin.cons 1 0 : Fin (n + 1) → ℝ) ∈ upperSheet n := by
    simp [upperSheet, minkowskiForm]
  have h := minkowskiForm_neg ((A⁻¹.2.2 _).2 he) v.2
  have e : A.1.1 *ᵥ (A⁻¹.1.1 *ᵥ Fin.cons 1 0) = Fin.cons 1 0 := by
    rw [mulVec_mulVec]
    exact (congrArg (fun B : lorentzGroup n => B.1.1 *ᵥ Fin.cons 1 0) (mul_inv_cancel A)).trans
      (one_mulVec _)
  rw [← A.2.1, e] at h
  simpa [minkowskiForm] using h

/-- The point of the sphere at infinity depends only on the ray of the null vector. -/
theorem spherePoint_eq_of_smul_eq {v w : lightCone n} {c : ℝ} (h : c • v.1 = w.1) :
    spherePoint v = spherePoint w := by
  have hc : c ≠ 0 := fun h0 => w.2.2.ne' (by rw [← h, h0, zero_smul, Pi.zero_apply])
  ext i
  simp only [spherePoint, ← h, Pi.smul_apply, smul_eq_mul]
  exact (mul_div_mul_left _ _ hc).symm

/-- A null vector is a multiple of the vector over its point of the sphere at infinity. -/
theorem smul_sphereVector (v : lightCone n) : v.1 0 • (sphereVector (spherePoint v)).1 = v.1 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [sphereVector]
  · simp [sphereVector, spherePoint, mul_div_cancel₀ _ v.2.2.ne']

/-- The map of the sphere at infinity that a Lorentz transformation induces. -/
def sphereMap (A : lorentzGroup n) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  spherePoint ⟨A.1.1 *ᵥ (sphereVector ξ).1, mulVec_mem_lightCone A (sphereVector ξ)⟩

/-- The map of a product is the composite of the maps. -/
theorem sphereMap_mul (A B : lorentzGroup n) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereMap (A * B) ξ = sphereMap A (sphereMap B ξ) :=
  (spherePoint_eq_of_smul_eq (by
    rw [← mulVec_smul, sphereMap, smul_sphereVector, mulVec_mulVec]
    rfl)).symm

/-- The identity induces the identity. -/
theorem sphereMap_one (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereMap 1 ξ = ξ := by
  ext i
  simp [sphereMap, spherePoint, sphereVector]

/-- The map of a Lorentz transformation is continuous. -/
theorem continuous_sphereMap (A : lorentzGroup n) : Continuous (sphereMap A) := by
  have hw : Continuous fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (sphereVector ξ).1 :=
    continuous_pi fun i => Fin.cases continuous_const
      (fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) i
  have hA := continuous_pi_iff.1 (continuous_const (y := A.1.1).matrix_mulVec hw)
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n =>
    (hA i.succ).div₀ (hA 0) fun ξ =>
      (mulVec_mem_lightCone A (sphereVector ξ)).2.ne')).subtype_mk _

/-- The **action of the isometries on the sphere at infinity**: a linear map of Minkowski space
`ℝⁿ⁺¹` that preserves the form and the upper sheet of the hyperboloid permutes the rays of the light
cone, which are the points of the unit sphere.

See more: thurston-gt3m-notes p.26
Convention: the sphere at infinity is the unit sphere that bounds the projective model, and its point `ξ` is the ray of `(1, ξ)`. -/
def sphereAction (n : ℕ) : lorentzGroup n →*
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun A :=
    { toFun := sphereMap A
      invFun := sphereMap A⁻¹
      left_inv := fun ξ => by rw [← sphereMap_mul, inv_mul_cancel, sphereMap_one]
      right_inv := fun ξ => by rw [← sphereMap_mul, mul_inv_cancel, sphereMap_one]
      continuous_toFun := continuous_sphereMap A
      continuous_invFun := continuous_sphereMap A⁻¹ }
  map_one' := Homeomorph.ext sphereMap_one
  map_mul' A B := Homeomorph.ext (sphereMap_mul A B)

/-- The point of the Riemann sphere depends only on the ray of the null vector. -/
theorem idealPoint_eq_of_smul_eq {v w : lightCone 3} {c : ℝ} (h : c • v.1 = w.1) :
    idealPoint v = idealPoint w := by
  have hc : c ≠ 0 := fun h0 => w.2.2.ne' (by rw [← h, h0, zero_smul, Pi.zero_apply])
  simp only [idealPoint, ← h, Pi.smul_apply, smul_eq_mul, mul_right_inj' hc, ← mul_sub,
    mul_div_mul_left _ _ hc]

/-- The vector over a point of the Riemann sphere lies over this point. -/
theorem idealPoint_idealVector (p : OnePoint ℂ) : idealPoint (idealVector p) = p := by
  induction p using OnePoint.rec with
  | infty => simp [idealPoint, idealVector]
  | coe z =>
    have h : (normSq z + 1) / 2 - (normSq z - 1) / 2 = 1 := by ring
    have h' : (normSq z + 1) / 2 ≠ (normSq z - 1) / 2 := fun e => by simp [e] at h
    simp [idealPoint, idealVector, h, h']

/-- A null vector is a multiple of the vector over its point of the Riemann sphere. -/
theorem exists_smul_idealVector (v : lightCone 3) :
    ∃ c : ℝ, c • (idealVector (idealPoint v)).1 = v.1 := by
  obtain ⟨v, hv, h0⟩ := v
  rw [minkowskiForm_four] at hv
  by_cases h : v 0 = v 3
  · have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    refine ⟨2 * v 0, ?_⟩
    rw [idealPoint, if_pos h]
    ext i
    fin_cases i <;> simp [idealVector, h1, h2, ← h] <;> ring
  · have hd : v 0 - v 3 ≠ 0 := sub_ne_zero.2 h
    refine ⟨v 0 - v 3, ?_⟩
    rw [idealPoint, if_neg h]
    ext i
    fin_cases i <;> simp [idealVector, normSq_apply] <;> field_simp <;> linear_combination hv

/-- The inverse stereographic projection extends continuously to `∞`. -/
theorem continuous_spherePoint_idealVector :
    Continuous fun p : OnePoint ℂ => spherePoint (idealVector p) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hpos : ∀ z : ℂ, 0 < (normSq z + 1) / 2 := fun z =>
    half_pos (add_pos_of_nonneg_of_pos (normSq_nonneg z) one_pos)
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun z =>
      norm_nonneg _) ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_norm_cocompact_atTop (E := ℂ))))
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
    have hn := normSq_eq_norm_sq z
    have hr := abs_re_le_norm z
    have hi := abs_im_le_norm z
    have hN : normSq z + 1 ≠ 0 := fun h => by simpa [h] using hpos z
    have key : ∀ x y : ℝ, |x| ≤ ‖z‖ → y = x / ((normSq z + 1) / 2) → ‖y‖ ≤ 2 / ‖z‖ := by
      rintro x _ hx rfl
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos z), hn]
      field_simp
      nlinarith
    fin_cases i
    · exact key z.re _ hr (by simp [idealVector])
    · exact key z.im _ hi (by simp [idealVector])
    · refine key (-1) _ (by simpa using hz) ?_
      simp [idealVector]
      field_simp
      ring
  · have hc : Continuous fun z : ℂ =>
        ![z.re, z.im, (normSq z - 1) / 2] i / ((normSq z + 1) / 2) := by
      refine Continuous.div₀ ?_ (by fun_prop) fun z => (hpos z).ne'
      fin_cases i <;> simp <;> fun_prop
    refine hc.congr fun z => ?_
    fin_cases i <;> simp [idealVector]

/-- The points of the Riemann sphere and of the unit sphere as rays of the light cone. -/
def sphereEquiv : OnePoint ℂ ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p := spherePoint (idealVector p)
  invFun ξ := idealPoint (sphereVector ξ)
  left_inv p := (idealPoint_eq_of_smul_eq (smul_sphereVector (idealVector p))).trans
    (idealPoint_idealVector p)
  right_inv ξ := by
    obtain ⟨c, hc⟩ := exists_smul_idealVector (sphereVector ξ)
    refine (spherePoint_eq_of_smul_eq hc).trans ?_
    ext i
    simp [spherePoint, sphereVector]

/-- The **Riemann sphere as the unit sphere** of `ℝ³`: the point `z` goes to
`(2 Re z, 2 Im z, |z|² - 1) / (|z|² + 1)`, by the inverse stereographic projection from the north
pole `(0, 0, 1)`, and `∞` goes to the north pole.

See more: standard notion (stereographic projection) -/
def riemannSphere : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := sphereEquiv
  continuous_toFun := continuous_spherePoint_idealVector
  continuous_invFun :=
    continuous_spherePoint_idealVector.continuous_symm_of_equiv_compact_to_t2 (f := sphereEquiv)

/-- The **extension of the isometries of hyperbolic 3-space to the Riemann sphere at infinity**: the
action of the isometry group by homeomorphisms of `ℂ ∪ {∞}`.  It is the action on the rays of the
light cone, seen on the Riemann sphere.

See more: standard notion (extension of isometries of hyperbolic space to the sphere at infinity)
Convention: all isometries act, those that reverse the orientation too; the isometry of a matrix acts by its Möbius transformation. -/
def boundaryAction :
    (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) →* (OnePoint ℂ ≃ₜ OnePoint ℂ) where
  toFun f := riemannSphere.trans ((sphereAction 3 (lorentzAction f)).trans riemannSphere.symm)
  map_one' := by
    ext p
    simp
  map_mul' f g := by
    ext p
    simp

/-- The **set at infinity** of a set `S` of points of hyperbolic 3-space: the points of `ℂ ∪ {∞}` at
which `S` accumulates.  For an orbit of a group this is its limit set.

See more: standard notion (boundary at infinity of a subset of hyperbolic space) -/
def pointsAtInfinity (S : Set Hyperbolic.UpperHalfSpace) : Set (OnePoint ℂ) :=
  {p | ∃ᶠ x in Hyperbolic.idealNhds p, x ∈ S}

/-- The **exponential of the Busemann function** of a point `ξ` of the sphere at infinity: at a
point `x` of the hyperboloid it is `-⟨x, (1, ξ)⟩`, which is the limit of `exp (d(x, c(t)) - t)`
along the ray `c` from `(1, 0, …, 0)` to `ξ`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Keller-Ressel, A Theory of Hyperbolic Prototype Learning, arXiv:2010.07744, Section 2.2;
Druţu–Kapovich, Geometric Group Theory, Definition 3.82; Kapovich–Benakli, Boundaries of hyperbolic
groups, arXiv:math/0202286, Definition 15.2
Convention: the Busemann function is zero at the base point `(1, 0, …, 0)` of the hyperboloid and decreases towards `ξ`. -/
def expBusemann (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : upperSheet n) : ℝ :=
  -minkowskiForm x.1 (sphereVector ξ).1

/-- The **direction of a point at infinity** seen from a point `x` of the hyperboloid: the unit
tangent vector at `x` of the ray from `x` to the point `ξ` of the sphere at infinity.

See more: thurston-gt3m-notes p.20 ; thurston-gt3m-notes p.195 -/
def direction (x : upperSheet n) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Fin (n + 1) → ℝ :=
  (expBusemann ξ x)⁻¹ • (sphereVector ξ).1 - x.1

/-- The **visual distance** of two points at infinity, seen from a point `x` of hyperbolic space:
half the distance of their directions in the unit sphere of the tangent space at `x`, which is the
sine of half the angle between the rays from `x` to the two points.  It is `exp (-(ξ | η))`, where
`(ξ | η)` is the Gromov product of the two points at `x`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Davies, Characterising trees and hyperbolic spaces by their boundaries, arXiv:2308.15124,
Section 2.9, eq. (3); Kapovich–Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286,
Definition 2.17
Convention: the distance is measured along the chord, so opposite points have distance one. -/
def visualDist (x : upperSheet n) (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  √(minkowskiForm (direction x ξ - direction x η) (direction x ξ - direction x η)) / 2

end Published3.HyperboloidModel
