/-
Tests for the action of the isometries of hyperbolic space on the sphere at infinity.
-/
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Links3.Hyperbolic.LorentzTranslation
import Canon.Published2.Metric.Geodesic
import Canon.Published3.Hyperbolic.BoundaryAction
import Canon.Published3.Hyperbolic.HyperboloidModel.Sanity
import Canon.Published3.Hyperbolic.LightCone.Sanity
import Canon.Published3.Hyperbolic.LorentzAction.Sanity

/-!
# Tests for `Canon.Published3.Hyperbolic.BoundaryAction`

* The action on the sphere at infinity is that on the rays of the light cone.  On the Riemann sphere
  a matrix acts by its Möbius transformation, a reflection by complex conjugation, and the action is
  the continuous extension of the isometry.
* The limit set of a group is the set at infinity of an orbit; a vertical geodesic has two points at
  infinity.
* The exponential of the Busemann function is the limit of `exp (d(x, c(t)) - t)` along a ray `c`,
  and so the exponential of `Published2.Metric.busemann c`.
* The direction of a point at infinity is a unit tangent vector, and its geodesic tends to the
  point.  The visual distance is the sine of half the angle between directions and the exponential
  of minus the Gromov product; isometries preserve it, and it depends on the point from which one
  looks.
-/

namespace Published3.BoundaryActionSanity

open Complex ComplexConjugate Matrix Hyperboloid HyperboloidModel Filter
open HyperboloidModelSanity LorentzActionSanity
open scoped MatrixGroups OnePoint Topology

variable {n : ℕ}

/-- Property. The point `A ξ` of the sphere at infinity is the ray of the image of `(1, ξ)` under
the linear map `A`. -/
theorem exists_smul_sphereVector_sphereAction (A : lorentzGroup n)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ c : ℝ, 0 < c ∧ c • (sphereVector (sphereAction n A ξ)).1 = A.1.1 *ᵥ (sphereVector ξ).1 :=
  ⟨_, (mulVec_mem_lightCone A (sphereVector ξ)).2,
    smul_sphereVector ⟨_, mulVec_mem_lightCone A (sphereVector ξ)⟩⟩

/-- Value. The points `0`, `1`, `i` and `∞` of the Riemann sphere are the south pole, two points of
the equator and the north pole of the unit sphere. -/
theorem riemannSphere_values :
    (riemannSphere ((0 : ℂ) : OnePoint ℂ)).1 = !₂[0, 0, -1] ∧
      (riemannSphere ((1 : ℂ) : OnePoint ℂ)).1 = !₂[1, 0, 0] ∧
      (riemannSphere ((I : ℂ) : OnePoint ℂ)).1 = !₂[0, 1, 0] ∧
      (riemannSphere ∞).1 = !₂[0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [riemannSphere, sphereEquiv, spherePoint, idealVector]

/-- The image of a point at infinity lies on the ray of the image of each vector over it. -/
theorem boundaryAction_idealPoint (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (v : lightCone 3) : boundaryAction f (idealPoint v) =
      idealPoint ⟨_, mulVec_mem_lightCone (lorentzAction f) v⟩ := by
  obtain ⟨c, hc⟩ := exists_smul_idealVector v
  refine (idealPoint_eq_of_smul_eq (smul_sphereVector _)).trans
    (idealPoint_eq_of_smul_eq (c := c * (idealVector (idealPoint v)).1 0) ?_)
  rw [mul_smul, ← mulVec_smul, ← mulVec_smul]
  exact congrArg _ ((congrArg _ (smul_sphereVector (idealVector (idealPoint v)))).trans hc)

/-- Property. The isometry of a matrix of `SL(2, ℂ)` acts on the Riemann sphere by the Möbius
transformation of the matrix. -/
theorem boundaryAction_moebius (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    boundaryAction (Hyperbolic.moebius g) p = Hyperbolic.moebiusAtInfinity g p := by
  obtain ⟨h, rfl⟩ := Hyperbolic.exists_moebiusAtInfinity_infty_eq p
  obtain ⟨hm, hi⟩ := LightConeSanity.idealPoint_horoballVector h
  obtain ⟨hm', hi'⟩ := LightConeSanity.idealPoint_horoballVector (g * h)
  rw [← hi, boundaryAction_idealPoint, hi]
  have e :
      (⟨_, mulVec_mem_lightCone (lorentzAction (Hyperbolic.moebius g)) ⟨horoballVector h, hm⟩⟩ :
      lightCone 3) = ⟨_, hm'⟩ := Subtype.ext (LightConeSanity.lorentzAction_horoballVector g h)
  rw [e, hi']
  simp [Hyperbolic.moebiusAtInfinity, mul_smul]

/-- Value. The reflection `(z, t) ↦ (conj z, t)` acts on the Riemann sphere by complex conjugation.
-/
theorem boundaryAction_reflection (p : OnePoint ℂ) :
    boundaryAction Hyperbolic.reflection p = p.map conj := by
  obtain ⟨v, rfl⟩ : ∃ v, idealPoint v = p := ⟨_, idealPoint_idealVector p⟩
  rw [boundaryAction_idealPoint]
  simp only [idealPoint, lorentzAction_reflection, mulVec_diagonal]
  by_cases h : v.1 0 = v.1 3
  · simp [h]
  · simp [h, Complex.ext_iff, neg_div]

/-- Value. The translation `(z, t) ↦ (z + 1, t)` fixes `∞` and carries `0` to `1`. -/
theorem boundaryAction_translation :
    boundaryAction (Hyperbolic.translation 1) ∞ = ∞ ∧
      boundaryAction (Hyperbolic.translation 1) ((0 : ℂ) : OnePoint ℂ) =
      ((1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rw [← idealPoint_idealVector ∞, boundaryAction_idealPoint]
    simp [idealPoint, idealVector, lorentzAction_translation_one, mulVec, dotProduct,
      Fin.sum_univ_four]
    norm_num
  · rw [← idealPoint_idealVector ((0 : ℂ) : OnePoint ℂ), boundaryAction_idealPoint]
    simp [idealPoint, idealVector, lorentzAction_translation_one, mulVec, dotProduct,
      Fin.sum_univ_four]
    norm_num
    rfl

/-- Property. The action on the Riemann sphere extends the isometry continuously: when a point of
the upper half-space tends to a point `p` at infinity, its image tends to the image of `p`. -/
theorem tendsto_boundaryAction (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (p : OnePoint ℂ) :
    Tendsto f (Hyperbolic.idealNhds p) (Hyperbolic.idealNhds (boundaryAction f p)) := by
  have hm : ∀ A p, Tendsto (Hyperbolic.moebius A) (Hyperbolic.idealNhds p)
      (Hyperbolic.idealNhds (boundaryAction (Hyperbolic.moebius A) p)) := fun A p => by
    rw [boundaryAction_moebius]
    exact Hyperbolic.tendsto_smul_idealNhds A p
  obtain ⟨A, rfl | rfl⟩ := Hyperbolic.exists_moebius_eq_or_eq_mul_reflection f
  · exact hm A p
  · rw [map_mul]
    have h := Hyperbolic.tendsto_reflection_idealNhds p
    rw [← boundaryAction_reflection] at h
    exact (hm A _).comp h

/-- Property. The limit set of a group is the set at infinity of the orbit of the base point. -/
theorem limitSet_eq (Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) :
    Hyperbolic.limitSet Γ = pointsAtInfinity {x | ∃ γ ∈ Γ, γ (.mk 0 1 one_pos) = x} :=
  rfl

/-- Value. The points at infinity of the vertical geodesic over `0` are `0` and `∞`. -/
theorem pointsAtInfinity_vertical :
    pointsAtInfinity {x | x.z = 0} = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  have h0 : Tendsto (fun k : ℕ => Hyperbolic.UpperHalfSpace.mk 0 (1 / ((k : ℝ) + 1))
      Nat.one_div_pos_of_nat) atTop (Hyperbolic.idealNhds ((0 : ℂ) : OnePoint ℂ)) := by
    rw [Hyperbolic.tendsto_idealNhds_coe_iff]
    simpa using tendsto_const_nhds.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Tendsto (fun k : ℕ => Hyperbolic.UpperHalfSpace.mk 0 ((k : ℝ) + 1) k.cast_add_one_pos)
      atTop (Hyperbolic.idealNhds ∞) :=
    Hyperbolic.tendsto_idealNhds_infty_of_t
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  ext p
  constructor
  · intro h
    induction p using OnePoint.rec with
    | infty => simp
    | coe b =>
      have ht := ((continuous_fst.tendsto (b, (0 : ℝ))).comp
        (Hyperbolic.tendsto_idealNhds_coe_iff.1 (tendsto_id (x := Hyperbolic.idealNhds b))))
      by_contra hb
      have hb0 : b ≠ 0 := fun e => hb (by simp [e])
      exact h (ht.eventually_ne hb0)
  · rintro (rfl | rfl)
    · exact h0.frequently (Frequently.of_forall fun k => by simp)
    · exact h1.frequently (Frequently.of_forall fun k => by simp)

/-- Property. The set at infinity of the image of a set under an isometry is the image of its set at
infinity. -/
theorem pointsAtInfinity_image (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (S : Set Hyperbolic.UpperHalfSpace) :
    pointsAtInfinity (f '' S) = boundaryAction f '' pointsAtInfinity S := by
  have h : ∀ (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) S p,
      p ∈ pointsAtInfinity S → boundaryAction f p ∈ pointsAtInfinity (f '' S) := fun f S p hp =>
    (tendsto_boundaryAction f p).frequently (hp.mono fun x hx => ⟨x, hx, rfl⟩)
  ext p
  constructor
  · intro hp
    refine ⟨boundaryAction f⁻¹ p, ?_, ?_⟩
    · have e : (fun x => f⁻¹ (f x)) '' S = S :=
        (Set.image_congr fun x _ => f.symm_apply_apply x).trans (Set.image_id' S)
      have h1 := h f⁻¹ _ p hp
      rwa [Set.image_image, e] at h1
    · rw [map_inv]
      exact (boundaryAction f).apply_symm_apply p
  · rintro ⟨q, hq, rfl⟩
    exact h f S q hq

/-- Value. In the upper half-space the exponential of the Busemann function of `∞` is the reciprocal
of the height. -/
theorem expBusemann_infty (p : Hyperbolic.UpperHalfSpace) :
    expBusemann (riemannSphere ∞) (ofHalfSpace p) = 1 / p.t := by
  have ht := p.t_pos.ne'
  have h : (sphereVector (riemannSphere ∞)).1 = ![1, 0, 0, 1] := by
    ext i
    refine Fin.cases rfl (fun i => ?_) i
    change (riemannSphere ∞).1 i = _
    fin_cases i <;> simp [riemannSphere, sphereEquiv, spherePoint, idealVector]
  rw [expBusemann, h, minkowskiForm_four]
  simp [ofHalfSpace]
  field_simp
  ring

/-- The vectors `cosh t e₀ + sinh t (0, ξ)` of the ray from the base point to `ξ`. -/
theorem minkowskiForm_ray (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : upperSheet n)
    (t : ℝ) : -minkowskiForm x.1 (Fin.cons (Real.cosh t) fun i => Real.sinh t * ξ.1 i) =
      (Real.exp t * expBusemann ξ x + Real.exp (-t) * (2 * x.1 0 - expBusemann ξ x)) / 2 := by
  have h : ∑ i : Fin n, x.1 i.succ * (Real.sinh t * ξ.1 i) =
      Real.sinh t * ∑ i : Fin n, x.1 i.succ * ξ.1 i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [minkowskiForm, expBusemann, sphereVector, Fin.cons_zero, Fin.cons_succ, h]
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- The exponential of the Busemann function is positive. -/
theorem expBusemann_pos (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : upperSheet n) :
    0 < expBusemann ξ x :=
  neg_pos.2 (minkowskiForm_neg x.2 (sphereVector ξ).2)

/-- Property. The exponential of the Busemann function is the limit of `exp (d(x, c(t)) - t)` along
the ray `c(t) = cosh t e₀ + sinh t ξ` from the base point to `ξ`. -/
theorem tendsto_exp_dist_sub (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : upperSheet n) :
    Tendsto (fun t => Real.exp (hyperbolicDist x.1
      (Fin.cons (Real.cosh t) fun i => Real.sinh t * ξ.1 i) - t)) atTop (𝓝 (expBusemann ξ x)) := by
  set P := expBusemann ξ x with hP
  have hP0 : 0 < P := expBusemann_pos ξ x
  set y : ℝ → ℝ := fun t => -minkowskiForm x.1 (Fin.cons (Real.cosh t) fun i => Real.sinh t * ξ.1 i)
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hy : Tendsto (fun t => y t * Real.exp (-t)) atTop (𝓝 (P / 2)) := by
    have h1 : Tendsto (fun t : ℝ => (P + Real.exp (-t) * Real.exp (-t) * (2 * x.1 0 - P)) / 2) atTop
        (𝓝 ((P + 0 * 0 * (2 * x.1 0 - P)) / 2)) :=
      (((he.mul he).mul_const _).const_add P).div_const 2
    simp only [zero_mul, add_zero] at h1
    refine h1.congr fun t => ?_
    have h2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [y, minkowskiForm_ray, ← hP]
    linear_combination (-P / 2) * h2
  have hy1 : Tendsto y atTop atTop :=
    (hy.pos_mul_atTop (half_pos hP0) Real.tendsto_exp_atTop).congr fun t => by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hs : Tendsto (fun t => y t * Real.exp (-t) +
      √((y t * Real.exp (-t)) ^ 2 - Real.exp (-t) ^ 2)) atTop
      (𝓝 (P / 2 + √((P / 2) ^ 2 - 0 ^ 2))) :=
    hy.add ((hy.pow 2).sub (he.pow 2)).sqrt
  rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (half_pos hP0).le, add_halves] at hs
  refine hs.congr' ?_
  filter_upwards [hy1.eventually_ge_atTop 1] with t ht
  have h : Real.exp (Real.arcosh (y t) - t) = (y t + √(y t ^ 2 - 1)) * Real.exp (-t) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_arcosh ht]
  refine Eq.trans ?_ h.symm
  rw [add_mul, mul_pow, ← sub_one_mul, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Link. In hyperbolic space, seen in the hyperboloid by a map `f` that preserves distances, it is
the exponential of the Busemann function of the ray from the base point to `ξ`. -/
theorem exp_busemann {X : Type*} [PseudoMetricSpace X] {f : X → upperSheet n}
    (hf : ∀ x y, hyperbolicDist (f x).1 (f y).1 = dist x y)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {c : NNReal → X}
    (hc : ∀ t, (f (c t)).1 = Fin.cons (Real.cosh t) fun i => Real.sinh t * ξ.1 i) (x : X) :
    Real.exp (Published2.Metric.busemann c x) = expBusemann ξ (f x) := by
  have hP := expBusemann_pos ξ (f x)
  have h : Tendsto (fun t : NNReal => dist x (c t) - t) atTop
      (𝓝 (Real.log (expBusemann ξ (f x)))) :=
    (((Real.continuousAt_log hP.ne').tendsto.comp (tendsto_exp_dist_sub ξ (f x))).comp
      (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun t => by
        simp only [Function.comp_apply, id]
        rw [← hc, hf, Real.log_exp]
  rw [Published2.Metric.busemann, h.limUnder_eq, Real.exp_log hP]

/-- The Minkowski form is additive in its first argument, and symmetric. -/
theorem minkowskiForm_sub (u v w : Fin (n + 1) → ℝ) :
    minkowskiForm (u - v) w = minkowskiForm u w - minkowskiForm v w := by
  rw [sub_eq_add_neg, minkowskiForm_add, ← neg_one_smul ℝ v, minkowskiForm_smul]
  ring

/-- Property. The direction of a point at infinity is a unit tangent vector at the given point. -/
theorem minkowskiForm_direction (x : upperSheet n)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minkowskiForm (direction x ξ) x.1 = 0 ∧
      minkowskiForm (direction x ξ) (direction x ξ) = 1 := by
  have hP := (expBusemann_pos ξ x).ne'
  have h : minkowskiForm (sphereVector ξ).1 x.1 = -expBusemann ξ x := by
    rw [minkowskiForm_comm, expBusemann, neg_neg]
  have h0 : minkowskiForm (direction x ξ) x.1 = 0 := by
    rw [direction, minkowskiForm_sub, minkowskiForm_smul, h, x.2.1]
    field_simp
    ring
  refine ⟨h0, ?_⟩
  nth_rw 1 [direction]
  rw [minkowskiForm_sub, minkowskiForm_comm x.1, h0, sub_zero, minkowskiForm_smul,
    minkowskiForm_comm, direction, minkowskiForm_sub, minkowskiForm_smul, (sphereVector ξ).2.1,
    minkowskiForm_comm x.1, h]
  field_simp
  ring

/-- Property. The geodesic `cosh t x + sinh t u` from `x` in the direction `u` of `ξ` tends to `ξ`:
suitable multiples of its vectors tend to a multiple of `(1, ξ)`. -/
theorem tendsto_geodesic (x : upperSheet n) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (fun t => (2 * Real.exp (-t)) • (Real.cosh t • x.1 + Real.sinh t • direction x ξ)) atTop
      (𝓝 ((expBusemann ξ x)⁻¹ • (sphereVector ξ).1)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-t) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have h := ((he.const_add 1).smul_const x.1).add ((he.const_sub 1).smul_const (direction x ξ))
  rw [add_zero, sub_zero, one_smul, one_smul, direction, add_sub_cancel] at h
  refine h.congr fun t => ?_
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [smul_add, smul_smul, smul_smul, Real.cosh_eq, Real.sinh_eq, direction]
  congr 2
  · linear_combination -h2
  · linear_combination -h2

/-- The square of the length of the difference of two directions. -/
theorem minkowskiForm_direction_sub (x : upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minkowskiForm (direction x ξ - direction x η) (direction x ξ - direction x η) =
      2 - 2 * minkowskiForm (direction x ξ) (direction x η) := by
  rw [minkowskiForm_sub, minkowskiForm_comm _ (_ - _), minkowskiForm_comm _ (_ - _),
    minkowskiForm_sub, minkowskiForm_sub, (minkowskiForm_direction x ξ).2,
    (minkowskiForm_direction x η).2, minkowskiForm_comm (direction x η)]
  ring

/-- The product of two directions. -/
theorem minkowskiForm_direction_direction (x : upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minkowskiForm (direction x ξ) (direction x η) = 1 +
      minkowskiForm (sphereVector ξ).1 (sphereVector η).1 /
      (expBusemann ξ x * expBusemann η x) := by
  have hP := (expBusemann_pos ξ x).ne'
  have hQ := (expBusemann_pos η x).ne'
  have h : ∀ ξ, minkowskiForm (sphereVector ξ).1 x.1 = -expBusemann ξ x := fun ξ => by
    rw [minkowskiForm_comm, expBusemann, neg_neg]
  rw [direction, minkowskiForm_sub, minkowskiForm_comm x.1, (minkowskiForm_direction x η).1,
    sub_zero,
    minkowskiForm_smul, minkowskiForm_comm, direction, minkowskiForm_sub, minkowskiForm_smul,
    minkowskiForm_comm x.1, h, minkowskiForm_comm (sphereVector η).1]
  field_simp
  ring

/-- Property. The visual distance in terms of the Euclidean distance on the unit sphere and the
Busemann functions. -/
theorem visualDist_eq (x : upperSheet n) (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    visualDist x ξ η = dist ξ η / (2 * √(expBusemann ξ x * expBusemann η x)) := by
  have hd : dist ξ η ^ 2 = -(2 * minkowskiForm (sphereVector ξ).1 (sphereVector η).1) := by
    have h1 := (sphereVector ξ).2.1
    have h2 := (sphereVector η).2.1
    simp only [minkowskiForm, sphereVector, Fin.cons_zero, Fin.cons_succ] at h1 h2 ⊢
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h3 : ∀ i : Fin n, dist (ξ.1 i) (η.1 i) ^ 2 =
        ξ.1 i * ξ.1 i + η.1 i * η.1 i - 2 * (ξ.1 i * η.1 i) := fun i => by
      rw [Real.dist_eq, sq_abs]
      ring
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [visualDist, minkowskiForm_direction_sub, minkowskiForm_direction_direction,
    show ∀ a b : ℝ, 2 - 2 * (1 + a / b) = -(2 * a) / b by intros; ring, ← hd,
    Real.sqrt_div' _ (mul_pos (expBusemann_pos ξ x) (expBusemann_pos η x)).le,
    Real.sqrt_sq dist_nonneg, div_div, mul_comm 2]

/-- A vector orthogonal to a point of hyperbolic space has nonnegative square. -/
theorem minkowskiForm_self_nonneg {x w : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (h : minkowskiForm w x = 0) : 0 ≤ minkowskiForm w w := by
  obtain ⟨hx, hx0⟩ := hx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => w i.succ)
    fun i => x i.succ
  simp only [minkowskiForm, ← sq] at hx h ⊢
  rw [show ∑ i : Fin n, w i.succ * x i.succ = w 0 * x 0 by linarith,
    show ∑ i : Fin n, x i.succ ^ 2 = x 0 ^ 2 - 1 by linarith] at hcs
  have hw : 0 ≤ ∑ i : Fin n, w i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra! hlt
  nlinarith [mul_pos hx0 hx0]

/-- Property. The visual distance is the sine of half the angle between the directions of the two
points. -/
theorem visualDist_eq_sin (x : upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    visualDist x ξ η =
      Real.sin (Real.arccos (minkowskiForm (direction x ξ) (direction x η)) / 2) := by
  have h1 := minkowskiForm_self_nonneg x.2 (w := direction x ξ - direction x η) (by
    rw [minkowskiForm_sub, (minkowskiForm_direction x ξ).1, (minkowskiForm_direction x η).1,
      sub_zero])
  have h2 := minkowskiForm_self_nonneg x.2 (w := direction x ξ + direction x η) (by
    rw [minkowskiForm_add, (minkowskiForm_direction x ξ).1, (minkowskiForm_direction x η).1,
      add_zero])
  rw [minkowskiForm_direction_sub] at h1
  rw [minkowskiForm_add, minkowskiForm_comm _ (_ + _), minkowskiForm_comm _ (_ + _),
    minkowskiForm_add,
    minkowskiForm_add, (minkowskiForm_direction x ξ).2, (minkowskiForm_direction x η).2,
    minkowskiForm_comm (direction x η)] at h2
  rw [visualDist, minkowskiForm_direction_sub, Real.sin_half_eq_sqrt (Real.arccos_nonneg _)
    ((Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])),
    Real.cos_arccos (by linarith) (by linarith),
    show ∀ c : ℝ, 2 - 2 * c = 2 ^ 2 * ((1 - c) / 2) by intros; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le, mul_div_cancel_left₀ _ two_ne_zero]

/-- Half of `d(x, y) + d(x, z) - d(y, z)`, the **Gromov product** of `y` and `z` at `x`. -/
noncomputable def gromovProduct (x y z : Fin (n + 1) → ℝ) : ℝ :=
  (hyperbolicDist x y + hyperbolicDist x z - hyperbolicDist y z) / 2

/-- Property. The visual distance is `exp (-(ξ | η))` for the Gromov product at `x`, the limit of
the Gromov products of points that run along the rays from `x` to `ξ` and to `η`. -/
theorem tendsto_exp_neg_gromovProduct (x : upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (fun t => Real.exp (-gromovProduct x.1 (Real.cosh t • x.1 + Real.sinh t • direction x ξ)
      (Real.cosh t • x.1 + Real.sinh t • direction x η))) atTop (𝓝 (visualDist x ξ η)) := by
  set c := minkowskiForm (direction x ξ) (direction x η) with hc
  have hdiff : 0 ≤ 2 - 2 * c := by
    rw [hc, ← minkowskiForm_direction_sub]
    exact minkowskiForm_self_nonneg x.2 (by rw [minkowskiForm_sub, (minkowskiForm_direction x ξ).1,
      (minkowskiForm_direction x η).1, sub_zero])
  have hray : ∀ t ζ, minkowskiForm x.1 (Real.cosh t • x.1 + Real.sinh t • direction x ζ) =
      -Real.cosh t := fun t ζ => by
    rw [minkowskiForm_comm, minkowskiForm_add, minkowskiForm_smul, minkowskiForm_smul, x.2.1,
      (minkowskiForm_direction x ζ).1]
    ring
  have hrays : ∀ t, -minkowskiForm (Real.cosh t • x.1 + Real.sinh t • direction x ξ)
      (Real.cosh t • x.1 + Real.sinh t • direction x η) = 1 + Real.sinh t ^ 2 * (1 - c) := by
    intro t
    rw [minkowskiForm_add, minkowskiForm_smul, minkowskiForm_smul, hray, minkowskiForm_comm,
      minkowskiForm_add, minkowskiForm_smul, minkowskiForm_smul, minkowskiForm_comm x.1,
      (minkowskiForm_direction x ξ).1, minkowskiForm_comm (direction x η), ← hc]
    linear_combination Real.cosh_sq t
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hy : Tendsto (fun t => (1 + Real.sinh t ^ 2 * (1 - c)) * Real.exp (-t) ^ 2) atTop
      (𝓝 ((1 - c) / 4)) := by
    have h1 := (he.pow 2).add ((((he.pow 2).const_sub 1).pow 2).mul_const ((1 - c) / 4))
    simp only [ne_eq, two_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow, one_mul,
      zero_add] at h1
    refine h1.congr fun t => ?_
    have h2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq]
    linear_combination
      (-(1 - c) / 4 * (Real.exp t * Real.exp (-t) + 1 - 2 * Real.exp (-t) ^ 2)) * h2
  have hs := (hy.add ((hy.pow 2).sub ((he.pow 2).pow 2)).sqrt).sqrt
  have hl : √((1 - c) / 4 + √(((1 - c) / 4) ^ 2 - (0 ^ 2) ^ 2)) = visualDist x ξ η := by
    rw [visualDist, minkowskiForm_direction_sub, ← hc, zero_pow two_ne_zero, zero_pow two_ne_zero,
      sub_zero, Real.sqrt_sq (by linarith),
      show (1 - c) / 4 + (1 - c) / 4 = (2 - 2 * c) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq two_pos.le]
  rw [hl] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hy1 : 1 ≤ 1 + Real.sinh t ^ 2 * (1 - c) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith))
  have hd : ∀ ζ, hyperbolicDist x.1 (Real.cosh t • x.1 + Real.sinh t • direction x ζ) = t :=
    fun ζ => by rw [hyperbolicDist, hray, neg_neg, Real.arcosh_cosh ht]
  rw [gromovProduct, hd, hd, hyperbolicDist, hrays, ← neg_div, Real.exp_half,
    show ∀ a : ℝ, -(t + t - a) = a + (-t + -t) by intro a; ring, Real.exp_add, Real.exp_add,
    Real.exp_arcosh hy1, ← sq]
  generalize 1 + Real.sinh t ^ 2 * (1 - c) = y
  rw [add_mul, mul_pow, ← sub_one_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- Property. An isometry carries the visual distance seen from a point to that seen from its image.
-/
theorem visualDist_sphereAction (A : lorentzGroup n) (x : upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    visualDist ⟨A.1.1 *ᵥ x.1, (A.2.2 _).2 x.2⟩ (sphereAction n A ξ) (sphereAction n A η) =
      visualDist x ξ η := by
  have h : ∀ ξ, direction ⟨A.1.1 *ᵥ x.1, (A.2.2 _).2 x.2⟩ (sphereAction n A ξ) =
      A.1.1 *ᵥ direction x ξ := fun ξ => by
    obtain ⟨c, hc, e⟩ := exists_smul_sphereVector_sphereAction A ξ
    have e' : (sphereVector (sphereAction n A ξ)).1 = c⁻¹ • (A.1.1 *ᵥ (sphereVector ξ).1) := by
      rw [← e, inv_smul_smul₀ hc.ne']
    rw [direction, expBusemann, e', minkowskiForm_comm, minkowskiForm_smul, A.2.1,
      minkowskiForm_comm,
      direction, mulVec_sub, mulVec_smul, smul_smul, expBusemann]
    congr 2
    field_simp
  rw [visualDist, visualDist, h, h, ← mulVec_sub, A.2.1]

/-- Value. From the base point `(1, 0, …, 0)` the sphere at infinity is seen as the unit sphere, so
the visual distance is half the Euclidean distance; opposite points have distance one. -/
theorem visualDist_base (hb : (Fin.cons 1 0 : Fin (n + 1) → ℝ) ∈ upperSheet n)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    visualDist ⟨_, hb⟩ ξ η = dist ξ η / 2 ∧ visualDist ⟨_, hb⟩ ξ (-ξ) = 1 := by
  have h : ∀ ξ, expBusemann ξ ⟨_, hb⟩ = 1 := fun ξ => by
    simp [expBusemann, minkowskiForm, sphereVector]
  have h1 : ∀ ξ η, visualDist ⟨_, hb⟩ ξ η = dist ξ η / 2 :=
    fun ξ η => by rw [visualDist_eq, h, h, mul_one, Real.sqrt_one, mul_one]
  refine ⟨h1 ξ η, ?_⟩
  rw [h1, Subtype.dist_eq, dist_eq_norm,
    show ((-ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n)) = -ξ.1 from rfl, sub_neg_eq_add, ← two_smul ℝ ξ.1, norm_smul,
    mem_sphere_zero_iff_norm.1 ξ.2]
  norm_num

/-- Value. The visual distance depends on the point from which one looks: from `(0, t)` in the upper
half-space the points `1` and `-1` of the Riemann sphere have visual distance `2 t / (1 + t²)`. -/
theorem visualDist_height (t : ℝ) (ht : 0 < t) :
    visualDist (ofHalfSpace (.mk 0 t ht)) (riemannSphere ((1 : ℂ) : OnePoint ℂ))
      (riemannSphere ((-1 : ℂ) : OnePoint ℂ)) = 2 * t / (1 + t ^ 2) := by
  have h1 : (sphereVector (riemannSphere ((1 : ℂ) : OnePoint ℂ))).1 = ![1, 1, 0, 0] := by
    ext i
    refine Fin.cases rfl (fun i => ?_) i
    change (riemannSphere ((1 : ℂ) : OnePoint ℂ)).1 i = _
    fin_cases i <;> simp [riemannSphere, sphereEquiv, spherePoint, idealVector]
  have h2 : (sphereVector (riemannSphere ((-1 : ℂ) : OnePoint ℂ))).1 = ![1, -1, 0, 0] := by
    ext i
    refine Fin.cases rfl (fun i => ?_) i
    change (riemannSphere ((-1 : ℂ) : OnePoint ℂ)).1 i = _
    fin_cases i <;> simp [riemannSphere, sphereEquiv, spherePoint, idealVector]
  have hP : ∀ v : Fin 4 → ℝ, v 0 = 1 → v 3 = 0 →
      -minkowskiForm (ofHalfSpace (.mk 0 t ht)).1 v = (1 + t ^ 2) / (2 * t) := fun v h0 h3 => by
    rw [minkowskiForm_four]
    simp [ofHalfSpace, h0, h3, add_comm]
  have h : 0 < (1 + t ^ 2) / (2 * t) := by positivity
  rw [visualDist, minkowskiForm_direction_sub, minkowskiForm_direction_direction, expBusemann,
    expBusemann, h1, h2, hP _ rfl rfl, hP _ rfl rfl, minkowskiForm_four,
    show 2 * t / (1 + t ^ 2) = ((1 + t ^ 2) / (2 * t))⁻¹ from (inv_div _ _).symm]
  set P := (1 + t ^ 2) / (2 * t)
  have e : 2 - 2 *
      (1 + (-(![1, 1, 0, 0] 0 * ![1, -1, 0, 0] 0) + (![1, 1, 0, 0] 1 * ![1, -1, 0, 0] 1 +
      ![1, 1, 0, 0] 2 * ![1, -1, 0, 0] 2 + ![1, 1, 0, 0] 3 * ![1, -1, 0, 0] 3)) / (P * P)) =
        (2 * P⁻¹) ^ 2 := by
    simp
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ two_ne_zero]

end Published3.BoundaryActionSanity
