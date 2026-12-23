/-
Tests for the notions of `Canon.Surface.Torus`.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Surface.CircleSphere
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

/-!
# Tests for the standard orientations of the circle and of the torus

The real line is oriented by the vector `1`, and the plane `ℝ × ℝ` as the product of two such
lines.  The tests say that the parametrisation `t ↦ exp (i t)` of the circle and the covering
`(s, t) ↦ (exp (i s), exp (i t))` of the torus preserve orientation, that this determines the
two orientations, and which standard self-maps preserve or reverse them.  The circle and the
torus have exactly two orientations each, a diffeomorphism of the circle preserves or reverses
its orientation, and the product orientation of the torus is the same for both orientations of
the circle.  The counterclockwise orientation is also compared with the standard orientation
of the sphere `S¹`, the unit circle of the plane oriented as the boundary of the unit disc: the
identification `z ↦ (Re z, Im z)` carries the one to the other, and the standard orientation of
the torus to the product of two of them; each comparison determines the orientation.
-/

namespace Surface.TorusSanity

open scoped Manifold ContDiff
open Module

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The counterclockwise orientation of the circle -/

/-- Pushed into the complex plane by the differential of the inclusion, the positive tangent
vector `circleTangent x` at the point `x` of the circle is `i * x`: the position vector turned
counterclockwise by a right angle. -/
theorem mfderiv_coe_circleTangent (x : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x (circleTangent x) =
      Complex.I * (x : ℂ) :=
  Surface.mfderiv_coe_circleTangent x

/-- Counterclockwise in the sense of the standard orientation of the plane `ℂ`: along a curve
on the circle which preserves orientation at the time `t`, the real line being oriented by the
vector `1`, the oriented angle from the position vector to the velocity is the right angle
`π / 2`. -/
theorem oangle_deriv_of_preservesAt (γ : ℝ → Circle) (t : ℝ)
    (hγ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).PreservesAt circleOrientation γ t) :
    Complex.orientation.oangle (γ t : ℂ) (deriv (fun s : ℝ => (γ s : ℂ)) t) =
      (Real.pi / 2 : ℝ) := by
  obtain ⟨c, hc, hd⟩ := Surface.deriv_coe_of_preservesAt hγ
  have h : (starRingEnd ℂ) (γ t : ℂ) * (Complex.I * (γ t : ℂ)) = Complex.I := by
    rw [← Circle.coe_inv_eq_conj, mul_left_comm, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, mul_one]
  rw [hd, Complex.orientation.oangle_smul_right_of_pos _ _ hc, Complex.oangle, h,
    Complex.arg_I]

/-- The parametrisation `t ↦ (cos t, sin t)` of the unit circle preserves orientation from the
real line to the circle. -/
theorem preserves_cos_sin (γ : ℝ → Circle)
    (hγ : ∀ t, (γ t : ℂ) = ⟨Real.cos t, Real.sin t⟩) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves circleOrientation γ :=
  Surface.preserves_cos_sin γ hγ

/-- The curve `t ↦ exp (i t)` preserves orientation from the real line to the circle. -/
theorem preserves_circleExp :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves circleOrientation Circle.exp :=
  Surface.preserves_circleExp

/-- An orientation of the circle is the counterclockwise one exactly when `t ↦ exp (i t)`
preserves orientation from the real line to it. -/
theorem preserves_circleExp_iff (o : Manifold.Orientation (𝓡 1) Circle) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves o Circle.exp ↔
      o = circleOrientation :=
  ⟨eq_circleOrientation_of_preserves_circleExp, fun h => h ▸ Surface.preserves_circleExp⟩

/-- At no time does `t ↦ exp (i t)` preserve orientation from the real line to the circle with
the clockwise orientation. -/
theorem not_preservesAt_neg_circleExp (s : ℝ) :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).PreservesAt (-circleOrientation)
      Circle.exp s :=
  (Surface.preserves_circleExp s).not_neg

/-- The clockwise orientation of the circle differs from the counterclockwise one. -/
theorem neg_circleOrientation_ne : -circleOrientation ≠ circleOrientation := by
  intro h
  apply not_preservesAt_neg_circleExp 0
  rw [h]
  exact Surface.preserves_circleExp 0

/-- The clockwise parametrisation `t ↦ exp (-i t)` reverses orientation from the real line to
the circle. -/
theorem reverses_circleExp_neg :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Reverses circleOrientation
      fun t : ℝ => Circle.exp (-t) := by
  intro s
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation) (fun t : ℝ => -t) s :=
    Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by simp)
  exact (Surface.preserves_circleExp (-s)).neg_neg.comp h1
    (Manifold.mdifferentiableAt_circleExp (-s))
    (differentiableAt_id.neg : DifferentiableAt ℝ (fun t : ℝ => -t) s).mdifferentiableAt

/-- The circle has exactly two orientations: every orientation of it is the counterclockwise
one or the clockwise one. -/
theorem eq_circleOrientation_or_eq_neg (o : Manifold.Orientation (𝓡 1) Circle) :
    o = circleOrientation ∨ o = -circleOrientation :=
  Manifold.Orientation.eq_or_eq_neg o circleOrientation

/-- Every diffeomorphism of the circle preserves its orientation or reverses it. -/
theorem preserves_or_reverses_diffeomorph (f : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    circleOrientation.Preserves circleOrientation f ∨
      circleOrientation.Reverses circleOrientation f := by
  have hloc : ∀ x ∈ (Set.univ : Set Circle), IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ f x :=
    fun x _ => f.isLocalDiffeomorph x
  have hbij : Function.Bijective (mfderiv (𝓡 1) (𝓡 1) f (1 : Circle)) :=
    ((f.isLocalDiffeomorph 1).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg circleOrientation circleOrientation hbij
    with h | h
  · exact Or.inl fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ hloc (Set.mem_univ _) (Set.mem_univ x)
  · exact Or.inr fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ hloc (Set.mem_univ _) (Set.mem_univ x)

/-- Rotations preserve the orientation of the circle. -/
theorem preserves_mul_left (a : Circle) :
    circleOrientation.Preserves circleOrientation fun z => a * z :=
  preserves_circleOrientation_mul_left a

/-- Complex conjugation `z ↦ z⁻¹` reverses the orientation of the circle. -/
theorem reverses_inv : circleOrientation.Reverses circleOrientation fun z : Circle => z⁻¹ :=
  reverses_circleOrientation_inv

/-- Complex conjugation `z ↦ z⁻¹` preserves the orientation of the circle at no point. -/
theorem not_preservesAt_inv (x : Circle) :
    ¬ circleOrientation.PreservesAt circleOrientation (fun z : Circle => z⁻¹) x := fun h =>
  h.not_neg (reverses_circleOrientation_inv x)

/-- The squaring map `z ↦ z ^ 2`, a double covering of the circle, preserves orientation. -/
theorem preserves_sq :
    circleOrientation.Preserves circleOrientation fun z : Circle => z ^ (2 : ℤ) :=
  preserves_circleOrientation_zpow (by norm_num)

/-- The power map `z ↦ z ^ n` preserves the orientation of the circle when `n > 0`. -/
theorem preserves_zpow {n : ℤ} (hn : 0 < n) :
    circleOrientation.Preserves circleOrientation fun z : Circle => z ^ n :=
  preserves_circleOrientation_zpow hn

/-- The power map `z ↦ z ^ n` reverses the orientation of the circle when `n < 0`. -/
theorem reverses_zpow {n : ℤ} (hn : n < 0) :
    circleOrientation.Reverses circleOrientation fun z : Circle => z ^ n :=
  reverses_circleOrientation_zpow hn

/-! ### Comparison with the standard orientation of the sphere `S¹` -/

/-- The identification `z ↦ (Re z, Im z)` of the circle of complex numbers with the unit circle
of the plane carries the counterclockwise orientation to the standard orientation of the sphere
`S¹`, that of the boundary of the unit disc with the outward normal first. -/
theorem exists_preserves_sphereOrientation :
    ∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ z : Circle, (f z : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).re, (z : ℂ).im]) ∧
      circleOrientation.Preserves (Manifold.sphereOrientation 1) f :=
  ⟨Manifold.circlePoint, fun _ => rfl, Surface.preserves_circlePoint⟩

/-- The identification `z ↦ (Re z, Im z)` carries the clockwise orientation of the circle to the
standard orientation of the sphere `S¹` at no point. -/
theorem not_preservesAt_neg_sphereOrientation
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hf : ∀ z : Circle, (f z : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).re, (z : ℂ).im])
    (x : Circle) :
    ¬ (-circleOrientation).PreservesAt (Manifold.sphereOrientation 1) f x := by
  have h : f = Manifold.circlePoint := funext fun z => Subtype.ext (hf z)
  rw [h]
  exact fun h' => h'.not_neg (Surface.preserves_circlePoint x).neg_neg

/-- An orientation of the circle is the counterclockwise one exactly when the identification
`z ↦ (Re z, Im z)` carries it to the standard orientation of the sphere `S¹`. -/
theorem preserves_sphereOrientation_iff (o : Manifold.Orientation (𝓡 1) Circle)
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hf : ∀ z : Circle, (f z : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).re, (z : ℂ).im]) :
    o.Preserves (Manifold.sphereOrientation 1) f ↔ o = circleOrientation := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases eq_circleOrientation_or_eq_neg o with rfl | rfl
    · rfl
    · exact absurd (h 1) (not_preservesAt_neg_sphereOrientation f hf 1)
  · have hfe : f = Manifold.circlePoint := funext fun z => Subtype.ext (hf z)
    rw [h, hfe]
    exact Surface.preserves_circlePoint

/-! ### The standard orientation of the torus -/

/-- The covering `(s, t) ↦ (exp (i s), exp (i t))` preserves orientation from the plane to the
torus. -/
theorem preserves_torusCover :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).Preserves torusOrientation
      (Prod.map Circle.exp Circle.exp) :=
  Surface.preserves_torusCover

/-- An orientation of the torus is the standard one exactly when the covering
`(s, t) ↦ (exp (i s), exp (i t))` preserves orientation from the plane to it. -/
theorem preserves_torusCover_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).Preserves o
      (Prod.map Circle.exp Circle.exp) ↔ o = torusOrientation :=
  ⟨eq_torusOrientation_of_preserves_torusCover, fun h => h ▸ Surface.preserves_torusCover⟩

/-- At every point `(a, b)` of the torus the velocity of `t ↦ (a * exp (i t), b)` followed by
the velocity of `t ↦ (a, b * exp (i t))` is a positive basis of the tangent plane. -/
theorem torusOrientation_toFun (p : Circle × Circle) :
    torusOrientation.toFun p =
      ((((circleFrame p.1).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).prod
        ((circleFrame p.2).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm))).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)))).orientation :=
  _root_.Orientation.prod_basis_orientation (R := ℝ)
    (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) from
      (circleFrame p.1).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm))
    (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) from
      (circleFrame p.2).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm))

/-- The reversed orientation of the torus differs from the standard one. -/
theorem neg_torusOrientation_ne : -torusOrientation ≠ torusOrientation := by
  intro h
  apply (Surface.preserves_torusCover 0).not_neg
  rw [h]
  exact Surface.preserves_torusCover 0

/-- Reversing the orientation of one circle reverses the orientation of the torus. -/
theorem neg_prod_eq : (-circleOrientation).prod circleOrientation = -torusOrientation :=
  Manifold.Orientation.neg_prod circleOrientation circleOrientation

/-- Reversing the orientations of both circles gives the standard orientation of the torus
again. -/
theorem neg_prod_neg_eq : (-circleOrientation).prod (-circleOrientation) = torusOrientation :=
  Manifold.Orientation.neg_prod_neg circleOrientation circleOrientation

/-- The product orientation of the torus does not depend on the orientation chosen on the
circle: for each of the two orientations `o` of the circle, the product of `o` with itself is
the standard orientation of the torus. -/
theorem prod_self_eq (o : Manifold.Orientation (𝓡 1) Circle) : o.prod o = torusOrientation := by
  rcases eq_circleOrientation_or_eq_neg o with rfl | rfl
  · rfl
  · exact Manifold.Orientation.neg_prod_neg circleOrientation circleOrientation

/-- The torus has exactly two orientations: every orientation of it is the standard one or the
reversed one. -/
theorem eq_torusOrientation_or_eq_neg
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    o = torusOrientation ∨ o = -torusOrientation :=
  Manifold.Orientation.eq_or_eq_neg o torusOrientation

/-- Exchanging the two factors reverses the orientation of the torus. -/
theorem reverses_swap :
    torusOrientation.Reverses torusOrientation (Prod.swap : Circle × Circle → Circle × Circle) :=
  reverses_torusOrientation_swap

/-- Exchanging the two factors preserves the orientation of the torus at no point. -/
theorem not_preservesAt_swap (x : Circle × Circle) :
    ¬ torusOrientation.PreservesAt torusOrientation
      (Prod.swap : Circle × Circle → Circle × Circle) x := fun h =>
  h.not_neg (reverses_torusOrientation_swap x)

/-- The twist `(z, w) ↦ (z * w, w)` along the second circle preserves the orientation of the
torus. -/
theorem preserves_twist :
    torusOrientation.Preserves torusOrientation fun p : Circle × Circle => (p.1 * p.2, p.2) := by
  have h := preserves_torusOrientation_linMap (a := 1) (b := 1) (c := 0) (d := 1) (by norm_num)
  have hfun : Torus.linMap 1 1 0 1 = fun p : Circle × Circle => (p.1 * p.2, p.2) := by
    funext p
    simp [Torus.linMap]
  rwa [hfun] at h

/-- The involution `(z, w) ↦ (z⁻¹, w⁻¹)` preserves the orientation of the torus. -/
theorem preserves_inv_inv :
    torusOrientation.Preserves torusOrientation fun p : Circle × Circle => (p.1⁻¹, p.2⁻¹) := by
  have h := preserves_torusOrientation_linMap (a := -1) (b := 0) (c := 0) (d := -1) (by norm_num)
  have hfun : Torus.linMap (-1) 0 0 (-1) = fun p : Circle × Circle => (p.1⁻¹, p.2⁻¹) := by
    funext p
    simp [Torus.linMap]
  rwa [hfun] at h

/-- The reflection `(z, w) ↦ (z⁻¹, w)` reverses the orientation of the torus. -/
theorem reverses_inv_fst :
    torusOrientation.Reverses torusOrientation fun p : Circle × Circle => (p.1⁻¹, p.2) := by
  have h := reverses_torusOrientation_linMap (a := -1) (b := 0) (c := 0) (d := 1) (by norm_num)
  have hfun : Torus.linMap (-1) 0 0 1 = fun p : Circle × Circle => (p.1⁻¹, p.2) := by
    funext p
    simp [Torus.linMap]
  rwa [hfun] at h

/-- The monomial map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of a matrix of determinant `1`
preserves the orientation of the torus. -/
theorem preserves_monomial {a b c d : ℤ} (h : a * d - b * c = 1) :
    torusOrientation.Preserves torusOrientation
      fun p : Circle × Circle => (p.1 ^ a * p.2 ^ b, p.1 ^ c * p.2 ^ d) :=
  preserves_torusOrientation_linMap (a := a) (b := b) (c := c) (d := d) (by rw [h]; norm_num)

/-- The monomial map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of a matrix of determinant `-1`
reverses the orientation of the torus. -/
theorem reverses_monomial {a b c d : ℤ} (h : a * d - b * c = -1) :
    torusOrientation.Reverses torusOrientation
      fun p : Circle × Circle => (p.1 ^ a * p.2 ^ b, p.1 ^ c * p.2 ^ d) :=
  reverses_torusOrientation_linMap (a := a) (b := b) (c := c) (d := d) (by rw [h]; norm_num)

/-- The identification `(z, w) ↦ ((Re z, Im z), (Re w, Im w))` of the torus with the product of
two unit circles of the plane carries the standard orientation of the torus to the product of
the standard orientations of the two spheres `S¹`. -/
theorem exists_preserves_prod_sphereOrientation :
    ∃ F : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ p : Circle × Circle,
        ((F p).1 : EuclideanSpace ℝ (Fin 2)) = !₂[(p.1 : ℂ).re, (p.1 : ℂ).im] ∧
        ((F p).2 : EuclideanSpace ℝ (Fin 2)) = !₂[(p.2 : ℂ).re, (p.2 : ℂ).im]) ∧
      torusOrientation.Preserves
        ((Manifold.sphereOrientation 1).prod (Manifold.sphereOrientation 1)) F :=
  ⟨Prod.map Manifold.circlePoint Manifold.circlePoint, fun _ => ⟨rfl, rfl⟩,
    Surface.preserves_prodMap_circlePoint⟩

/-- An orientation of the torus is the standard one exactly when the identification
`(z, w) ↦ ((Re z, Im z), (Re w, Im w))` carries it to the product of the standard orientations
of the two spheres `S¹`. -/
theorem preserves_prod_sphereOrientation_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (F : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hF : ∀ p : Circle × Circle,
      ((F p).1 : EuclideanSpace ℝ (Fin 2)) = !₂[(p.1 : ℂ).re, (p.1 : ℂ).im] ∧
      ((F p).2 : EuclideanSpace ℝ (Fin 2)) = !₂[(p.2 : ℂ).re, (p.2 : ℂ).im]) :
    o.Preserves ((Manifold.sphereOrientation 1).prod (Manifold.sphereOrientation 1)) F ↔
      o = torusOrientation := by
  have hFe : F = Prod.map Manifold.circlePoint Manifold.circlePoint := funext fun p =>
    Prod.ext (Subtype.ext (hF p).1) (Subtype.ext (hF p).2)
  rw [hFe]
  refine ⟨fun h => ?_, fun h => h ▸ Surface.preserves_prodMap_circlePoint⟩
  rcases eq_torusOrientation_or_eq_neg o with rfl | rfl
  · rfl
  · exact absurd (Surface.preserves_prodMap_circlePoint 1).neg_neg (h 1).not_neg

end Surface.TorusSanity
