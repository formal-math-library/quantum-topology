import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Models.DiagramLiftIsotopy

/-!
# Tests for the height, the horizontal coordinate and Morse knots

* The dictionary `ℝ³ = ℂ × ℝ`: a point of a knot is `(Re z, Im z, t)` with `z` its horizontal
  coordinate and `t` its height; the height is smooth and `2π`-periodic in the angle.
* Values: on the plane circle `z = e^{iθ}` and `t = 0`; on the trefoil `z = (2 + cos 3θ) e^{2iθ}`
  and `t = sin 3θ`; on the circle of the plane `x₁ = 0`, `z = cos θ` and `t = sin θ`.
* Morse knots: the trefoil and the circle of the plane `x₁ = 0` are Morse knots; the plane
  circle is not, and neither is the circle `(cos θ, sin θ, sin³ θ)` (`Knot.cubicCircle`), on
  which the height is not constant and has a degenerate critical point.  The plane circle and the circle of the plane
  `x₁ = 0` have the same knot type, so being a Morse knot is a property of the knot and not of its
  type; every knot is isotopic to a Morse knot.  A Morse knot has finitely many critical points.
* The same notions for knots given as periodic curves (`Knot.Link.height`, `Knot.Link.IsMorse`)
  agree with these.
* Handedness of `z = x₀ + i x₁`: the projection of the trefoil to the `z`-plane has exactly
  three crossings in a period, and each of them is negative.
-/

noncomputable section

open Set Real

namespace ParametrizedKnot

open scoped ContDiff Manifold

/-! ### The dictionary `ℝ³ = ℂ × ℝ` -/

/-- A point of a knot has the coordinates `(Re z, Im z, t)`, where `z` is its horizontal
coordinate and `t` its height. -/
theorem apply_exp_eq_of_horizontal_of_height (f : ParametrizedKnot) (θ : ℝ) :
    f (Circle.exp θ) = !₂[(f.horizontal θ).re, (f.horizontal θ).im, f.height θ] := by
  ext i
  fin_cases i <;> rfl

/-- The height is the third coordinate, and the horizontal coordinate is the first coordinate
plus `i` times the second: on the point `(a, b, c)` they are `c` and `a + i b`. -/
theorem height_horizontal_of_apply_eq (f : ParametrizedKnot) (θ a b c : ℝ)
    (h : f (Circle.exp θ) = !₂[a, b, c]) :
    f.height θ = c ∧ f.horizontal θ = (a : ℂ) + (b : ℂ) * Complex.I := by
  refine ⟨?_, ?_⟩
  · show f (Circle.exp θ) 2 = c
    rw [h]
    rfl
  · apply Complex.ext
    · show f (Circle.exp θ) 0 = _
      rw [h]
      simp
    · show f (Circle.exp θ) 1 = _
      rw [h]
      simp

/-- The height of a knot is a smooth function of the angle. -/
theorem contDiff_height_angle (f : ParametrizedKnot) : ContDiff ℝ ∞ f.height :=
  (contDiff_euclidean.1 f.contDiff') 2

/-- The height of a knot is `2π`-periodic in the angle. -/
theorem height_add_two_pi (f : ParametrizedKnot) (θ : ℝ) : f.height (θ + 2 * π) = f.height θ := by
  show f (Circle.exp (θ + 2 * π)) 2 = f (Circle.exp θ) 2
  rw [Circle.periodic_exp θ]

/-! ### Values -/

/-- Value. On the plane circle the height is `0`. -/
theorem height_standardCircle : standardCircle.height = fun _ => 0 :=
  funext fun _ => rfl

/-- Value. On the plane circle the horizontal coordinate at the angle `θ` is `e^{iθ}`. -/
theorem horizontal_standardCircle (θ : ℝ) :
    standardCircle.horizontal θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext
  · show ((Circle.exp θ : Circle) : ℂ).re = _
    rw [Circle.coe_exp]
  · show ((Circle.exp θ : Circle) : ℂ).im = _
    rw [Circle.coe_exp]

/-- Value. On the plane circle the horizontal coordinate at the angle `π / 2` is `i`, not `-i`:
the plane `ℂ` is read as `x₀ + i x₁`. -/
theorem horizontal_standardCircle_pi_div_two :
    standardCircle.horizontal (π / 2) = Complex.I := by
  rw [horizontal_standardCircle]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- Value. On the trefoil the height at the angle `θ` is `sin 3θ`. -/
theorem height_trefoil : trefoil.height = fun θ => sin (3 * θ) := funext fun θ => by
  show ((Circle.exp θ ^ 3 : Circle) : ℂ).im = sin (3 * θ)
  rw [← Circle.exp_nsmul, Circle.coe_exp]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Complex.exp_ofReal_mul_I_im]

/-- Value. On the trefoil the horizontal coordinate at the angle `θ` is
`(2 + cos 3θ) e^{2iθ}`: it turns twice counterclockwise about the axis of heights. -/
theorem horizontal_trefoil_eq_mul_exp (θ : ℝ) :
    trefoil.horizontal θ =
      ((2 + cos (3 * θ) : ℝ) : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I) := by
  have h3 : ((Circle.exp θ ^ 3 : Circle) : ℂ) = Complex.exp ((3 * θ : ℝ) * Complex.I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : ((Circle.exp θ ^ 2 : Circle) : ℂ) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  apply Complex.ext
  · show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).re = _
    rw [h3, h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).im = _
    rw [h3, h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Value. On the circle of the plane `x₁ = 0` the height at the angle `θ` is `sin θ` and the
horizontal coordinate is `cos θ`. -/
theorem height_horizontal_xzCircle (θ : ℝ) :
    DiagramLiftIsotopy.xzCircle.height θ = sin θ ∧
      DiagramLiftIsotopy.xzCircle.horizontal θ = (cos θ : ℂ) := by
  have h := height_horizontal_of_apply_eq DiagramLiftIsotopy.xzCircle θ (cos θ) 0 (sin θ) (by
    rw [DiagramLiftIsotopy.xzCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im])
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp

/-! ### Morse knots -/

/-- The plane circle, which lies in a horizontal plane, is not a Morse knot: every point is a
degenerate critical point of the height. -/
theorem not_isMorse_standardCircle : ¬ standardCircle.IsMorse := fun h =>
  h 0 (by simp [height_standardCircle]) (by simp [height_standardCircle])

/-- The trefoil, of height `sin 3θ`, is a Morse knot. -/
theorem isMorse_trefoil : trefoil.IsMorse := by
  have h1 : ∀ θ, HasDerivAt trefoil.height (3 * cos (3 * θ)) θ := fun θ => by
    rw [height_trefoil]
    convert ((hasDerivAt_id' (x := θ)).const_mul 3).sin using 1; ring
  have h2 : deriv trefoil.height = fun θ => 3 * cos (3 * θ) := funext fun θ => (h1 θ).deriv
  intro θ hθ
  rw [h2] at hθ ⊢
  dsimp only at hθ
  have h3 : HasDerivAt (fun θ => 3 * cos (3 * θ)) (3 * (-sin (3 * θ) * (3 * 1))) θ :=
    (((hasDerivAt_id' (x := θ)).const_mul 3).cos).const_mul 3
  rw [h3.deriv]
  intro h
  have hs := sin_sq_add_cos_sq (3 * θ)
  have hc : cos (3 * θ) = 0 := by linarith
  have hs0 : sin (3 * θ) = 0 := by linarith
  rw [hc, hs0] at hs; norm_num at hs

/-- The trefoil has a critical point of the height at the angle `π / 6`, where the second
derivative of the height is `-9`: Morse knots do have critical points, and at them only the
second derivative is asked not to vanish. -/
theorem deriv_height_trefoil_pi_div_six :
    deriv trefoil.height (π / 6) = 0 ∧ deriv (deriv trefoil.height) (π / 6) = -9 := by
  have h1 : ∀ θ, HasDerivAt trefoil.height (3 * cos (3 * θ)) θ := fun θ => by
    rw [height_trefoil]
    convert ((hasDerivAt_id' (x := θ)).const_mul 3).sin using 1; ring
  have h2 : deriv trefoil.height = fun θ => 3 * cos (3 * θ) := funext fun θ => (h1 θ).deriv
  have h3 : ∀ θ, HasDerivAt (fun θ => 3 * cos (3 * θ)) (3 * (-sin (3 * θ) * (3 * 1))) θ :=
    fun θ => (((hasDerivAt_id' (x := θ)).const_mul 3).cos).const_mul 3
  have e : 3 * (π / 6) = π / 2 := by ring
  rw [h2, (h3 _).deriv]
  dsimp only
  rw [e, cos_pi_div_two, sin_pi_div_two]
  constructor <;> norm_num

/-- The second derivative of the height of the trefoil vanishes at the angle `0`, which is not a
critical point: on a Morse knot the second derivative may vanish away from the critical
points. -/
theorem deriv_deriv_height_trefoil_zero :
    deriv trefoil.height 0 = 3 ∧ deriv (deriv trefoil.height) 0 = 0 := by
  have h1 : ∀ θ, HasDerivAt trefoil.height (3 * cos (3 * θ)) θ := fun θ => by
    rw [height_trefoil]
    convert ((hasDerivAt_id' (x := θ)).const_mul 3).sin using 1; ring
  have h2 : deriv trefoil.height = fun θ => 3 * cos (3 * θ) := funext fun θ => (h1 θ).deriv
  have h3 : ∀ θ, HasDerivAt (fun θ => 3 * cos (3 * θ)) (3 * (-sin (3 * θ) * (3 * 1))) θ :=
    fun θ => (((hasDerivAt_id' (x := θ)).const_mul 3).cos).const_mul 3
  rw [h2, (h3 _).deriv]
  dsimp only
  rw [mul_zero, cos_zero, sin_zero]
  constructor <;> norm_num

/-- The circle of the plane `x₁ = 0`, of height `sin θ`, is a Morse knot. -/
theorem isMorse_xzCircle : DiagramLiftIsotopy.xzCircle.IsMorse := by
  have e : DiagramLiftIsotopy.xzCircle.height = sin :=
    funext fun θ => (height_horizontal_xzCircle θ).1
  intro θ hθ
  rw [e] at hθ ⊢
  rw [Real.deriv_sin] at hθ ⊢
  rw [Real.deriv_cos]
  intro h
  have hs := sin_sq_add_cos_sq θ
  rw [hθ, neg_eq_zero.1 h] at hs
  norm_num at hs

/-- Being a Morse knot is not a property of the knot type: the circle of the plane `x₁ = 0` is a
Morse knot, the plane circle is not, and the two have the same knot type. -/
theorem isMorse_not_isMorse_of_knotType_eq :
    DiagramLiftIsotopy.xzCircle.IsMorse ∧ ¬ standardCircle.IsMorse ∧
      KnotType.mk DiagramLiftIsotopy.xzCircle = KnotType.mk standardCircle :=
  ⟨isMorse_xzCircle, not_isMorse_standardCircle, DiagramLiftIsotopy.mk_xzCircle⟩

/-! ### The same notions for periodic curves -/

/-- The height of a knot is the height of its periodic curve `θ ↦ f (e^{iθ})`. -/
theorem height_eq_height_toLink (f : ParametrizedKnot) : f.height = f.toLink.height 0 := rfl

/-- A knot is a Morse knot exactly when its periodic curve is a Morse link. -/
theorem isMorse_iff_isMorse_toLink (f : ParametrizedKnot) : f.IsMorse ↔ f.toLink.IsMorse :=
  ⟨fun h _ t => h t, fun h t => h 0 t⟩

/-- The height of the map of the circle of a periodic curve is the height of the curve. -/
theorem height_toParametrizedKnot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toParametrizedKnot.height = K.height 0 := funext fun θ => by
  show K.toParametrizedKnot (Circle.exp θ) 2 = K 0 θ 2
  rw [Knot.Link.toParametrizedKnot_exp]

/-- The map of the circle of a periodic curve is a Morse knot exactly when the curve is a Morse
link. -/
theorem isMorse_toParametrizedKnot_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toParametrizedKnot.IsMorse ↔ K.IsMorse := by
  rw [isMorse_iff_isMorse_toLink, Knot.Link.toParametrizedKnot_toLink]

/-- The circle `(cos θ, sin θ, sin³ θ)` is not a Morse knot, although its height `sin³ θ` is not
constant and has isolated critical points: at the angle `0` both the first and the second
derivative of the height vanish, a degenerate critical point. -/
theorem not_isMorse_toParametrizedKnot_cubicCircle :
    Knot.cubicCircle.toParametrizedKnot.height = (fun θ => sin θ ^ 3) ∧
      ¬ Knot.cubicCircle.toParametrizedKnot.IsMorse := by
  have e : Knot.cubicCircle.toParametrizedKnot.height = fun θ => sin θ ^ 3 :=
    height_toParametrizedKnot Knot.cubicCircle
  refine ⟨e, fun h => ?_⟩
  have h0 := h 0
  rw [e, Knot.deriv_deriv_sin_cube, Knot.deriv_sin_cube] at h0
  simp at h0

/-- Every knot is isotopic to a Morse knot. -/
theorem exists_isotopic_isMorse (f : ParametrizedKnot) : ∃ g, f.Isotopic g ∧ g.IsMorse := by
  obtain ⟨L, hL, hM⟩ := f.toLink.exists_isotopic_isMorse
  refine ⟨L.toParametrizedKnot, ?_, ?_⟩
  · rw [← toLink_isotopicB_iff, Knot.Link.toParametrizedKnot_toLink]
    exact hL
  · rw [isMorse_iff_isMorse_toLink, Knot.Link.toParametrizedKnot_toLink]
    exact hM

/-- Every knot type is the type of a Morse knot. -/
theorem exists_isMorse_mk_eq (K : KnotType) :
    ∃ g : ParametrizedKnot, g.IsMorse ∧ KnotType.mk g = K := by
  obtain ⟨f, rfl⟩ := KnotType.mk_surjective K
  obtain ⟨g, hg, hM⟩ := exists_isotopic_isMorse f
  exact ⟨g, hM, (KnotType.mk_eq_mk_iff.2 hg).symm⟩

/-- On a Morse knot the height has finitely many critical angles in a period. -/
theorem finite_critical_of_isMorse {f : ParametrizedKnot} (hf : f.IsMorse) :
    {θ ∈ Icc 0 (2 * π) | deriv f.height θ = 0}.Finite :=
  ((isMorse_iff_isMorse_toLink f).1 hf).finite_critical 0

/-! ### The handedness of `z = x₀ + i x₁`: the crossings of the trefoil -/

section Handedness

open Complex

/-- The horizontal coordinate of the trefoil in real and imaginary parts:
`z(θ) = (2 + cos 3θ) cos 2θ + i (2 + cos 3θ) sin 2θ`. -/
theorem horizontal_trefoil_re_im (θ : ℝ) :
    trefoil.horizontal θ =
      (((2 + Real.cos (3 * θ)) * Real.cos (2 * θ) : ℝ) : ℂ) +
        (((2 + Real.cos (3 * θ)) * Real.sin (2 * θ) : ℝ) : ℂ) * I := by
  have h3 : ((Circle.exp θ ^ 3 : Circle) : ℂ) = Complex.exp ((3 * θ : ℝ) * I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : ((Circle.exp θ ^ 2 : Circle) : ℂ) = Complex.exp ((2 * θ : ℝ) * I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  have e0 : trefoil (Circle.exp θ) 0 = (2 + Real.cos (3 * θ)) * Real.cos (2 * θ) := by
    show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).re = _
    rw [h3, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have e1 : trefoil (Circle.exp θ) 1 = (2 + Real.cos (3 * θ)) * Real.sin (2 * θ) := by
    show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).im = _
    rw [h3, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  apply Complex.ext
  · simp only [horizontal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, e0]
    ring
  · simp only [horizontal, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, e1]
    ring

/-- The velocity of the trefoil's horizontal coordinate `z(θ)`:
`ż = (-3 sin 3θ cos 2θ - 2 (2 + cos 3θ) sin 2θ) + i (-3 sin 3θ sin 2θ + 2 (2 + cos 3θ) cos 2θ)`. -/
theorem hasDerivAt_horizontal_trefoil_re_im (θ : ℝ) :
    HasDerivAt trefoil.horizontal
      (((-3 * Real.sin (3 * θ) * Real.cos (2 * θ) -
          2 * (2 + Real.cos (3 * θ)) * Real.sin (2 * θ) : ℝ) : ℂ) +
        ((-3 * Real.sin (3 * θ) * Real.sin (2 * θ) +
          2 * (2 + Real.cos (3 * θ)) * Real.cos (2 * θ) : ℝ) : ℂ) * I) θ := by
  have hf : trefoil.horizontal = fun x =>
      (((2 + Real.cos (3 * x)) * Real.cos (2 * x) : ℝ) : ℂ) +
        (((2 + Real.cos (3 * x)) * Real.sin (2 * x) : ℝ) : ℂ) * I :=
    funext horizontal_trefoil_re_im
  rw [hf]
  have l3 : HasDerivAt (fun x : ℝ => 3 * x) (3 * 1) θ := (hasDerivAt_id' (x := θ)).const_mul 3
  have l2 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) θ := (hasDerivAt_id' (x := θ)).const_mul 2
  have r : HasDerivAt (fun x : ℝ => 2 + Real.cos (3 * x)) (-Real.sin (3 * θ) * (3 * 1)) θ :=
    l3.cos.const_add 2
  have hX : HasDerivAt (fun x : ℝ => (2 + Real.cos (3 * x)) * Real.cos (2 * x))
      (-3 * Real.sin (3 * θ) * Real.cos (2 * θ) -
        2 * (2 + Real.cos (3 * θ)) * Real.sin (2 * θ)) θ :=
    (r.mul l2.cos).congr_deriv (by ring)
  have hY : HasDerivAt (fun x : ℝ => (2 + Real.cos (3 * x)) * Real.sin (2 * x))
      (-3 * Real.sin (3 * θ) * Real.sin (2 * θ) +
        2 * (2 + Real.cos (3 * θ)) * Real.cos (2 * θ)) θ :=
    (r.mul l2.sin).congr_deriv (by ring)
  exact hX.ofReal_comp.add (hY.ofReal_comp.mul_const I)

/-- Every crossing of the trefoil's projection to the `z`-plane is negative. At a parameter `θ`
with `cos 3θ = 0` the points `θ` and `θ + π` lie over one point of the `z`-plane at different
heights, and the sign of the crossing, `Im (conj ż_over * ż_under)`, is negative; the statement
is written without choosing which strand is over: the product of the height difference
`t(θ) - t(θ + π)` with `Im (conj ż(θ) * ż(θ + π))` is `-48`. -/
theorem horizontal_trefoil_crossing_sign (θ : ℝ) (h : Real.cos (3 * θ) = 0) :
    trefoil.horizontal θ = trefoil.horizontal (θ + π) ∧
      trefoil.height θ ≠ trefoil.height (θ + π) ∧
      (trefoil.height θ - trefoil.height (θ + π)) *
        (starRingEnd ℂ (deriv trefoil.horizontal θ) * deriv trefoil.horizontal (θ + π)).im =
          -48 := by
  have s3 : Real.sin (3 * (θ + π)) = -Real.sin (3 * θ) := by
    rw [show 3 * (θ + π) = 3 * θ + π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_add_pi]
  have c3 : Real.cos (3 * (θ + π)) = -Real.cos (3 * θ) := by
    rw [show 3 * (θ + π) = 3 * θ + π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_pi]
  have s2 : Real.sin (2 * (θ + π)) = Real.sin (2 * θ) := by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, Real.sin_add_two_pi]
  have c2 : Real.cos (2 * (θ + π)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, Real.cos_add_two_pi]
  have p3 : Real.sin (3 * θ) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (3 * θ)
    rw [h] at this
    linarith
  have p2 := Real.sin_sq_add_cos_sq (2 * θ)
  refine ⟨?_, ?_, ?_⟩
  · rw [horizontal_trefoil_re_im, horizontal_trefoil_re_im, c3, c2, s2, h, neg_zero]
  · rw [height_trefoil]
    show Real.sin (3 * θ) ≠ Real.sin (3 * (θ + π))
    rw [s3]
    intro he
    have : Real.sin (3 * θ) = 0 := by linarith
    rw [this] at p3
    norm_num at p3
  · rw [(hasDerivAt_horizontal_trefoil_re_im θ).deriv,
      (hasDerivAt_horizontal_trefoil_re_im (θ + π)).deriv, height_trefoil]
    simp only [s3, c3, s2, c2, h, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (-48 * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2)) * p3 + (-48) * p2

/-- The crossings of the trefoil's projection to the `z`-plane are exactly those of
`horizontal_trefoil_crossing_sign`: two parameters with the same horizontal coordinate are
either the same point of the circle or differ by `π` modulo `2π` with `cos 3θ = 0`. So one
period holds three crossings, at the pairs `(π/6, 7π/6)`, `(π/2, 3π/2)`, `(5π/6, 11π/6)`. -/
theorem horizontal_trefoil_eq_imp (θ₁ θ₂ : ℝ)
    (he : trefoil.horizontal θ₁ = trefoil.horizontal θ₂) :
    (∃ n : ℤ, θ₂ = θ₁ + n * (2 * π)) ∨
      (Real.cos (3 * θ₁) = 0 ∧ ∃ n : ℤ, θ₂ = θ₁ + π + n * (2 * π)) := by
  have polar : ∀ θ : ℝ, trefoil.horizontal θ =
      ((2 + Real.cos (3 * θ) : ℝ) : ℂ) * Complex.exp ((2 * θ : ℝ) * I) := fun θ => by
    rw [horizontal_trefoil_re_im, Complex.exp_mul_I]
    push_cast
    ring
  have pos : ∀ θ : ℝ, 0 < 2 + Real.cos (3 * θ) := fun θ => by
    linarith [Real.neg_one_le_cos (3 * θ)]
  have nrm : ∀ θ : ℝ, ‖trefoil.horizontal θ‖ = 2 + Real.cos (3 * θ) := fun θ => by
    rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pos θ).le]
  have hc : Real.cos (3 * θ₁) = Real.cos (3 * θ₂) := by
    have := congrArg norm he
    rw [nrm, nrm] at this
    linarith
  have hx : Complex.exp ((2 * θ₂ : ℝ) * I) = Complex.exp ((2 * θ₁ : ℝ) * I) := by
    rw [polar, polar, hc] at he
    have hne : ((2 + Real.cos (3 * θ₂) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pos θ₂).ne'
    exact (mul_left_cancel₀ hne he).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx
  have hθ : θ₂ = θ₁ + n * π := by
    have h' : ((2 * θ₂ : ℝ) : ℂ) * I = ((2 * θ₁ + n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    have := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h')
    linarith
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left
    exact ⟨m, by rw [hθ]; push_cast; ring⟩
  · right
    refine ⟨?_, m, by rw [hθ]; push_cast; ring⟩
    have h3 : 3 * θ₂ = 3 * θ₁ + π + ((3 * m + 1 : ℤ) : ℝ) * (2 * π) := by
      rw [hθ]; push_cast; ring
    rw [h3, Real.cos_add_int_mul_two_pi, Real.cos_add_pi] at hc
    linarith

end Handedness

end ParametrizedKnot
