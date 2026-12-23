/-
Oriented planes of hyperbolic 3-space and the reflections in them.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# Oriented planes of hyperbolic 3-space

The planes of the upper half-space are its vertical half-planes and the hemispheres with centre on
the boundary `ℂ`.  The equation of such a plane has a real coefficient at `|z|² + t²`, a complex one
at `z` and a real constant term, which are unique up to a common real factor.  With the right
absolute value they are determined up to sign, and the sign tells the two sides of the plane apart.

## Main definitions

* `Published3.Hyperbolic.OrientedPlane`: a plane with a positive and a negative side.
* `Published3.Hyperbolic.OrientedPlane.side`: the hyperbolic sine of the signed distance to it.
* `Published3.Hyperbolic.OrientedPlane.reflection`: the reflection in a plane.
* `Published3.Hyperbolic.OrientedPlane.reflectionMatrix`: its matrix.
* `Published3.Hyperbolic.OrientedPlane.reflect`: the mirror image of another oriented plane.
-/

noncomputable section

open Complex ComplexConjugate Matrix

namespace Published3.Hyperbolic

/-- An **oriented plane** of hyperbolic 3-space in the upper half-space model, given by the
coefficients of its equation `a (|z|² + t²) + 2 Re (conj b * z) + d = 0`, normalised by
`|b|² - a d = 1`.  For `a ≠ 0` the plane is the hemisphere with centre `-b / a` and radius
`1 / |a|`, for `a = 0` it is the vertical plane over the line `2 Re (conj b * z) + d = 0`.  On its
positive side the left side of the equation is positive.

See more: purcell-hyperbolic-knot-theory p.49
Convention: the orientation is the choice of a positive side. The coefficients with all signs changed give the same plane with the other orientation. -/
@[ext]
structure OrientedPlane where
  /-- The coefficient of `|z|² + t²`. -/
  a : ℝ
  /-- Half the coefficient of `z`. -/
  b : ℂ
  /-- The constant term. -/
  d : ℝ
  /-- The coefficients are normalised. -/
  normSq_sub_mul : normSq b - a * d = 1

namespace OrientedPlane

variable (u v : OrientedPlane)

/-- The **hyperbolic sine of the signed distance** of a point to the oriented plane `u`: it is zero
on the plane and positive on the positive side of it.  In the hyperboloid model it is the Lorentzian
product of the point with the unit normal vector of the plane.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: DeBlois, Trigonometry of partially truncated hyperbolic triangles and tetrahedra,
arXiv:2403.04494, Lemma 1.6 -/
def side (p : Hyperbolic.UpperHalfSpace) : ℝ :=
  (u.a * (normSq p.z + p.t ^ 2) + 2 * (conj u.b * p.z).re + u.d) / (2 * p.t)

/-- The **matrix of the reflection** in the plane `u`: the inversion of `ℂ ∪ {∞}` in the circle or
line at infinity of the plane is complex conjugation followed by the Möbius transformation of this
matrix, `z ↦ (-b (conj z) - d) / (a (conj z) + conj b)`.

Original citation: Fenchel, Elementary Geometry in Hyperbolic Space.
See more: Tillmann, Geometry & Groups, lecture 1; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592
Convention: the matrix has determinant one; its negative belongs to the plane with the other orientation. -/
def reflectionMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![-I * u.b, -I * u.d; I * u.a, I * conj u.b], by
    have h : u.b * conj u.b = ((1 + u.a * u.d : ℝ) : ℂ) := by
      rw [mul_conj, ← u.normSq_sub_mul, sub_add_cancel]
    rw [det_fin_two_of]
    push_cast at h
    linear_combination -(I ^ 2) * h - I_sq⟩

/-- The **reflection** of hyperbolic 3-space in the plane `u`: the isometry `(z, t) ↦ (conj z, t)`
followed by the isometry of the matrix of the reflection.

See more: standard notion (reflection in a plane of hyperbolic 3-space) -/
def reflection : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
  Hyperbolic.moebius u.reflectionMatrix * _root_.Hyperbolic.reflection

/-- The Lorentzian product of the unit normal vectors of two oriented planes. -/
def lorentzProduct : ℝ :=
  (conj u.b * v.b).re - (u.a * v.d + v.a * u.d) / 2

/-- The **mirror image** of the oriented plane `v` under the reflection in the plane `u`: the unit
normal vector `n` of `v` goes to `n - 2 ⟨m, n⟩ m`, where `m` is that of `u` and `⟨m, n⟩` their
Lorentzian product.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Bogachev, Kolpakov, Thin hyperbolic reflection groups, arXiv:2112.14642, Section 1.2 -/
def reflect : OrientedPlane where
  a := v.a - 2 * u.lorentzProduct v * u.a
  b := v.b - (2 * u.lorentzProduct v : ℝ) * u.b
  d := v.d - 2 * u.lorentzProduct v * u.d
  normSq_sub_mul := by
    have hu := u.normSq_sub_mul
    have hv := v.normSq_sub_mul
    have h : u.lorentzProduct v =
        (u.b.re * v.b.re + u.b.im * v.b.im) - (u.a * v.d + v.a * u.d) / 2 := by
      simp [lorentzProduct]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im] at hu hv ⊢
    linear_combination hv + 4 * u.lorentzProduct v ^ 2 * hu + 4 * u.lorentzProduct v * h

end OrientedPlane

end Published3.Hyperbolic
