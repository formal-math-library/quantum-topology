/-
Hyperelliptic Riemann surfaces in affine coordinates.
-/
import Canon.Published2.Hyperelliptic.Curve
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Hyperelliptic Riemann surfaces in affine coordinates

Two pairs of functions describe a hyperelliptic Riemann surface: `x` and `y` on an open set `U`,
with `y ^ 2 = p(x)`, and `u` and `v` on an open set `V`, with `v ^ 2 = q(u)`.

## Main definitions

* `Published2.Hyperelliptic.IsAffinePiece f U x y`: the open set `U` is the nonsingular affine curve
  `f(x, y) = 0`.
* `Published2.Hyperelliptic.IsModel E U V x y u v`: the description of a hyperelliptic surface.
-/

open Polynomial Set Manifold

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- The functions `x` and `y` make the open subset `U` of a Riemann surface the **Riemann surface of
the nonsingular affine plane curve** `f(X, Y) = 0`: the polynomial `f` and its two partial
derivatives have no common zero, the functions are holomorphic on `U`, and `(x, y)` is a bijection
from `U` to the set of points of the curve.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.8.
See more: Teleman, Riemann Surfaces (Lent 2003 lecture notes), Definitions 2.3, 2.4, Theorem 2.5
Convention: the inverse of a holomorphic bijection to the curve is holomorphic, so this is not asked for; the values of `x` and `y` off `U` do not matter. -/
structure IsAffinePiece [RiemannSurface S] (f : MvPolynomial (Fin 2) ℂ) (U : Set S) (x y : S → ℂ) :
    Prop where
  /-- The curve is nonsingular. -/
  nonsingular (w : Fin 2 → ℂ) : f.eval w = 0 → ∃ i, (f.pderiv i).eval w ≠ 0
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The first coordinate is holomorphic. -/
  mdifferentiableOn_x : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) x U
  /-- So is the second one. -/
  mdifferentiableOn_y : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) y U
  /-- They map the set bijectively to the curve. -/
  bijOn_curve : BijOn (fun z => ![x z, y z]) U {w | f.eval w = 0}

/-- The polynomial `Y ^ 2 - p(X)`. -/
noncomputable def curvePolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  .X 1 ^ 2 - aeval (.X 0) p

/-- The Riemann surface `S` is the hyperelliptic curve of genus `g` with the equation
`y ^ 2 = p(x)`, described by affine coordinates: it is the union of open sets `U` and `V`, which
`(x, y)` and `(u, v)` identify with the affine curves `y ^ 2 = p(x)` and `v ^ 2 = q(u)`, where
`q(u) = u ^ (2 g + 2) p(1 / u)`; a point of `U` lies in `V` if and only if `x ≠ 0`, and then
`u = 1 / x` and `v = y u ^ (g + 1)`.

See more: Agostini, Sinn, Riemann Surfaces and Algebraic Curves, WiSe 2020/21, exercise sheet 2,
Exercise 2.2; Teleman, Riemann Surfaces; Looijenga, Riemann Surfaces -/
structure IsModel [RiemannSurface S] (E : Equation g) (U V : Set S) (x y u v : S → ℂ) : Prop where
  /-- The coordinates `(x, y)` identify `U` with the affine curve. -/
  affine : IsAffinePiece (curvePolynomial E.1) U x y
  /-- The coordinates `(u, v)` identify `V` with the affine curve at infinity. -/
  infinity : IsAffinePiece (curvePolynomial E.atInfinity.1) V u v
  /-- The two sets cover the surface. -/
  union_eq : U ∪ V = univ
  /-- They meet where `x ≠ 0`. -/
  mem_iff : ∀ z ∈ U, z ∈ V ↔ x z ≠ 0
  /-- There `u = 1 / x` and `v = y u ^ (g + 1)`. -/
  eq_change : ∀ z ∈ U ∩ V, u z = (x z)⁻¹ ∧ v z = y z * u z ^ (g + 1)

end Published2.Hyperelliptic
