/-
The Puiseux roots of a plane curve.
-/
import Canon.Published2.PlaneGerm.Regular
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Puiseux roots

By the theorem of Newton and Puiseux the equation `f(x, y) = 0` of a plane curve without multiple
components can be solved for `y` near the origin: the solutions are power series in a root `t` of
`x`, that is, analytic functions of `t` with `x = t ^ N`. When `t` is multiplied by a root of unity
`x` is the same, so that the solutions are permuted.

## Main definitions

* `Published2.Puiseux.RootSystem m`: a system of `m` Puiseux roots.
* `Published2.Puiseux.RootSystem.point`: the point of the curve on a root.
* `Published2.Puiseux.RootSystem.Parametrizes`: the roots parametrise the zeros of a function.
* `Published2.Puiseux.RootSystem.IsRootsOf`: the roots are those of a convergent power series.
-/

open Filter Topology

namespace Published2.Puiseux

/-- A **system of** `m` **Puiseux roots** over a neighbourhood of the origin of the `x`-line:
functions `y = φ i (t)`, analytic near the origin of the `t`-line, where `x = t ^ N`.

* Different roots have different values at every small `t ≠ 0`.
* Going once round the origin of the `x`-line permutes the roots: for a permutation `σ`, the
  monodromy, `φ i (ζ t) = φ (σ i) (t)` for small `t`, where `ζ = exp (2 π i / N)`.

See more: maulik-stable-pairs-homfly p.18
Original citation: Wall, Singular Points of Plane Curves.
See more: standard notion (García Barroso, González Pérez, Popescu-Pampu, The combinatorics of plane curve
singularities. How Newton polygons blossom into lotuses, arXiv:1909.06974, Theorem 2.20, Puiseux'
theorem)
Convention: all roots are written in one parameter `t`, for a common denominator `N` of the exponents, which need not be the least one. A root is a function of `t`, of which only the values near the origin matter. Its value at the origin need not be zero. -/
structure RootSystem (m : ℕ) where
  /-- The common denominator `N` of the exponents. -/
  denominator : ℕ
  /-- The denominator is positive. -/
  denominator_pos : 0 < denominator
  /-- The roots as functions of `t`, where `x = t ^ N`. -/
  root : Fin m → ℂ → ℂ
  /-- The roots are analytic at the origin. -/
  analyticAt_root (i : Fin m) : AnalyticAt ℂ (root i) 0
  /-- Two roots are different away from the origin. -/
  eventually_ne {i j : Fin m} : i ≠ j → ∀ᶠ t in 𝓝[≠] 0, root i t ≠ root j t
  /-- The permutation of the roots on going once round the origin of the `x`-line. -/
  monodromy : Equiv.Perm (Fin m)
  /-- The monodromy is the effect on the roots of the `N`-th root of unity `exp (2 π i / N)`. -/
  root_monodromy (i : Fin m) : ∀ᶠ t in 𝓝 0,
    root i (Complex.exp (2 * Real.pi / denominator * Complex.I) * t) = root (monodromy i) t

namespace RootSystem

variable {m : ℕ} (S : RootSystem m)

/-- The **point** `(t ^ N, φ i (t))` of the plane on the `i`-th root, which parametrises the branch
of the curve to which the root belongs.

Original citation: Wall, Singular Points of Plane Curves.
See more: standard notion (García Barroso, González Pérez, Popescu-Pampu, The combinatorics of plane curve
singularities. How Newton polygons blossom into lotuses, arXiv:1909.06974, Section 2.3, equation
(2), parametrisation of a branch)
Convention: `N` is the denominator of the system. When it is a multiple of the least denominator of the root, the branch is covered several times. -/
def point (i : Fin m) (t : ℂ) : ℂ × ℂ := (t ^ S.denominator, S.root i t)

/-- The system **parametrises** the curve `F = 0` near the origin: the zeros of `F` near the origin
are the points on the roots.

See more: standard notion (García Barroso, González Pérez, Popescu-Pampu, The combinatorics of plane curve
singularities. How Newton polygons blossom into lotuses, arXiv:1909.06974, Theorem 2.20, Remark
2.21, Puiseux' theorem; Rudolph, Some knot theory of complex plane curves, arXiv:math/0106058, §4)
Convention: a point near the origin has a small parameter `t`, since `x = t ^ N`, so that no bound on `t` is needed. A root with a nonzero value at the origin has no point near the origin. -/
def Parametrizes (F : ℂ × ℂ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 0, F p = 0 ↔ ∃ i t, S.point i t = p

/-- The system consists of **the roots of the convergent power series** `f(x, y)`: the series is
regular in `y`, its order is the number of roots, every root starts at the origin, and `f` vanishes
on it.

See more: standard notion (García Barroso, González Pérez, Popescu-Pampu, The combinatorics of plane curve
singularities. How Newton polygons blossom into lotuses, arXiv:1909.06974, Theorem 2.20, Remark
2.21, Puiseux' theorem; Rudolph, Some knot theory of complex plane curves, arXiv:math/0106058, §4)
Convention: the number of roots is the degree of the Weierstrass polynomial of `f`, which therefore has no others, and `f` has no multiple factor. -/
structure IsRootsOf (f : PlaneCurve.convergentSeries) : Prop where
  /-- The series is regular in `y`, and its order is the number of roots. -/
  isYRegular : PlaneGerm.IsYRegular m f
  /-- The roots start at the origin. -/
  root_zero (i : Fin m) : S.root i 0 = 0
  /-- The series vanishes on the roots. -/
  eval_eq_zero (i : Fin m) : ∀ᶠ t in 𝓝 0, PlaneCurve.eval f (S.point i t).1 (S.point i t).2 = 0

end RootSystem

end Published2.Puiseux
