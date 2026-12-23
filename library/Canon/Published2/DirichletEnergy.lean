/-
The Dirichlet energy of a section of a vector bundle over hyperbolic 3-space.
-/
import Canon.Hyperbolic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Dirichlet energy

A section of the trivial vector bundle with fibre `E` over hyperbolic 3-space is a map into `E`.
Its differential has a norm when the bundle has a metric, which is an inner product on `E` for every
point.

## Main definitions

* `Published2.DirichletEnergy.pairing`: the inner product of the differentials of two sections at a
  point.
* `Published2.DirichletEnergy.energy`: the Dirichlet energy of a section, over a set.
* `Published2.DirichletEnergy.energyInner`: the Dirichlet inner product of two sections.
-/

noncomputable section

namespace Published2.DirichletEnergy

open Hyperbolic MeasureTheory
open scoped ENNReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The inner product of the differentials of the maps `u` and `v` of hyperbolic 3-space into the
vector space `E`, at the point `p`: the sum of the inner products of their values at the vectors of
an orthonormal basis, which are `p.t` times those of the standard basis.

See more: standard textbooks
Convention: `B p` is the inner product of the values at the point `p`, a metric of the trivial vector bundle with fibre `E`; a constant `B` is that of a Euclidean space; the metric of hyperbolic space is `(dx² + dy² + dt²) / t²`; the differential is zero where there is none. -/
def pairing (B : UpperHalfSpace → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : UpperHalfSpace → E)
    (p : UpperHalfSpace) : ℝ :=
  let d (w : UpperHalfSpace → E) : ℂ × ℝ →L[ℝ] E :=
    fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) w 0) (p.z, p.t)
  p.t ^ 2 * (B p (d u (1, 0)) (d v (1, 0)) + B p (d u (Complex.I, 0)) (d v (Complex.I, 0)) +
    B p (d u (0, 1)) (d v (0, 1)))

/-- The Dirichlet energy of the map `u` of hyperbolic 3-space into the vector space `E`, over the
set `S`: the integral of the squared norm of the differential of `u`.

See more: standard textbooks
Convention: no factor `1 / 2`; the norm is that of the metric `B`, with the squared norm `pairing B u u`, and the classical energy of a map into a Euclidean space is the case of a constant `B`; the integral is taken for the hyperbolic volume, and is `∞` when the squared norm is not integrable. -/
def energy (B : UpperHalfSpace → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Set UpperHalfSpace)
    (u : UpperHalfSpace → E) : ℝ≥0∞ :=
  ∫⁻ p in S, ENNReal.ofReal (pairing B u u p)

/-- The Dirichlet inner product of the maps `u` and `v` of hyperbolic 3-space into the vector space
`E`, over the set `S`: the integral of the inner product of their differentials.

See more: standard textbooks
Convention: no factor `1 / 2`; the inner product is that of the metric `B`, as for `energy`; meant for maps of finite energy, and zero when the inner product of the differentials is not integrable. -/
def energyInner (B : UpperHalfSpace → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Set UpperHalfSpace)
    (u v : UpperHalfSpace → E) : ℝ :=
  ∫ p in S, pairing B u v p

end Published2.DirichletEnergy

end
