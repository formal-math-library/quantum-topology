/-
Milnor's map of a polynomial, and the polynomial of a torus knot.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Milnor's map

A polynomial `f` in `n` complex variables gives, on a sphere about the origin of `ℂⁿ` and away from
its zeros, the direction `f / |f|` of its values.  For a small sphere about an isolated critical
point this map is Milnor's fibration.  The link of the singularity of `z₁ᵖ - z₂ᵠ` is the torus knot
of type `(p, q)`.

## Main definitions

* `Published3.milnorMap f ε`: the map `z ↦ f z / |f z|` on the sphere of radius `ε`.
* `Published3.torusKnotPolynomial p q`: the polynomial `z₁ᵖ - z₂ᵠ`.
-/

noncomputable section

namespace Published3

/-- **Milnor's map** of a polynomial `f` in `n` complex variables, on the sphere of radius `ε` about
the origin of `ℂⁿ`: the continuous map `z ↦ f z / |f z|` from the complement in the sphere of the
zeros of `f` to the unit circle.

See more: borodzik-zarzycki-real-seifert-forms p.3
Convention: defined for every polynomial and every radius; it is a fibration when the origin is an isolated critical point on the zero set and the radius is small. -/
def milnorMap {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (ε : ℝ) :
    C({z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε // MvPolynomial.eval z.1 f ≠ 0},
      Circle) where
  toFun z := ⟨MvPolynomial.eval z.1.1 f / ‖MvPolynomial.eval z.1.1 f‖,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 z.2))⟩
  continuous_toFun := by
    have h : Continuous fun z : {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε //
        MvPolynomial.eval z.1 f ≠ 0} => MvPolynomial.eval z.1.1 f :=
      (MvPolynomial.continuous_eval f).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val))
    exact (h.div (Complex.continuous_ofReal.comp h.norm) fun z => by
      simpa using z.2).subtype_mk _

/-- The polynomial `z₁ᵖ - z₂ᵠ` in two complex variables.  Its zeros on a small sphere about the
origin form the torus knot of type `(p, q)` when `p` and `q` are coprime and positive.

See more: fang-zong-topological-recursion-conifold p.6
Convention: defined for all natural numbers `p` and `q`; the variables are numbered from `0`. -/
def torusKnotPolynomial (p q : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ q

end Published3
