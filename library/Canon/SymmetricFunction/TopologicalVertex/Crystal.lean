/-
The topological vertex in the variable of melting crystals.
-/
import Canon.SymmetricFunction.TopologicalVertex
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The topological vertex in the crystal variable

Counts of melting crystals and of ideal sheaves use the inverse of the variable of Chern–Simons
theory: the symmetric functions are evaluated at `q^(-ν-ρ) = (q^(i - 1/2 - ν_i))_i`, the geometric
series being those of `|q| < 1`.

## Main definitions

* `TopologicalVertex.crystalVertex`: the vertex in this variable.
-/

noncomputable section

namespace TopologicalVertex

/-- The substitution of `q⁻¹` for `q` in a rational function of `q^(1/2)`. -/
def invertVariable : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom RatFunc.C RatFunc.X⁻¹) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, Polynomial.coe_eval₂RingHom]
    intro h
    have : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) :=
      invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
    refine nonZeroDivisors.ne_zero hp ?_
    rw [← Polynomial.reverse_eq_zero]
    refine (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 ?_
    have key : Polynomial.eval₂RingHom RatFunc.C (RatFunc.X : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) :=
      Polynomial.ringHom_ext (by simp) (by simp)
    rw [← key, Polynomial.coe_eval₂RingHom]
    rw [← Polynomial.eval₂_reverse_eq_zero_iff RatFunc.C (RatFunc.X : RatFunc ℚ)⁻¹ p,
      invOf_eq_inv, inv_inv] at h
    exact h

/-- The **topological vertex in the crystal variable**, the vertex with `q` inverted:
`q^(-(κ_λ+κ_ν)/2) s_(ν')(q^(-ρ)) ∑ s_(λ'/η)(q^(-ν-ρ)) s_(μ/η)(q^(-ν'-ρ))`, as a rational function
of `q^(1/2)`, the series summed for `|q| < 1`.

See more: moop-gromov-witten-donaldson p.25
See more: Okounkov–Reshetikhin–Vafa, Quantum Calabi–Yau and classical crystals, (3.21)
Convention: every exponent changes sign together, that of the framing prefactor too; with the prefactor q^(+κ/2) at these points the function is not cyclic. -/
def crystalVertex (lam μ ν : YoungDiagram) : RatFunc ℚ :=
  invertVariable (vertex lam μ ν)

end TopologicalVertex
