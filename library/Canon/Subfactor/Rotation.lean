import Canon.Subfactor.RenormalizedProduct
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.TraceExpectationChoice

/-!
# The Jones–Ocneanu rotation

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, with `δ` the square root of the index and `v_k = E k * ⋯ * E 1` the descending products of
the renormalised Jones projections `E i = δ • e i`. The rotation is the map of each level of the
tower into itself given by

`ρ x = δ² • E_(M_k) (v_(k + 1) * E_(M') (x * v_(k + 1)))`,

where `E_(M')` is the conditional expectation of the next level onto the relative commutant of `M`
in it, and `E_(M_k)` is the conditional expectation of the next level back onto the level of `x`;
both preserve the trace. It takes its values in the relative commutant of `N`, on which, for an
extremal inclusion, it is the rotation of planar algebras: it has period `k + 1` there.

## Main definitions

* `Subfactor.rotation h k`: the rotation `ρ` of the level `T (k + 1)` of the Jones tower `h`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The Jones–Ocneanu rotation `ρ` of a Jones tower `T`, `e`, `tr` of `N ⊆ M`, on the level
`T (k + 1)`: it sends `x` to `δ² • E₁ (v * E₂ (x * v))`, where `δ = jonesDelta N M` is the square
root of the index, `v = renormalizedProduct h (k + 1)` is the product `E (k + 1) * ⋯ * E 1` of the
renormalised Jones projections, an element of the next level `T (k + 2)`, the map `E₂` is the
conditional expectation of `T (k + 2)` onto the relative commutant of `T 1` in `T (k + 2)` that
preserves `tr`, and `E₁` is the conditional expectation of `T (k + 2)` onto `T (k + 1)` that
preserves `tr`.

See more: jones-planar-algebras-i p.83
See more: jones-planar-algebras-i p.82
See more: jones-planar-algebras-i p.83
Convention: the level `T (k + 1)` is Jones's `M_k`, so `T 1` is `M` and `T (k + 2)` is `M_(k + 1)`; the two conditional expectations are taken by `traceExpectationOnto`, whose default value `0` is not met, as both exist for a Jones tower and are unique on `T (k + 2)`. -/
noncomputable def rotation (h : IsJonesTower N M T e tr) (k : ℕ) (x : T (k + 1)) : T (k + 1) :=
  ⟨((jonesDelta N M : ℂ) ^ 2) • traceExpectationOnto tr (T (k + 1)) (T (k + 2))
      ((renormalizedProduct h (k + 1) : B) *
        traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
          ((x : B) * (renormalizedProduct h (k + 1) : B))),
    (T (k + 1)).smul_mem (traceExpectationOnto_mem tr _ _ (mul_mem (renormalizedProduct h (k + 1)).2
      (StarSubalgebra.mem_inf.1 (traceExpectationOnto_mem tr _ _
        (mul_mem (h.level_le_succ (k + 1) x.2) (renormalizedProduct h (k + 1)).2))).2)) _⟩

end Subfactor
