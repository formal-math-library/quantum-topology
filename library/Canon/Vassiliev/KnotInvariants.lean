/-
The modules of Vassiliev invariants of knots of bounded degree.
-/
import Canon.Vassiliev.Symbol

/-!
# The modules `V_n` of Vassiliev knot invariants

A knot invariant with values in a commutative ring `F` is extended to singular knots in `ℝ³` by
the Vassiliev skein relation: its value on a singular knot is the alternating sum of its values on
the knots of a positive resolution of the singular knot. The invariant has degree at most `n` when
the extension vanishes on the singular knots with more than `n` double points, and the invariants
of degree at most `n` form a module `V_n` over `F`, with pointwise operations.

## Main definitions

* `Vassiliev.knotInvariantsOfDegreeLE F n`: the module `V_n` of knot invariants.
-/

open scoped Manifold

namespace Vassiliev

/-- The module `V_n` of the Vassiliev invariants of knots of degree at most `n`, with values in the
commutative ring `F`. Its elements are the functions `v` on the knots in `ℝ³` such that

* `v` takes the same value on isotopic knots, and
* for every singular knot `K` with `k > n` double points and every positive resolution `T` of `K`,
  the alternating sum of the values `v (T ε)` over the `2 ^ k` sequences `ε` of signs, taken with
  the sign `(-1) ^ m` when `m` of the `k` double points are resolved negatively, is zero.

The alternating sum is the value at `K` of the extension of `v` to singular knots by the Vassiliev
skein relation, so the second condition says that the extension vanishes on the singular knots
with more than `n` double points. The module structure is that of the functions on knots: sums
and scalar multiples are taken value by value.

See more: ohtsuki-problems-invariants p.51
See more: cdm-vassiliev-book p.75
See more: cdm-vassiliev-book p.73
Convention: a knot is a parametrised knot in `ℝ³`, oriented by its parametrisation, and a knot invariant is a function of such knots that takes the same value on isotopic ones; the degree of the source is also called the order. -/
def knotInvariantsOfDegreeLE (F : Type*) [CommRing F] (n : ℕ) :
    Submodule F (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F) where
  carrier := {v |
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → v K = v K') ∧
    ∀ (k : ℕ)
      (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T : (Fin k → Bool) →
        Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      n < k → K.IsPositiveResolution T →
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨fun K K' h => ?_, fun k K T hk hT => ?_⟩
    · simp only [Pi.add_apply, hv K K' h, hw K K' h]
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv' k K T hk hT,
        hw' k K T hk hT, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨fun K K' h => ?_, fun k K T hk hT => ?_⟩
    · simp only [Pi.smul_apply, hv K K' h]
    · simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, hv' k K T hk hT, smul_zero]

end Vassiliev
