/-
Primitive Vassiliev invariants of knots.
-/
import Canon.Knot.ConnectedSum
import Canon.Vassiliev.Symbol

/-!
# Primitive Vassiliev invariants

A Vassiliev invariant of oriented knots is primitive when it is additive under connected sum. The
primitive invariants of order at most `n` form a submodule of the module `V_n`, and the quotient
of this submodule by that of order at most `n - 1` counts the independent primitive invariants of
degree `n`.

## Main definitions

* `Vassiliev.primitiveInvariantsOfOrderLE R n`: the module of the primitive Vassiliev invariants
  of order at most `n`.
-/

open scoped Manifold

namespace Vassiliev

/-- The primitive Vassiliev invariants of order at most `n` of oriented knots, with values in a
commutative ring `R`: the elements `v` of `V_n` such that `v K = v K₁ + v K₂` whenever the knot
`K` is a connected sum of the knots `K₁` and `K₂`. They form a submodule of the module of all
`R`-valued functions on knots.

See more: standard textbooks
See more: ohtsuki-problems-invariants p.33
Convention: knots are parametrised knots in `ℝ³`; a Vassiliev invariant is taken with a bound on its order, so a primitive Vassiliev invariant is a member of one of these modules; the values are in any commutative ring, the rational numbers in the source. -/
def primitiveInvariantsOfOrderLE (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R) where
  carrier := {v | v ∈ invariantsOfOrderLE R 1 n ∧
    ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂}
  zero_mem' := ⟨(invariantsOfOrderLE R 1 n).zero_mem, fun _ _ _ _ => (add_zero _).symm⟩
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨(invariantsOfOrderLE R 1 n).add_mem hv hw, fun K₁ K₂ K h => ?_⟩
    simp only [Pi.add_apply, hv' _ _ _ h, hw' _ _ _ h, add_add_add_comm]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨(invariantsOfOrderLE R 1 n).smul_mem c hv, fun K₁ K₂ K h => ?_⟩
    simp only [Pi.smul_apply, hv' _ _ _ h, smul_add]

end Vassiliev
