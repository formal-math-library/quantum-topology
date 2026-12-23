import Canon.Lemmas.Links2.UniversalConstruction.Basic
import Canon.Published2.UniversalConstruction.Unit

/-!
# Tests for the state space of the empty boundary

The isomorphism is determined by its values at the vectors of closed objects, so it does not depend
on the choice of an object with the invariant `1`.  The empty object has this invariant and goes to
`1`.
-/

noncomputable section

namespace Published2.UniversalConstruction.UnitSanity

variable {C k : Type*} [CommRing k] {z : C → C → k} {θ : C → k} (hz : ∀ c d, z c d = θ c * θ d)
  (h1 : ∃ c, θ c = 1)

/-- The value at the vector of a closed object is its invariant. -/
theorem unitEquiv_vector (c : C) : unitEquiv θ hz h1 (vector z c) = θ c :=
  (Finsupp.linearCombination_single k 1 c).trans (one_mul _)

/-- The isomorphism is determined by its values at the vectors of closed objects. -/
theorem eq_unitEquiv {e : Space z ≃ₗ[k] k} (he : ∀ c, e (vector z c) = θ c) :
    e = unitEquiv θ hz h1 :=
  LinearEquiv.toLinearMap_injective (hom_ext fun c => (he c).trans (unitEquiv_vector hz h1 c).symm)

/-- The linear form of a closed object as a test is its invariant times the isomorphism. -/
theorem evaluate_eq (d : C) (v : Space z) : evaluate z d v = θ d * unitEquiv θ hz h1 v := by
  refine LinearMap.congr_fun (f := evaluate z d) (g := θ d • (unitEquiv θ hz h1).toLinearMap)
    (hom_ext fun c => ?_) v
  rw [evaluate_vector, hz, LinearMap.smul_apply, LinearEquiv.coe_coe, unitEquiv_vector, smul_eq_mul,
    mul_comm]

/-- **Circles in the plane.**  If every circle counts for `-2`, then the vector of `n` circles goes
to `(-2) ^ n`. -/
theorem unitEquiv_circles : ∀ hz h1 (n : ℕ),
    unitEquiv (z := fun m n : ℕ => (-2 : ℚ) ^ (m + n)) (fun n => (-2) ^ n) hz h1 (vector _ n) =
      (-2) ^ n :=
  fun hz h1 => unitEquiv_vector hz h1

/-- The two conditions hold for circles in the plane. -/
theorem exists_circles : (∀ m n : ℕ, (-2 : ℚ) ^ (m + n) = (-2) ^ m * (-2) ^ n) ∧
    ∃ n : ℕ, (-2 : ℚ) ^ n = 1 :=
  ⟨pow_add _, 0, pow_zero _⟩

end Published2.UniversalConstruction.UnitSanity

end
