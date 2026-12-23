/-
The cross product of the imaginary octonions.
-/
import Canon.Lemmas.Links2.Octonion.Coordinates

/-!
# The cross product of the imaginary octonions

The octonions have the unit `1` and seven imaginary units `e₁, …, e₇`.  The product of two imaginary
octonions `u` and `v` has the real part `-⟨u, v⟩`, and its imaginary part is their cross product.
An imaginary octonion is written by its seven coordinates.

## Main definitions

* `Published2.Octonion.cross K`: the cross product `u × v` as a bilinear map.
* `Published2.Octonion.crossMatrix u`: the matrix of the map `x ↦ u × x`.
-/

namespace Published2.Octonion

/-- The **cross product** `u × v` of two imaginary octonions over a field `K`, the imaginary part of
their product, as a bilinear map on the vectors with seven coordinates.

See more: standard notion (Brown, Gray, Vector cross products, Comment. Math. Helv. 42, 1967)
Convention: the products of the imaginary units are `e₁e₂ = e₃`, `e₁e₄ = e₅`, `e₁e₇ = e₆`, `e₂e₄ = e₆`, `e₂e₅ = e₇`, `e₃e₄ = e₇`, `e₃e₆ = e₅` and their cyclic permutations. -/
def cross (K : Type*) [Field K] : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] (Fin 7 → K) :=
  LinearMap.mk₂ K LieSuperalgebraB.octCross
    (fun u u' v => by
      simp only [octCross_eq, Pi.add_apply]
      ext a
      fin_cases a <;> simp <;> ring)
    (fun c u v => by
      simp only [octCross_eq, Pi.smul_apply, smul_eq_mul]
      ext a
      fin_cases a <;> simp <;> ring)
    (fun u v v' => by
      simp only [octCross_eq, Pi.add_apply]
      ext a
      fin_cases a <;> simp <;> ring)
    (fun c u v => by
      simp only [octCross_eq, Pi.smul_apply, smul_eq_mul]
      ext a
      fin_cases a <;> simp <;> ring)

/-- The `7 × 7` matrix of the map `x ↦ u × x`, the cross product with a fixed imaginary octonion `u`
on the left.

See more: standard notion (Brown, Gray, Vector cross products, Comment. Math. Helv. 42, 1967) -/
def crossMatrix {K : Type*} [Field K] (u : Fin 7 → K) : Matrix (Fin 7) (Fin 7) K :=
  LinearMap.toMatrix' (cross K u)

end Published2.Octonion
