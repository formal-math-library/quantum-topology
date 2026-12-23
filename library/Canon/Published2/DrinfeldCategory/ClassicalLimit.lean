/-
The classical limit of a topologically free module of a Lie algebra.
-/
import Canon.DrinfeldCategory.Basic

/-!
# The classical limit of a topologically free module of a Lie algebra

A Lie algebra `g` acts on a topologically free module `V[[ℏ]]` over the formal power series by a
deformation of an ordinary representation on `V`, which comes back at `ℏ = 0`.

## Main definitions

* `Published2.DrinfeldCategory.classicalLimit X`: the representation of `g` on `V`.
-/

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

/-- The **classical limit** of a topologically free module `V[[ℏ]]` of a Lie algebra `g`: the
representation of `g` on the quotient `V[[ℏ]] / ℏ V[[ℏ]] = V`, in which an element of `g` acts by
the constant term of the power series of endomorphisms of `V` by which it acts on `V[[ℏ]]`.

See more: standard textbooks -/
noncomputable def classicalLimit {k : Type u} [CommRing k] {g : Type u} [LieRing g]
    [LieAlgebra k g] (X : TopologicallyFreeLieModule k g) : g →ₗ⁅k⁆ Module.End k X.V where
  toFun x := PowerSeries.constantCoeff (X.ρ x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply]
    rfl
  map_lie' {x y} := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul]

end Published2.DrinfeldCategory
