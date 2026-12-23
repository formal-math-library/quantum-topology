/-
The linking parameters of a datum of finite Cartan type.
-/
import Canon.Published3.Hopf.CartanTypeDatum
import Canon.QuantumGroup.Component

/-!
# Linking parameters

Let `xᵢ` and `xⱼ` be generators of a pointed Hopf algebra of finite Cartan type, from two different
components of the Dynkin diagram.  Their braided commutator is a multiple `λᵢⱼ (1 - gᵢ gⱼ)` of an
element of the group algebra, and the linking parameters are the scalars `λᵢⱼ`.  They tie together
the positive and the negative half of a quantum group, for example.

## Main definition

* `Published3.CartanTypeDatum.LinkingParameters D`: the families of linking parameters of the datum
  `D`.
-/

namespace Published3

/-- A family of **linking parameters** for a datum of finite Cartan type: scalars `λᵢⱼ` for the
vertices `i < j` that lie in different components of the Dynkin diagram, with `λᵢⱼ = 0` if
`gᵢ gⱼ = 1` or if the character `χᵢ χⱼ` is not trivial.

See more: mpsw-cohomology-finite-dimensional p.6
Convention: the family is extended by `0` to all pairs of vertices. -/
structure CartanTypeDatum.LinkingParameters {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I]
    [LinearOrder I] {C : QuantumGroup.CartanDatum I} (D : CartanTypeDatum k Γ C) where
  /-- The scalars `λᵢⱼ`. -/
  scalar : I → I → k
  /-- The family is supported on the pairs with `i < j`, -/
  eq_zero_of_le : ∀ i j, j ≤ i → scalar i j = 0
  /-- whose vertices lie in different components. -/
  eq_zero_of_component_eq : ∀ i j, C.component i = C.component j → scalar i j = 0
  /-- It vanishes if `gᵢ gⱼ = 1`, -/
  eq_zero_of_g_mul_eq_one : ∀ i j, D.g i * D.g j = 1 → scalar i j = 0
  /-- and if the character `χᵢ χⱼ` is not trivial. -/
  eq_zero_of_χ_mul_ne_one : ∀ i j, D.χ i * D.χ j ≠ 1 → scalar i j = 0

end Published3
