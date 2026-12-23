/-
Data of finite Cartan type, from which pointed Hopf algebras are built.
-/
import Canon.Published3.Hopf.DiagonalBraiding
import Canon.RootSystem.Basic

/-!
# Data of finite Cartan type

Andruskiewitsch and Schneider build their pointed Hopf algebras with an abelian group `Γ` of
group-like elements from elements `gᵢ` and characters `χᵢ` of `Γ` whose braiding matrix
`qᵢⱼ = χⱼ(gᵢ)` is tied to a Cartan matrix of finite type.  The quantum groups of the semisimple Lie
algebras come from such data.

## Main definition

* `Published3.CartanTypeDatum k Γ C`: the data of finite Cartan type, for the Cartan matrix of `C`.
-/

namespace Published3

/-- A **datum of finite Cartan type** for an abelian group `Γ` and a Cartan matrix `(aᵢⱼ)` of finite
type: elements `gᵢ` of `Γ` and characters `χᵢ` of `Γ` with `χᵢ(gᵢ) ≠ 1` that satisfy the Cartan
condition `χⱼ(gᵢ) χᵢ(gⱼ) = χᵢ(gᵢ) ^ aᵢⱼ` for all `i` and `j`.

See more: mpsw-cohomology-finite-dimensional p.5
Convention: the Cartan matrix is that of the Cartan datum `C`, whose symmetrizers are not used; the group may be infinite, and the field is arbitrary. -/
structure CartanTypeDatum (k Γ : Type*) [Field k] [CommGroup Γ] {I : Type*} [Fintype I]
    (C : QuantumGroup.CartanDatum I) extends DiagonalDatum k Γ I where
  /-- The Cartan matrix is of finite type. -/
  isFiniteType : C.IsFiniteType
  /-- The values `χᵢ(gᵢ)` differ from `1`. -/
  ne_one : ∀ i, χ i (g i) ≠ 1
  /-- The Cartan condition. -/
  cartan : CartanCondition toDiagonalDatum.braiding C.cartan

end Published3
