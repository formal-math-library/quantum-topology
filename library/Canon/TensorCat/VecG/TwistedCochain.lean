/-
2-cochains on subgroups and their coboundaries.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.Field.Defs

/-!
# 2-cochains on a subgroup

Let `G` be a group and `L` a subgroup.

* `TensorCat.VecG.IsTwistedCochain ω L ψ`: the 2-cochain `ψ` on `L` with values in the units of
  a field satisfies `ψ a b * ψ (a * b) c = ω a b c * (ψ b c * ψ a (b * c))`, that is
  `dψ = ω|_L` for the 3-cocycle `ω` on `G`.
* `TensorCat.VecG.IsCohomologousCochain ψ ψ'`: two 2-cochains differ by a coboundary.
-/

universe u

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) (ψ : L → L → kˣ)

/-- A 2-cochain `ψ` on a subgroup `L` of `G` trivializes the restriction of the 3-cocycle `ω` to
`L`, that is `dψ = ω|_L`, when
`ψ a b * ψ (a * b) c = ω a b c * (ψ b c * ψ a (b * c))` for all `a`, `b`, `c` in `L`. The pair
`(L, ψ)` is then admissible. The cochain is not required to be normalized.

See more: egno-tensor-categories p.304
See more: standard textbooks
Convention: the sign of the coboundary is the one for which this equation is the associativity of the product `δ_a δ_b = ψ a b δ_{ab}` under the associator `ω a b c : (δ_a ⊗ δ_b) ⊗ δ_c ⟶ δ_a ⊗ (δ_b ⊗ δ_c)`. -/
def IsTwistedCochain : Prop :=
  ∀ a b c : L, ψ a b * ψ (a * b) c = ω.1 a b c * (ψ b c * ψ a (b * c))

/-- Two functions `ψ` and `ψ'` on pairs of elements of a group are cohomologous when they differ
by the coboundary of a function `c`: `ψ' a b * c (a * b) = c a * c b * ψ a b`.

See more: egno-tensor-categories p.304 -/
def IsCohomologousCochain {L M : Type*} [Group L] [CommGroup M] (ψ ψ' : L → L → M) : Prop :=
  ∃ c : L → M, ∀ a b : L, ψ' a b * c (a * b) = c a * c b * ψ a b

end VecG

end TensorCat
