import Canon.Published.VecG.SingleTensorIso
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The 2-cochain of an object of a module category over `Vec_G^ω`

Let `M` be a right module category over `Vec_G^ω`, `m` an object of `M` and `L` a subgroup of `G`
whose elements fix `m`, that is, `m ⊗ δ_a ≅ m` for every `a` in `L`. If `m` is simple, then acting
on `m` with `δ_a` and then with `δ_b` differs from acting with `δ_{ab}` by a scalar `ψ a b`. In this
way the associativity constraint of `M` gives a 2-cochain on `L`.

## Main definition

* `Published.VecG.IsModuleCochain ω L ψ m`: the cochain `ψ` on `L` belongs in this way to `m`.
-/

namespace Published.VecG

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat TensorCat.VecG

universe u v v₁ u₁

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) (ψ : L → L → kˣ)
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalRightAction (VecG k ω) M]

/-- A 2-cochain `ψ` on a subgroup `L` of `G`, with values in the units of `k`, belongs to an object
`m` of a right module category over `Vec_G^ω` when there are isomorphisms `m ⊗ δ_a ≅ m`, one for
each `a` in `L`, such that for all `a` and `b` in `L` the composite
`m ⊗ (δ_a ⊗ δ_b) ≅ (m ⊗ δ_a) ⊗ δ_b ≅ m ⊗ δ_b ≅ m` is `ψ a b` times the composite
`m ⊗ (δ_a ⊗ δ_b) ≅ m ⊗ δ_{ab} ≅ m`. For a simple object `m` with stabilizer `L` this is the cochain
to which the associativity constraint of the module category gives rise.

See more: egno-tensor-categories p.304
See more: egno-tensor-categories p.154
Convention: the scalar stands on the side of `δ_{ab}`, so that `dψ = ω|_L` holds with the sign of `TensorCat.VecG.IsTwistedCochain`; the subgroup may be smaller than the stabilizer, and the object need not be simple. -/
def IsModuleCochain (m : M) : Prop :=
  ∃ f : ∀ a : L, m ⊙ᵣ single k ω (a : G) ≅ m, ∀ a b : L,
    (αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ≫
        (f a).hom ⊵ᵣ single k ω (b : G) ≫ (f b).hom =
      (ψ a b : k) • (m ⊴ᵣ (singleTensorIso rfl).hom ≫ (f (a * b)).hom)

end Published.VecG
