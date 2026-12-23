/-
The equivariant module of a quasi-coherent sheaf on the quotient stack of a representation variety.
-/
import Canon.Lemmas.Published5.SheafFiber

/-!
# The equivariant module of a sheaf

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The universal
homomorphism from `Γ` to the points of `G` is a point of the quotient stack `[Hom(Γ, G) / G]` over
the functions on the representation variety `Hom(Γ, G)`: it is the projection from `Hom(Γ, G)` to
the quotient stack.  The pullback of a quasi-coherent sheaf along the projection is an equivariant
module on the representation variety.

## Main definitions

* `Published5.EquivariantModule.ofSheaf`: the functor from quasi-coherent sheaves to equivariant
  modules.
-/

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

noncomputable section

namespace Published5.EquivariantModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- The **equivariant module of a sheaf**: the functor from the quasi-coherent sheaves on the
quotient stack `[Hom(Γ, G) / G]` to the equivariant modules on the representation variety
`Hom(Γ, G)` that pulls a sheaf back along the projection from `Hom(Γ, G)` to the quotient stack.

The projection is the point of the quotient stack given by the trivial torsor over `Hom(Γ, G)` and
the universal homomorphism from `Γ` to `G`, and the pullback of a sheaf `F` is its module `M` over
this point.  The module of `F` over the point of the conjugates `g⁻¹ ρ g` of the universal
homomorphism `ρ` by the universal point `g` of `G` is `M ⊗ H`, since this is the same point pulled
back to `Hom(Γ, G) × G`.  The coaction of `H` on `M` is the restriction of `F` along the conjugation
action `Hom(Γ, G) × G → Hom(Γ, G)`.

See more: bzbj-integrating-quantum-groups p.10; bzbj-integrating-quantum-groups p.49
Convention: Γ is any group, where the source has the fundamental group of a surface; G is any affine group scheme over k. -/
def ofSheaf : (HomQuotientStack k H Γ).QCoh ⥤ EquivariantModule k H Γ where
  obj F :=
    { rep :=
        { carrier := Fiber F (universalPoint k H Γ)
          coact := Fiber.coact F (conjugation k H Γ) map_conjugation_eq_conjugates
          coassoc := LinearMap.ext (Fiber.coassoc_coact F _ conjugation_coassoc)
          counit := LinearMap.ext (Fiber.counit_coact F _ unitSection_conjugation) }
      module := Fiber.instModule F _
      isScalarTower := Fiber.instIsScalarTower F _
      coact_smul := Fiber.coact_smul F _ }
  map α := ⟨Fiber.app α _, Fiber.coact_app map_conjugation_eq_conjugates α⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Published5.EquivariantModule
