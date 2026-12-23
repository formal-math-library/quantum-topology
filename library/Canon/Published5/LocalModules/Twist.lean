import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist

/-!
# The twist of local modules

Let `A` be an algebra in a braided monoidal category with a twist `θ`.  If `θ_A` is the identity,
then the local right `A`-modules are exactly the right `A`-modules `M` whose twist `θ_M` is a module
map, and these twists are a twist of the category of local modules.

## Main definition

* `Published5.LocalModules.twist`: the twist of local modules.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published5.LocalModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- The twist of the category of local modules over an algebra `A` with `θ_A = 𝟙`, inherited from
the twist `θ` of the ambient braided category: the twist of a local module `M` is the twist `θ_M`
of its underlying object, which commutes with the action of `A`. It is the only automorphism of the
identity functor that lies over `θ` (`Published5.LocalModules.eq_twist_iff`), and over a rigid
algebra it makes the local modules a ribbon category (`Published5.LocalModules.isRibbon_twist`).

See more: kirillov-ostrik-ade p.13
Convention: a twist is an automorphism `θ` of the identity functor with `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. Setting: any braided monoidal category with a twist and any algebra `A` with `θ_A = 𝟙`, the source taking a rigid balanced category and a rigid commutative algebra. -/
def twist (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A) where
  hom.app M := ⟨θ.hom.app M.X, LocalMod.act_comp_twist_app hθ hA M⟩
  hom.naturality _ _ f := LocalMod.hom_ext (θ.hom.naturality f.1)
  inv.app M :=
    ⟨θ.inv.app M.X, (LocalMod.isoMk (θ.app M.X) (LocalMod.act_comp_twist_app hθ hA M)).inv.2⟩
  inv.naturality _ _ f := LocalMod.hom_ext (θ.inv.naturality f.1)
  hom_inv_id := NatTrans.ext (funext fun M => LocalMod.hom_ext (θ.hom_inv_id_app M.X))
  inv_hom_id := NatTrans.ext (funext fun M => LocalMod.hom_ext (θ.inv_hom_id_app M.X))

end Published5.LocalModules
