/-
The twist of local modules over an algebra in a braided monoidal category.
-/
import Canon.TensorCat.LocalModule
import Canon.TensorCat.Ribbon

/-!
# The twist of local modules

Let `A` be an algebra in a braided monoidal category `C` with a twist `θ`. If `θ_A = id`, the twist
`θ_M` of a local `A`-module `M` is a morphism of `A`-modules, so the category of local modules
inherits the twist: `Published.LocalModule.twist`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published.LocalModule

/-- The *twist of local modules* over an algebra `A` in a braided monoidal category `C`, inherited
from a twist `θ` of `C` with `θ_A = id`: the automorphism of the identity functor of the category of
local `A`-modules whose component at `M` is `θ_M`.

See more: kirillov-ostrik-ade p.13 -/
def twist {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    𝟭 (TensorCat.LocalMod A) ≅ 𝟭 (TensorCat.LocalMod A) :=
  NatIso.ofComponents
    (fun M => TensorCat.LocalMod.isoMk (θ.app M.X) <|
      calc M.act ≫ θ.hom.app M.X = θ.hom.app (M.X ⊗ A) ≫ M.act := θ.hom.naturality M.act
        _ = θ.hom.app M.X ▷ A ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act := by
          simp [hθ M.X A, hA]
        _ = θ.hom.app M.X ▷ A ≫ M.act := by rw [M.act_local])
    fun f => Subtype.ext (θ.hom.naturality f.1)

end Published.LocalModule
