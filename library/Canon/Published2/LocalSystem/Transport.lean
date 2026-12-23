import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace

/-!
# Parallel transport in a locally constant sheaf

The étalé space of a presheaf `F` on a space `X` is Mathlib's `TopCat.Presheaf.EtaleSpace`; its
points are the germs of `F`, and `base` is the projection to `X`. When `F` is a locally constant
sheaf this projection is a covering map, and its monodromy moves the germs along paths.

## Main definitions

* `Published2.LocalSystem.transport`: the bijection `F_x ≃ F_y` given by a class of paths.
-/

open CategoryTheory TopCat.Presheaf

universe u v w

noncomputable section

namespace Published2.LocalSystem

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v} {FC : C → C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits.{v} C]
  {F : X.Presheaf C}

/-- The fibre over `x` of the étalé space of `F` is the stalk `F_x`. -/
private def fibreEquiv (x : X) : EtaleSpace.base (F := F) ⁻¹' {x} ≃ ToType (F.stalk x) where
  toFun e := (show e.1.base = x from e.2) ▸ e.1.germ
  invFun g := ⟨⟨x, g⟩, rfl⟩
  left_inv := by rintro ⟨⟨y, g⟩, rfl⟩; rfl
  right_inv _ := rfl

/-- Parallel transport in a locally constant sheaf `F` along a homotopy class `γ` of paths from `x`
to `y`: the bijection from the stalk `F_x` to the stalk `F_y` which sends a germ `g` at `x` to the
end of the path in the étalé space of `F` that starts at `g` and lies over `γ`.

See more: lurie-ha p.1407
Convention: `F` is any presheaf, with values in sets or another concrete category, whose étalé space is a covering space of `X`; a locally constant sheaf is such a presheaf. -/
def transport (hF : IsCoveringMap (EtaleSpace.base (F := F))) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : ToType (F.stalk x) ≃ ToType (F.stalk y) :=
  (fibreEquiv x).symm.trans
    ((Equiv.ofBijective _ (hF.monodromy_bijective γ)).trans (fibreEquiv y))

end Published2.LocalSystem
