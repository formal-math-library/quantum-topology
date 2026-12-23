import Canon.Lemmas.TensorCat.LocalModule.RigidAlgebra
import Canon.Published5.LocalModules.Twist
import Canon.TensorCat.LinearRibbonCat

/-!
# The ribbon category of local modules

Let `A` be a rigid algebra of a linear category `C` with a ribbon structure `θ`, and let `θ_A` be
the identity.  The local right `A`-modules, with the tensor product over `A` and the braiding of
`C`, have duals, and the twist `θ` that they inherit from `C` makes them a ribbon category.

## Main definition

* `Published5.LocalModules.ribbonCategory`: the ribbon category of local modules.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published5.LocalModules

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The ribbon category of local modules** over a rigid algebra `A` with `θ_A = 𝟙` in a linear
ribbon category `C` with twist `θ`.  By `Published5.LocalModules.exists_isRepZero` it is equivalent,
with its tensor product, braiding and twist, to the category of local left modules, whose tensor
product is the quotient of `V ⊗ W` by the difference of the two actions of `A`.

Its objects are the local right `A`-modules, with the tensor product over `A`, the braiding that `C`
induces, the dual `M^*` in `C` of the underlying object, on which `A` acts by the transpose of its
action on `M`, as dual of `M`, and the twist `θ_M` of `C`.  The pairing of `M^*` with `M` is the
only module map that extends the one of `C`
(`Published5.LocalModules.eq_ribbonCategory_evaluation`).  A right module is local if and only if
its twist is a module map (`Published5.LocalModules.exists_obj_eq_iff`), and the balancing
`M ⟶ M^**`, which is the one of `C`, is a module map for every right module
(`Published5.RightMod.act_comp_balancing`).

See more: kmrs-domain-walls-between p.10
See more: kirillov-ostrik-ade p.13
See more: kirillov-ostrik-ade p.11
Convention: this is the category of part (2) of Theorem 1.17 of Kirillov and Ostrik, whose parts (1) and (3) are properties of modules; modules are right modules, the sources' are left modules, and the braiding turns one kind into the other; the duals `M^*` are the chosen right duals of `C`, with `M^* ⊗ M ⟶ 𝟙`; the pairing over `A` uses the only `ε : A ⟶ 𝟙` with `η ≫ ε = 𝟙`. Setting: coequalizers preserved by tensoring take the place of the sources' semisimplicity; `A` is rigid with `θ_A = 𝟙`, without which the local modules need have no duals and `θ` need give them no twist. -/
noncomputable def ribbonCategory (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) :
    LinearRibbonCat k where
  Obj := LocalMod A
  rightRigid := LocalMod.rightRigidCategory h hA
  twist := twist h.1.1 hA
  isRibbon :=
    letI := LocalMod.rightRigidCategory h hA
    LocalMod.isRibbon_twistIso h hA

end Published5.LocalModules
