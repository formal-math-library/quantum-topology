/-
The actions on the category of cocontinuous module functors between bimodule categories.
-/
import Canon.Lemmas.Links3.ModuleCategory.FullSubcategoryAction
import Canon.Lemmas.Links3.ModuleCategory.ModuleFunctorAction
import Canon.Published3.ModuleCategory.FunctorCategory

/-!
# Actions on cocontinuous module functors

Let `M` be a `(C, D)`-bimodule category and `L` a `(C, E)`-bimodule category in the presentable
setting. The category `Hom_C(M, L)` of cocontinuous `C`-module functors is a `(D, E)`-bimodule
category. For `L = C` it is the left dual of `M`.

## Main definitions

* `Published3.CocontinuousModuleFunctor.bimoduleStructure`: the actions of `D` and `E` on
  `Hom_C(M, L)`.
* `Published3.CocontinuousModuleFunctor.rightActionFunctor`: the functor from `D` to `Hom_C(M, M)`
  that sends `d` to `- ⊙ᵣ d`.
-/

namespace Published3.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction PrTensor TensorCat

universe u

variable {k : Type u} [Field k] {C D E : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Category.{u} D] [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- Let `M` be a `(C, D)`-bimodule category and `L` a `(C, E)`-bimodule category, with right actions
by functors that are linear and preserve small colimits. The category `Hom_C(M, L)` is a
`(D, E)`-bimodule category: `D` acts by composition with its action on `M`, and `E` by composition
with its action on `L`, so that `(d ⊙ₗ F) m = F (m ⊙ᵣ d)` and `(F ⊙ᵣ e) m = F m ⊙ᵣ e`.

See more: dsps-dualizable-tensor-categories p.50
See more: brochier-jordan-snyder-dualizability p.52 -/
@[instance_reducible]
def bimoduleStructure [MonoidalRightAction D M] [BimoduleCategory C D M] [MonoidalRightAction E L]
    [BimoduleCategory C E L]
    (hM : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))
    (hL : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight L e)) :
    BimoduleStructure D E (CocontinuousModuleFunctor k C M L) :=
  FullSubcategoryAction.bimoduleStructure _ ModuleFunctorAction.bimoduleStructure
    (fun d _ hF => (hM d).comp k hF) (fun e _ hF => hF.comp k (hL e))

attribute [local instance] BimoduleCategory.leftLinearActionRight in
/-- Let `M` be a `(C, D)`-bimodule category on which `D` acts by functors that are linear and
preserve small colimits. The functor from `D` to `Hom_C(M, M)` sends `d` to the functor `- ⊙ᵣ d`,
whose structure isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` are the middle associativity
constraints of `M`.

See more: brochier-jordan-snyder-dualizability p.53 -/
def rightActionFunctor [MonoidalRightAction D M] [BimoduleCategory C D M]
    (hM : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d)) :
    D ⥤ CocontinuousModuleFunctor k C M M where
  obj d := ⟨⟨MonoidalRightAction.actionRight M d⟩, hM d⟩
  map f := ObjectProperty.homMk ⟨(MonoidalRightAction.curriedAction D M).map f, fun c m =>
    BimoduleCategory.actionHomRight_middleAssocIso_hom _ _ _⟩
  map_id d := by
    ext m
    exact MonoidalRightAction.actionHomRight_id d m
  map_comp f g := by
    ext m
    exact MonoidalRightAction.actionHomRight_comp m f g

end Published3.CocontinuousModuleFunctor
