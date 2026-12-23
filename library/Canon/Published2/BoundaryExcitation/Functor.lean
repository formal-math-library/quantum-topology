import Canon.Published2.BoundaryExcitation
import Canon.TensorCat.OppositeDualCategory

/-!
# The functor from module functors to boundary excitations

## Main definitions

* `Published2.BoundaryExcitation.ofModuleEnd k C M`: the functor that sends a module functor
  `F : M ⥤ M` to its boundary excitation `Hom(-, F -)`.
-/

namespace Published2.BoundaryExcitation

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat Functor.LaxLeftLinear

universe w v u v₂ u₂

/-- The functor that sends a module functor `F : M ⥤ M` to its boundary excitation `Hom(-, F -)`,
and a morphism `τ : F ⟶ G` of module functors to the composition with `τ`: it sends a state
`a ⟶ F b` to its composite with `τ_b : F b ⟶ G b`. The module functors are taken with the opposite
composition, for which `F ⊗ G` applies `F` first and then `G`.

See more: kitaev-kong-models-gapped-boundaries p.14 -/
def ofModuleEnd (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M] :
    oppositeDualCat k C M ⥤ TensorCat.BoundaryExcitation k C M where
  obj F := ofModuleFunctor k C F.unmop.toFunctor
  map {F G} τ :=
    { app a b := Linear.rightComp k a ((ModuleEnd.natTrans τ.unmop).app b)
      mapLeft_app b f e := Category.assoc f e _
      mapRight_app a {b b'} f (e : a ⟶ F.unmop.toFunctor.obj b) := by
        change (e ≫ F.unmop.toFunctor.map f) ≫ _ = (e ≫ _) ≫ G.unmop.toFunctor.map f
        simp
      strip_app x a b (e : a ⟶ F.unmop.toFunctor.obj b) := by
        change (x ⊴ₗ e ≫ μₗ F.unmop.toFunctor x b) ≫ _ =
          x ⊴ₗ (e ≫ _) ≫ μₗ G.unmop.toFunctor x b
        simp [ModuleEnd.natTrans_μₗ] }
  map_id _ := BoundaryExcitation.Hom.ext <|
    funext₂ fun _ _ => LinearMap.ext fun e => Category.comp_id e
  map_comp _ _ := BoundaryExcitation.Hom.ext <|
    funext₂ fun _ _ => LinearMap.ext fun e => (Category.assoc e _ _).symm

end Published2.BoundaryExcitation
