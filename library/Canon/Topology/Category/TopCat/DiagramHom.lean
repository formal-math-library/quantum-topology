import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Category.TopCat.Basic

universe u u₁ v₁

open CategoryTheory Opposite

namespace TopCat

variable {I : Type u₁} [Category.{v₁} I]

/-- For a diagram of spaces `X : I → Top`, the functor `Hom(X, −) : Top → Top^{Iᵒᵖ}` sending a
space `Z` to the contravariant diagram `i ↦ Top(X i, Z)` of mapping spaces (continuous maps with
the compact-open topology); a morphism `i → j` acts by precomposition with `X i → X j`, a map
`Z → Z'` by postcomposition. Dugger asserts it is right adjoint to `X ⊗ (−)`; in `Top` this
holds when every `X i` is locally compact (exponential law), recorded as a characterisation.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-con-the-functor-hom-x-right-adjoint-to-x. -/
@[simps]
def diagramHom (X : I ⥤ TopCat.{u}) : TopCat.{u} ⥤ Iᵒᵖ ⥤ TopCat.{u} where
  obj Z :=
    { obj i := TopCat.of C(X.obj i.unop, Z)
      map f := ofHom ⟨fun g => g.comp (X.map f.unop).hom, ContinuousMap.continuous_precomp _⟩
      map_id i := by
        ext g x
        simp only [unop_id, CategoryTheory.Functor.map_id, TopCat.hom_id,
          ContinuousMap.comp_id, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
          ContinuousMap.id_apply]
      map_comp f g := by
        ext h x
        simp only [unop_comp, Functor.map_comp, TopCat.hom_comp, ConcreteCategory.hom_ofHom,
          ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.comp_assoc] }
  map h :=
    { app i := ofHom ⟨fun g => h.hom.comp g, ContinuousMap.continuous_postcomp _⟩
      naturality i j f := by
        ext g x
        simp only [TopCat.hom_comp, ConcreteCategory.hom_ofHom, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.comp_assoc] }
  map_id Z := by
    ext i g x
    simp only [TopCat.hom_id, ContinuousMap.id_comp, ConcreteCategory.hom_ofHom,
      ContinuousMap.coe_mk, NatTrans.id_app, ContinuousMap.id_apply]
  map_comp f g := by
    ext i h x
    simp only [TopCat.hom_comp, ContinuousMap.comp_assoc, ConcreteCategory.hom_ofHom,
      ContinuousMap.coe_mk, ContinuousMap.comp_apply, NatTrans.comp_app]

end TopCat
