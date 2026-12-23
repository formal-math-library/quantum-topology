import Canon.Published2.DeEquivariantization.InducedTranslation

/-!
# Tests for induced modules and the action of the group

* The isomorphism sends the summand `T_h (T_g X)` to the summand `T_{hg} X`.
-/

namespace Published2.DeEquivariantization.InducedTranslationTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C]

/-- The isomorphism sends the summand `T_h (T_g X)` to the summand `T_{hg} X`. -/
theorem ι_inducedTranslation (g h : G) (X : C) :
    biproduct.ι (fun h => (a.F h).obj ((a.F g).obj X)) h ≫
        ((inducedTranslation he g).hom.app X).hom.1 =
      (a.γ h g).hom.app X ≫ biproduct.ι (fun h => (a.F h).obj X) (h * g) :=
  ι_sumTranslation a.toCategoryGroupAction g h X

end Published2.DeEquivariantization.InducedTranslationTest
