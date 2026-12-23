/-
The central functor from the representations of a group to an equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.TensorCat.Gauging.RepEmbedding

/-!
# An equivariantization as a tensor category over the representations

Let a group `G` act on a linear monoidal category `C`. The category of equivariant objects is a
tensor category over the representations of `G`: a representation `V` goes to `V ⊗ 𝟙`, and this
object is exchanged with every equivariant object in the obvious way.

## Main definitions

* `Published5.IsRepCentralFunctor Φ e`: the central functor `Φ` is `V ↦ V ⊗ 𝟙`.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}

/-- The central functor `Φ` from the finite dimensional representations of `G` to the
equivariantization of `C` is the functor `V ↦ V ⊗ 𝟙` that makes the equivariantization a tensor
category over the representations. The linear maps `e_V` from `V` to the morphisms `𝟙 ⟶ V ⊗ 𝟙`
exhibit it:

* the functor under `Φ` is `V ↦ V ⊗ 𝟙`, with the action of `G` on `V` as equivariant structure;
* the half-braiding `(V ⊗ 𝟙) ⊗ Y ≅ Y ⊗ (V ⊗ 𝟙)` exchanges the vectors of `V` with `Y`: it takes
  `e_V x ⊗ Y` to `Y ⊗ e_V x`.

Convention: the functor is given by its universal property, with the maps `e_V` as data. It is unique up to isomorphism (`IsRepCentralFunctor.exists_iso`), and exists when `C` has finite direct sums and its tensor product and the action are linear (`exists_isRepCentralFunctor`). `G`, `k` and `C` are arbitrary.

See more: dgno-braided-fusion-i p.39 -/
structure IsRepCentralFunctor (Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T))
    (e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
      (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)) : Prop where
  /-- The functor to the equivariantization is `V ↦ V ⊗ 𝟙`, with vectors `e_V`. -/
  isRepEmbeddingVia :
    Equivariant.IsRepEmbeddingVia (Φ.toFunctor ⋙ Center.forget (Equivariant T)) e
  /-- The half-braiding exchanges the vectors with the objects. -/
  whiskerRight_halfBraiding (V : Rep.FinDim k G) (x : V.obj.V) (Y : Equivariant T) :
    e V x ▷ Y.obj ≫ ((Φ.toFunctor.obj V).2.β Y).hom.1 =
      (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e V x

end Published5
