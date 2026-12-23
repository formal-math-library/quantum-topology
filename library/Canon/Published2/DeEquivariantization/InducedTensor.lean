/-
The tensor structure of the induced modules over the algebra of functions on a group.
-/
import Canon.Lemmas.Links2.DeEquivariantization.RegularModule

/-!
# The tensor structure of the induced modules

Let a finite group `G` act on a linear monoidal category `C`. The functor that sends an object of
`C` to its induced module, a module over the algebra `A` of functions on `G` in the
equivariantization of `C`, is a tensor functor from `C` to the de-equivariantization of its
equivariantization.

## Main definitions

* `Published2.DeEquivariantization.regularIso he`: the module `A` is induced from the unit object.
* `Published2.DeEquivariantization.inducedTensorIso he hβ X Y`: the tensor product over `A` of the
  modules induced from `X` and `Y` is induced from `X ⊗ Y`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (δ)

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] {a : GroupAction G C}
  [∀ g, (a.F g).Linear k]

/-- The isomorphism from the algebra `A` of functions on the finite group `G`, as a module over
itself, to the module induced from the unit object of `C`, the sum of the translates `T_g 𝟙 ≅ 𝟙`. It
sends the unit of `A` to the family of the units, so a function `f` to the family with the component
`f g` at `g`.

The functor `F` with the maps `e` is `V ↦ V ⊗ 𝟙` from the representations of `G` to the
equivariantization of `C`, and `A` is the image of the regular algebra.

See more: dgno-braided-fusion-i p.41 -/
def regularIso {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia F e) :
    Mod.regular (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X ≅ inducedModule he (𝟙_ C) :=
  letI f := ofElement (inducedModule he (𝟙_ C)) (ε (Induction.toEquivariant a))
  haveI : IsIso f := isIso_regularHom he
  asIso f

variable [MonoidalPreadditive C] [IsIdempotentComplete (Equivariant a)]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  (hβ : ∀ (Y : Equivariant a) f, e (Rep.FinDim.regularAlgebraMon k G).X f ▷ Y.obj ≫
    (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f)

/-- The isomorphism `F X ⊗_A F Y ≅ F (X ⊗ Y)` for the modules `F X` over the algebra `A` of
functions on a finite group `G` that are induced from the objects `X` of a linear monoidal category
`C` with an action of `G`.

Both modules are the sum over `G` of the objects `T_g X ⊗ T_g Y ≅ T_g (X ⊗ Y)`: the inverse
isomorphism sends `T_g (X ⊗ Y)` to the class of `T_g X ⊗ T_g Y` in the tensor product over `A`.

The central functor `T` is `V ↦ V ⊗ 𝟙` from the representations of `G` to the equivariantization of
`C`, with the half-braidings that exchange the vectors of `V` with the objects; `hβ` says so for the
vectors of `A`, the functions.

See more: dgno-braided-fusion-i p.41
Convention: idempotents have to split only in the equivariantization of `C`; the source has `C` Karoubian. -/
def inducedTensorIso (X Y : C) :
    inducedObject he X ⊗ inducedObject he Y ≅ inducedObject he (X ⊗ Y) :=
  letI d : (Induction.toEquivariant a).obj (X ⊗ Y) ⟶
      (Induction.toEquivariant a).obj X ⊗ (Induction.toEquivariant a).obj Y :=
    ⟨biproduct.desc fun g => δ (a.F g) X Y ≫ (biproduct.ι (fun g => (a.F g).obj X) g ⊗ₘ
      biproduct.ι (fun g => (a.F g).obj Y) g), map_diagonalMap a X Y⟩
  letI f : inducedObject he (X ⊗ Y) ⟶ inducedObject he X ⊗ inducedObject he Y :=
    Mod.Hom.mk' (d ≫ μ (Mod.forget T.regularAlgebra.X) (inducedObject he X) (inducedObject he Y))
      (smul_diagonalClass he T.tensorCategory_spec.1 X Y)
  haveI : IsIso f.hom := isIso_diagonalClass he hβ T.tensorCategory_spec.1 X Y
  haveI : IsIso f := isIso_of_isIso_hom f
  (asIso f).symm

end Published2.DeEquivariantization

end
