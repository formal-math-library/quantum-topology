/-
The induced modules of equivariant objects, as equivariant modules.
-/
import Canon.Published2.DeEquivariantization.FreeEquivariant
import Canon.Published2.DeEquivariantization.InducedEquivariant
import Canon.Published2.DeEquivariantization.InducedFree
import Canon.Published2.EquivariantFunctor.Equivariantization

/-!
# The induced modules of equivariant objects, as equivariant modules

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization `C^G`. Induction is a `G`-equivariant functor from `C` to
the `A`-modules, so it takes equivariant objects to equivariant modules. The equivariant module of
an equivariant object `Y` is the free module `A ⊗ Y`, on which `G` acts by right translation.

## Main definition

* `Published2.DeEquivariantization.inducedFreeEquivariantIso he`: this isomorphism of functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonObj
open scoped Obj

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

open FreeModule

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C]

private theorem lift_diagonalAction_comp [HasFiniteBiproducts C] {S : CategoryGroupAction G C}
    (Y : EquivariantObject S) (g : G) {A : C} {v : G → (A ⟶ 𝟙_ C)} {r : A ⟶ A}
    (hr : ∀ h, r ≫ v h = v (h * g)) :
    (A ◁ biproduct.lift (fun h => (Y.u h).inv) ≫ diagonalAction (fun h => (S.F h).obj Y.obj) v) ≫
        (sumTranslation S g Y.obj).inv ≫ biproduct.map (fun h => (S.F h).map (Y.u g).hom) =
      r ▷ Y.obj ≫ A ◁ biproduct.lift (fun h => (Y.u h).inv) ≫
        diagonalAction (fun h => (S.F h).obj Y.obj) v := by
  have h1 (h : G) : A ◁ biproduct.lift (fun h => (Y.u h).inv) ≫
      diagonalAction (fun h => (S.F h).obj Y.obj) v ≫ biproduct.π _ h =
        v h ▷ Y.obj ≫ (λ_ Y.obj).hom ≫ (Y.u h).inv := by
    rw [diagonalAction, biproduct.lift_π, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, biproduct.lift_π, MonoidalCategory.tensorHom_def, Category.assoc,
      leftUnitor_naturality]
  refine biproduct.hom_ext _ _ fun h => ?_
  have h2 : (sumTranslation S g Y.obj).inv ≫
      biproduct.π (fun h => (S.F h).obj ((S.F g).obj Y.obj)) h =
        biproduct.π (fun h => (S.F h).obj Y.obj) (h * g) ≫ (S.γ h g).inv.app Y.obj := by
    rw [Iso.inv_comp_eq, reassoc_of% sumTranslation_π S g h Y.obj]
    simp
  have h3 : (Y.u (h * g)).inv ≫ (S.γ h g).inv.app Y.obj ≫ (S.F h).map (Y.u g).hom =
      (Y.u h).inv := by
    rw [← cancel_mono (Y.u h).hom, Category.assoc, Category.assoc, ← Y.comm]
    simp
  rw [Category.assoc, Category.assoc, Category.assoc, biproduct.map_π, reassoc_of% h2,
    reassoc_of% h1, h3, Category.assoc, Category.assoc, h1, ← comp_whiskerRight_assoc, hr]

variable [Linear k C] {a : GroupAction G C}
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)

/-- The value at `h` of the right translate of a function by `g` is the value at `h * g`. -/
private theorem regularTranslation_comp_value (g h : G) :
    (T.regularTranslation g).hom.1 ≫ value he h = value he (h * g) := by
  refine (he.2.1 (Rep.FinDim.regularAlgebraMon k G).X _).1 (LinearMap.ext fun f => ?_)
  have h1 := congrArg (· ≫ value he h) (he.1 _ _ (Rep.FinDim.regularAlgebraTranslation k G g).hom f)
  exact (Category.assoc _ _ _).symm.trans (h1.symm.trans ((comp_value he h _).trans
    (comp_value he (h * g) f).symm))

variable [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [IsIdempotentComplete (Equivariant a)]

private theorem isHom_inducedFreeIso (Y : Equivariant a) :
    Equivariant.IsHom ((freeEquivariant T).obj Y)
      ((EquivariantObject.equivalenceEquivariant T.deEquivAction).inverse.obj
        ((inducedEquivariant he).mapObj
          ((EquivariantObject.equivalenceEquivariant a).functor.obj Y)))
      ((inducedFreeIso he).app Y).inv := fun g =>
  Mod.hom_ext _ _ (Equivariant.hom_ext (lift_diagonalAction_comp
    ((EquivariantObject.equivalenceEquivariant a).functor.obj Y) g
      (regularTranslation_comp_value he g)))

/-- Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization `C^G`. The induced modules are a `G`-equivariant functor
from `C` to the `A`-modules, so they give a functor from `C^G` to the equivariant `A`-modules. This
is the canonical isomorphism from that functor to the functor of free modules `Y ↦ A ⊗ Y`, on which
`G` acts by right translation of functions. Without the actions of `G` it is `inducedFreeIso`.

See more: standard notion (Drinfeld, Gelaki, Nikshych and Ostrik, On braided fusion categories I, §4.2.6) -/
def inducedFreeEquivariantIso :
    (EquivariantObject.equivalenceEquivariant a).functor ⋙
        (inducedEquivariant he).equivariantization ⋙
          (EquivariantObject.equivalenceEquivariant T.deEquivAction).inverse ≅
      freeEquivariant T :=
  (NatIso.ofComponents
    (fun Y => Equivariant.isoMk ((inducedFreeIso he).app Y).symm (isHom_inducedFreeIso he Y))
    fun f => Equivariant.hom_ext ((inducedFreeIso he).inv.naturality f)).symm

end Published2.DeEquivariantization
