/-
Tests for the induced modules of equivariant objects, as equivariant modules.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.DeEquivariantization
import Canon.Published2.DeEquivariantization.InducedFree.Sanity
import Canon.Published2.DeEquivariantization.InducedFreeEquivariant

/-!
# Tests for the induced modules of equivariant objects, as equivariant modules

* Without the actions of the group the isomorphism is that of the underlying modules.
* On the summand of `g` it is the isomorphism of the equivariant object for `g`, followed by the
  element of the algebra for the function that is one at `g` and zero elsewhere.
* An example in graded vector spaces.
-/

namespace Published2.DeEquivariantization.InducedFreeEquivariantSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Gauging
open scoped Obj

attribute [local instance] CentralFunctor.tensorCategory

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [IsIdempotentComplete (Equivariant a)]

/-- Without the actions of the group the isomorphism is that of the underlying modules. -/
theorem forget_inducedFreeEquivariantIso (Y : Equivariant a) :
    (Equivariant.forget _).map ((inducedFreeEquivariantIso he).hom.app Y) =
      (inducedFreeIso he).hom.app Y :=
  rfl

/-- The isomorphism on the summand of `g`. -/
theorem ι_inducedFreeEquivariantIso [DecidableEq G] (Y : Equivariant a) (g : G) :
    biproduct.ι (fun g => (a.F g).obj Y.obj) g ≫
        ((inducedFreeEquivariantIso he).hom.app Y).1.hom.1 =
      (Y.u g).hom ≫ (λ_ Y.obj).inv ≫
        e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g (1 : k) : G → k) ▷ Y.obj :=
  InducedFreeSanity.ι_inducedFreeIso he Y g

open groupCohomology in
/-- In graded vector spaces, the isomorphism without the actions of the group. -/
theorem forget_inducedFreeEquivariantIso_vecG
    (S : BraidedGCrossed ℚ ℤˣ (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)))
    [IsIdempotentComplete (Equivariant S.action)] (Y : Equivariant S.action) :
    letI := S.equivariantBraidedCategory
    letI := repFunctorBraided S
    letI he := isRepEmbeddingVia_centralFunctor (isRepEmbeddingVia_repFunctor S)
    (Equivariant.forget _).map ((inducedFreeEquivariantIso he).hom.app Y) =
      (inducedFreeIso he).hom.app Y :=
  rfl

end Published2.DeEquivariantization.InducedFreeEquivariantSanity
