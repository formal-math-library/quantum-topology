/-
The chain algebra of a simplicial monoid.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.ShuffleMap
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Chains on a simplicial monoid

The simplicial chains on a simplicial monoid `E` form a differential graded algebra with the
Pontryagin product: the product of two simplices is the image in `E` of their shuffle product, a
chain on `E × E`, and the unit is the vertex `1`.  For a simplicial group of families of
homeomorphisms it is the composition of families.

## Main definitions

* `StatementNotions.SimplicialMonoid.chainAlgebra R`: the chain algebra, as a functor.

## Main results

* `StatementNotions.SimplicialMonoid.pontryaginProduct_assoc`,
  `StatementNotions.SimplicialMonoid.unitVertex_pontryaginProduct`,
  `StatementNotions.SimplicialMonoid.pontryaginProduct_unitVertex`: the laws of an algebra.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open ChainFactorization ChainFactorization.EilenbergZilber

universe v u

noncomputable section

namespace StatementNotions.SimplicialMonoid

open ChainPairing

/-- The simplicial set beneath a simplicial monoid, in a universe that may be larger. -/
abbrev simplices : SimplicialObject MonCat.{v} ⥤ SSet.{max v u} :=
  (SimplicialObject.whiskering _ _).obj (MonCat.uliftFunctor.{u} ⋙ forget MonCat)

/-- The product of simplices. -/
abbrev simplicesMonoid (E : SimplicialObject MonCat.{v}) (n : SimplexCategoryᵒᵖ) :
    Monoid ((simplices.{v, u}.obj E).obj n) :=
  inferInstanceAs (Monoid (ULift.{u} (E.obj n)))

attribute [local instance] simplicesMonoid

/-- Simplicial operators are multiplicative. -/
theorem simplices_map_mul (E : SimplicialObject MonCat.{v}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (σ τ : (simplices.{v, u}.obj E).obj m) :
    (simplices.obj E).map θ (σ * τ) = (simplices.obj E).map θ σ * (simplices.obj E).map θ τ :=
  ULift.ext _ _ (map_mul (E.map θ).hom σ.down τ.down)

/-- Simplicial operators keep the unit. -/
theorem simplices_map_one (E : SimplicialObject MonCat.{v}) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) : (simplices.{v, u}.obj E).map θ 1 = 1 :=
  ULift.ext _ _ (map_one (E.map θ).hom)

/-- The multiplication of simplices, as a map of simplicial sets. -/
def multiplication (E : SimplicialObject MonCat.{v}) :
    simplices.{v, u}.obj E ⊗ simplices.obj E ⟶ simplices.obj E where
  app _ := ↾fun x => x.1 * x.2
  naturality _ _ θ := by
    ext x
    exact (simplices_map_mul E θ x.1 x.2).symm

variable (R : Type (max v u)) [CommRing R]

/-- The **Pontryagin product** of chains on a simplicial monoid: the shuffle product, followed by the
multiplication of simplices. -/
def pontryaginProduct (E : SimplicialObject MonCat.{v}) :
    (simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R) ⊗
        (simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R) ⟶
      (simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R) :=
  shuffleMap.{max v u} R (simplices.{v, u}.obj E) (simplices.{v, u}.obj E) ≫
    SSet.chainComplexMap (multiplication.{v, u} E) (ModuleCat.of R R)

/-- The product of chains is the pairing that the multiplication of simplices induces. -/
theorem pontryaginProduct_eq (E : SimplicialObject MonCat.{v}) :
    pontryaginProduct.{v, u} R E =
      ezHom R (fun _ σ τ => σ * τ) fun θ => simplices_map_mul.{v, u} E θ.op :=
  shuffleMap_comp R (multiplication.{v, u} E) _ _ fun _ _ _ => rfl

/-- The vertex `1`, as a chain map out of the unit complex. -/
def unitVertex (E : SimplicialObject MonCat.{v}) :
    𝟙_ (ChainComplex (ModuleCat.{max v u} R) ℕ) ⟶
      (simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R) :=
  unitHom (simplexChain R (n := 0) 1)

/-- The vertex `1` is a left unit of the Pontryagin product. -/
theorem unitVertex_pontryaginProduct (E : SimplicialObject MonCat.{v}) :
    unitVertex R E ▷ _ ≫ pontryaginProduct R E = (λ_ _).hom := by
  rw [pontryaginProduct_eq]
  exact (ezHom_vertex_left R _ (fun θ => simplices_map_mul E θ.op) _ (𝟙 _) fun _ θ τ => by
    rw [simplices_map_one, one_mul]; rfl).trans
      ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- The vertex `1` is a right unit of the Pontryagin product. -/
theorem pontryaginProduct_unitVertex (E : SimplicialObject MonCat.{v}) :
    _ ◁ unitVertex R E ≫ pontryaginProduct R E = (ρ_ _).hom := by
  rw [pontryaginProduct_eq]
  exact (ezHom_vertex_right R _ (fun θ => simplices_map_mul E θ.op) _ (𝟙 _) fun _ θ τ => by
    rw [simplices_map_one, mul_one]; rfl).trans
      ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- The Pontryagin product is associative. -/
theorem pontryaginProduct_assoc (E : SimplicialObject MonCat.{v}) :
    let C := (simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R)
    pontryaginProduct R E ▷ C ≫ pontryaginProduct R E =
      (α_ C C C).hom ≫ C ◁ pontryaginProduct R E ≫ pontryaginProduct R E := by
  let m := fun (n : ℕ) (σ τ : (simplices.{v, u}.obj E) _⦋n⦌) => σ * τ
  have h := fun {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) => simplices_map_mul.{v, u} E θ.op
  rw [pontryaginProduct_eq]
  exact ezHom_assoc R m m m m h h h h fun _ => mul_assoc

/-- A map of simplicial monoids respects Pontryagin products. -/
theorem pontryaginProduct_naturality {E E' : SimplicialObject MonCat.{v}} (φ : E ⟶ E') :
    pontryaginProduct R E ≫ SSet.chainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R) =
      (SSet.chainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R) ⊗ₘ
        SSet.chainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R)) ≫
          pontryaginProduct R E' := by
  rw [pontryaginProduct_eq, pontryaginProduct_eq]
  exact ezHom_natural R _ (fun θ => simplices_map_mul E θ.op) _ (fun θ => simplices_map_mul E' θ.op)
    _ _ _ fun n σ τ => ULift.ext _ _ (map_mul (φ.app (op ⦋n⦌)).hom σ.down τ.down)

/-- A map of simplicial monoids respects the vertices `1`. -/
theorem unitVertex_naturality {E E' : SimplicialObject MonCat.{v}} (φ : E ⟶ E') :
    unitVertex R E ≫ SSet.chainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R) =
      unitVertex R E' :=
  (unitHom_comp _ _).trans (congrArg unitHom ((chainComplexMap_simplexChain R _ _).trans
    (congrArg (simplexChain R) (ULift.ext _ _ (map_one (φ.app (op ⦋0⦌)).hom)))))

/-- The **chain algebra** of a simplicial monoid `E`, functorial in `E`: the simplicial chains of
`E` with coefficients in `R`, a differential graded algebra with the Pontryagin product, whose unit
is the vertex `1`.  For a simplicial group of families of self-homeomorphisms of a manifold `X`
these are the chains on the homeomorphisms of `X`, multiplied by composition.

See more: morrison-walker-blob-complex p.40
Convention: for any simplicial monoid, such as the source's families of homeomorphisms of one manifold (`X = Y = Z`). Unnormalised, as singular chains are: all simplices are generators, and no other cells. They multiply in the order of `E`: for the source's `μ`, first factor first, take its opposite. The normalised chains are a quasi-isomorphic quotient. In full: chains on the homeomorphisms of one manifold (`X = Y = Z`), for any simplicial monoid; unnormalised, as the source's singular chains; the normalised ones are a quasi-isomorphic quotient. Simplices multiply in the order of `E`; for the source's `μ`, first factor first, take the opposite monoid. -/
def chainAlgebra :
    SimplicialObject MonCat.{v} ⥤ Mon (ChainComplex (ModuleCat.{max v u} R) ℕ) where
  obj E :=
    @Mon.mk _ _ _ ((simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R))
      { one := unitVertex R E
        mul := pontryaginProduct R E
        one_mul := unitVertex_pontryaginProduct R E
        mul_one := pontryaginProduct_unitVertex R E
        mul_assoc := pontryaginProduct_assoc R E }
  map φ := @Mon.Hom.mk' _ _ _ _ _ (SSet.chainComplexMap (simplices.map φ) (ModuleCat.of R R))
    (unitVertex_naturality R φ) (pontryaginProduct_naturality R φ)
  map_id E := Mon.Hom.ext
    (((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).map_id (simplices.obj E))
  map_comp φ ψ := Mon.Hom.ext (((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).map_comp
    (simplices.map φ) (simplices.map ψ))

end StatementNotions.SimplicialMonoid

end
