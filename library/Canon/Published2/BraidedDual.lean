/-
The evaluation and the coevaluation between a braided tensor category and its braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Scalars
import Canon.Lemmas.Checks.PrTensor.CentralFunctor
import Canon.Lemmas.Links2.PrTensor.ReverseProduct
import Canon.PrTensor.RegularAlgebra
import Canon.Published2.CentralPair

/-!
# The duality between a braided tensor category and its braiding reverse

Let `A` be a braided tensor category in the presentable setting and `Aᵇᵒᵖ` the same tensor category
with the reversed braiding. The braiding gives a braided functor from `A ⊠ Aᵇᵒᵖ` to the Drinfeld
centre of `A`. With it the tensor category `A` is a central algebra in three ways: over `A` and `A`,
the identity 1-morphism of `A`; over `A ⊠ Aᵇᵒᵖ` and `Vect`, the evaluation; and over `Vect` and
`Aᵇᵒᵖ ⊠ A`, the coevaluation. The last two exhibit `Aᵇᵒᵖ` as a dual of `A`.

## Main definitions

* `Published2.BraidedDual.evaluation T`: the evaluation, for a product `T` of `A` and `Aᵇᵒᵖ`.
* `Published2.BraidedDual.coevaluation T`: the coevaluation, for a product `T` of `Aᵇᵒᵖ` and `A`.
-/

universe u

namespace Published2.BraidedDual

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability Links.PrTensor

variable {k : Type u} [Field k] {A P : BrTensCat k}

/-- The functor from pairs of objects of `A` to the Drinfeld centre of `A`, given by the braiding
and its inverse, extends to a braided functor from `A ⊠ Aᵇᵒᵖ`. -/
private theorem exists_functor (T : BrTensCat.Product A A.bop P) :
    ∃ (G : P.carrier ⥤ Center (CentralAlg.regular A).carrier) (_ : G.Braided),
      IsCocontinuousLinear k (G ⋙ Center.forget (CentralAlg.regular A).carrier) ∧
        ∃ e : T.functor ⋙ G ≅ (CentralAlg.regular A).functor, NatTrans.IsMonoidal e.hom :=
  Checks.exists_braided_of_centralAlg T (CentralAlg.regular A)

/-- The canonical functor from `A ⊠ Aᵇᵒᵖ` to the Drinfeld centre of `A`. -/
private noncomputable def functor (T : BrTensCat.Product A A.bop P) :
    P.carrier ⥤ Center (CentralAlg.regular A).carrier :=
  (exists_functor T).choose

/-- The canonical functor is braided. -/
private noncomputable instance (T : BrTensCat.Product A A.bop P) : (functor T).Braided :=
  (exists_functor T).choose_spec.choose

/-- There is a braided functor `V ↦ V ⊗ 𝟙` from vector spaces to the Drinfeld centre of `A`, with
values that centralize the whole centre. -/
private theorem exists_scalar (A : BrTensCat k) :
    ∃ (S : (BrTensCat.vect k).carrier ⥤ Center (CentralAlg.regular A).carrier) (_ : S.Braided),
      IsCocontinuousLinear k (S ⋙ Center.forget (CentralAlg.regular A).carrier) ∧
        ∀ Z V, TensorCat.Centralize Z (S.obj V) :=
  ⟨(scalarFunctor A).functor,
    { toMonoidal := (scalarFunctor A).monoidal, braided := scalarFunctor_braided A },
    (scalarFunctor A).isCocontinuousLinear, (scalarFunctor A).centralize⟩

/-- The functor from vector spaces to the Drinfeld centre of `A`. -/
private noncomputable def scalar (A : BrTensCat k) :
    (BrTensCat.vect k).carrier ⥤ Center (CentralAlg.regular A).carrier :=
  (exists_scalar A).choose

/-- The functor from vector spaces is braided. -/
private noncomputable instance : (scalar A).Braided :=
  (exists_scalar A).choose_spec.choose

/-- The functor from vector spaces is braided for the inverse symmetry. -/
@[instance_reducible]
private noncomputable def scalarBraided (A : BrTensCat k) :
    @Functor.Braided (BrTensCat.vect k).bop.carrier _ _ _ _ _ _ _ (scalar A) where
  toMonoidal := inferInstanceAs (scalar A).Monoidal
  braided V W := (congrArg (_ ≫ (scalar A).map ·) (vect_braiding_inv V W)).trans
    (Functor.LaxBraided.braided (F := scalar A) V W)

/-- The evaluation of the duality between a braided tensor category `A` and its braiding reverse:
the tensor category `A` as a central algebra over `A ⊠ Aᵇᵒᵖ` and `Vect`, with the canonical functor
from `A ⊠ Aᵇᵒᵖ` to its Drinfeld centre, `a ⊠ a' ↦ (a, β_{a,-}) ⊗ (a', β_{-,a'}⁻¹)`.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.59 -/
@[reducible]
noncomputable def evaluation (T : BrTensCat.Product A A.bop P) :
    CentralAlg P (BrTensCat.vect k) :=
  @CentralPair.centralAlg k _ P (BrTensCat.vect k) (CentralAlg.regular A).toTensCat (functor T)
    (scalar A) _ (scalarBraided A) (exists_functor T).choose_spec.choose_spec.1
    (exists_scalar A).choose_spec.choose_spec.1
    fun _ V => (exists_scalar A).choose_spec.choose_spec.2 _ V

/-- The coevaluation of the duality between a braided tensor category `A` and its braiding reverse:
the tensor category `A` as a central algebra over `Vect` and `Aᵇᵒᵖ ⊠ A`, with the same functor to
its Drinfeld centre.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.59 -/
@[reducible]
noncomputable def coevaluation (T : BrTensCat.Product A.bop A P) :
    CentralAlg (BrTensCat.vect k) P :=
  CentralPair.centralAlg (A := BrTensCat.vect k) (B := P) (CentralAlg.regular A).toTensCat
    (scalar A) (functor (A := A) (bopProduct T)) (exists_scalar A).choose_spec.choose_spec.1
    (exists_functor (A := A) (bopProduct T)).choose_spec.choose_spec.1
    fun V _ => ((exists_scalar A).choose_spec.choose_spec.2 _ V).symm

end Published2.BraidedDual
