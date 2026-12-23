import Canon.TensorCat.SolvableProperties.Statements
import Canon.Lemmas.DeligneProduct.Solvable.Assembly
import Canon.Lemmas.Ostrik.Bridge
import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.Solvable.Invertible
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion
import Canon.Lemmas.TensorCat.EquivariantFusion.Solvable
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.SolvableExtension
import Canon.Lemmas.TensorCat.SolvableGroup
import Canon.Lemmas.TensorCat.SolvableQuotient
import Canon.Lemmas.TensorCat.SolvableSubcategory.Induction

/-!
# Properties of solvable fusion categories: proof

Proof of the statement of `Canon.TensorCat.SolvableProperties.Statements`. Each of the eight
clauses is a theorem of its own:

* extensions by solvable groups: `TensorCat.IsSolvable.of_isFaithfulExtension`;
* equivariantizations by solvable groups: `TensorCat.Equivariant.isFusion`,
  `TensorCat.Equivariant.isSolvable`;
* categorical Morita equivalence: `TensorCat.IsSolvable.of_isMoritaEquivalent`;
* Deligne products: `TensorCat.IsDeligneProduct.isFusion_and_isSolvable`;
* fusion subcategories: `TensorCat.isSolvable_fullSubcategory`;
* components of quotients: `TensorCat.isSolvable_component_of_isQuotient`;
* graded vector spaces and representations of a finite group:
  `TensorCat.isSolvable_vecG_iff_and_isSolvable_fdRep_iff`;
* a non-trivial invertible object: `TensorCat.exists_isInvertible_of_isSolvable`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u v₁ u₁

-- The file of the statement does not import `Mathlib.Algebra.Category.ModuleCat.Algebra`, whose
-- instance `ModuleCat.linearOverField` would here be found first for the linear structure of
-- the category of vector spaces, so that the type below would differ from that of the statement
-- by the unfolding of an instance. The instance that the statement uses is put first again.
attribute [local instance 1100] ModuleCat.instLinear

/-- **Properties of solvable fusion categories.** Over an algebraically closed field of
characteristic zero the class of solvable fusion categories is stable under extensions and
equivariantizations by finite solvable groups, categorical Morita equivalence, Deligne
products, fusion subcategories and components of quotients; the categories `Vec_G^ω` and
`Rep(G)` of a finite group `G` are solvable exactly when `G` is; and a solvable fusion
category other than the category of vector spaces has an invertible object that is not the
unit object.

Route: Each clause is proved from the definition (a solvable category is categorically Morita
equivalent to a cyclically nilpotent one), with Morita equivalence carried by algebras: by Ostrik's
theorem, `TensorCat.exists_isSpecialFrobenius_isTensorEquivalent_bimodCat` (for Theorem 7.10.1 with
Remark 7.12.5), the dual of a fusion category with respect to an exact module category is the
category of bimodules over a connected special Frobenius algebra, so a fusion category is solvable
exactly when it has an algebra whose bimodules are cyclically nilpotent
(`TensorCat.hasSolvableAlgebra_of_isSolvable`, `TensorCat.isSolvable_of_hasSolvableAlgebra`).
Proposition 9.8.4, to whose proof the published proof of (i) refers, is not used as a statement; its
steps are these. Morita equivalence, obvious in the published proof:
`TensorCat.IsSolvable.of_isMoritaEquivalent`, from the transitivity of Morita equivalence in the
form `TensorCat.HasSolvableAlgebra.of_bimodCat` (for Proposition 7.12.18). Its symmetry
(`TensorCat.IsMoritaEquivalent.symm_of_isFusion`, for Theorem 7.12.11) serves the alternative below;
departure: it is the theorem of Eilenberg and Watts with the two algebras exchanged
(`TensorCat.BimodCatB.isTensorEquivalent_mop_moduleEnd_leftModule`), not the double centraliser
computation. Extensions: `TensorCat.IsSolvable.of_isFaithfulExtension`, with Lemma 9.8.3 in the form
`TensorCat.HasSolvableAlgebra.of_grading`; departure: the lemma is applied to cyclic groups only, a
solvable group being reached by induction on its order (`TensorCat.IsSolvable.of_grading_of_card`),
and the grading need not be faithful (`TensorCat.IsSolvable.of_grading`). Equivariantizations:
`TensorCat.Equivariant.isFusion` and `TensorCat.Equivariant.isSolvable`, with
`TensorCat.Equivariant.exists_grading_bimodCat` for Example 7.12.25; departure: no crossed product
is formed, its place is taken by the bimodules over the algebra of functions on the group
(`TensorCat.Equivariant.funAlg`), which are graded by the group
(`TensorCat.Equivariant.bimodGrading`) with trivial component the category acted on
(`TensorCat.Equivariant.isTensorEquivalent_component_one`). Deligne products, obvious in the
published proof: `TensorCat.IsDeligneProduct.isFusion_and_isSolvable`, from
`TensorCat.isMultiplicativeDeligneProduct_deligneBimod` (the bimodules over the product of two
algebras are a Deligne product of the two categories of bimodules) and
`TensorCat.IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct`; departure: no Deligne product
is constructed, the clause holds for every functor with the property `TensorCat.IsDeligneProduct`,
and that the product is a fusion category is proved (`TensorCat.IsDeligneProduct.isFusion`). The
alternative that the published proofs of (ii) and (iii) use, an extension or an equivariantization
by a cyclic group of prime order, is `TensorCat.IsSolvable.exists_grading_or_galoisPresentation`: a
solvable fusion category other than the vector spaces has a faithful grading by a group of prime
order with solvable trivial component, or a Galois presentation (`TensorCat.HasGaloisPresentation`),
being the category of bimodules over the sum of the powers of an invertible object of generating
degree in such a graded category; departure: no equivariantization is formed, and the functor
forgetting the equivariant structure, with the subcategory of representations of the cyclic group,
is replaced by the restriction functor and the invertible bimodule of
`TensorCat.BimodCatB.exists_res_of_galois`. Fusion subcategories:
`TensorCat.isSolvable_fullSubcategory`; departure from Proposition 9.7.9 and the reduction by duals
of the proof of Proposition 9.8.4: no dual of the subcategory is formed, the proof is an induction
on a bound for the Frobenius–Perron dimension (`TensorCat.isHereditarilySolvable_of_FPdimCat_lt`)
through the alternative, with `TensorCat.IsHereditarilySolvable.of_grading` for a graded category
and `TensorCat.IsHereditarilySolvable.bimodCat_of_galois` for a Galois presentation. Components of
quotients: `TensorCat.isSolvable_component_of_isQuotient`; in place of the easy fact of the
published proof, that a component in a quotient of a cyclically nilpotent category is cyclically
nilpotent, the proof uses `TensorCat.IsCyclicallyNilpotent.fullSubcategory_retractImage` (the
retracts of the values of an additive functor out of a cyclically nilpotent fusion category that
preserves the unit object, and tensor products up to retracts, form a cyclically nilpotent fusion
subcategory); departure: no reduction to subcategories by duals, the algebra is carried along the
surjective functor and cut down by a primitive idempotent to a corner algebra in the component
(`TensorCat.HasSolvableAlgebra.component`, `TensorCat.Corner`). Clause (ii):
`TensorCat.isSolvable_vecG_iff_and_isSolvable_fdRep_iff`; for a solvable group the graded vector
spaces are cyclically nilpotent (`TensorCat.VecG.isCyclicallyNilpotent_of_isSolvable`), and the
representations are Morita equivalent to them through the fibre functor
(`TensorCat.isExactModuleCategory_fiber`, `TensorCat.isTensorEquivalent_vecG_mop_moduleEnd_fdRep`);
departure: the converse is proved for the graded vector spaces
(`TensorCat.isSolvable_of_isSolvable_vecG`) and carried to the representations by Morita invariance,
no centre is formed, and instead of passing to the quotient by the centre and to a normal subgroup
of prime index, the group of isomorphism classes of invertible objects of a solvable fusion category
is shown to be solvable (`TensorCat.IsSolvable.isSolvable_units_skeleton`, by induction through the
alternative), the group being a subgroup of it (`TensorCat.VecG.isGroupOfSimples_single`). Clause
(iii): `TensorCat.exists_isInvertible_of_isSolvable`, by the induction of the published proof, run
on a bound for the Frobenius–Perron dimension (`TensorCat.exists_isInvertible_of_isSolvable_of_lt`)
through the alternative; when the trivial component of a grading is the vector spaces the category
is not shown to be pointed, only a simple object of another degree to be invertible
(`TensorCat.Grading.exists_isInvertible_of_FPdimCat_component_one`); for a Galois presentation the
invertible object is the invertible bimodule of `TensorCat.BimodCatB.exists_res_of_galois`, in place
of the representations of the cyclic group inside an equivariantization. -/
theorem isSolvable_properties_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (G : Type u) [Group G] [Finite G] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
        [Linear k C] [MonoidalCategory C] [IsFusion k C] (D : Type u₁) [Category.{v₁} D]
        [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] (γ : Grading G C),
        Group.IsSolvable G → IsFaithfulExtension k γ D → IsSolvable k D →
          IsSolvable k C) ∧
    (∀ (G : Type u) [Group G] [Finite G] (D : Type u₁) [Category.{v₁} D] [Preadditive D]
        [Linear k D] [MonoidalCategory D] [IsFusion k D] (T : GroupAction G D)
        [∀ g, (T.F g).Additive] [∀ g, (T.F g).Linear k],
        Group.IsSolvable G → IsSolvable k D →
          IsFusion k (Equivariant T) ∧ IsSolvable k (Equivariant T)) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (D : Type u₁) [Category.{v₁} D] [Preadditive D] [Linear k D]
        [MonoidalCategory D] [IsFusion k D],
        IsMoritaEquivalent k C D → IsSolvable k D → IsSolvable k C) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (D : Type u₁) [Category.{v₁} D] [Preadditive D] [Linear k D]
        [MonoidalCategory D] [IsFusion k D] (E : Type u₁) [Category.{v₁} E] [Preadditive E]
        [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
        (T : C × D ⥤ E) [T.Monoidal],
        IsDeligneProduct k T → IsSolvable k C → IsSolvable k D →
          IsFusion k E ∧ IsSolvable k E) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (P : ObjectProperty C) [IsFusionSubcategory k P],
        IsSolvable k C → IsFusion k P.FullSubcategory ∧ IsSolvable k P.FullSubcategory) ∧
    (∀ (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [IsFusion k C] (Q : Type u₁) [Category.{v₁} Q] [Preadditive Q] [Linear k Q]
        [MonoidalCategory Q] [IsMultifusion k Q] (U : Q) (R : Retract U (𝟙_ Q)),
        IsSolvable k C → IsQuotient k C Q → Simple U →
          IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
            IsSolvable k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) ∧
    (∀ (G : Type u) [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ),
        (IsSolvable k (VecG k ω) ↔ Group.IsSolvable G) ∧
          (IsSolvable k (FDRep k G) ↔ Group.IsSolvable G)) ∧
    (∀ (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
        [IsFusion k A],
        IsSolvable k A → ¬ IsTensorEquivalent k A (FGModuleCat k) →
          ∃ X : A, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ A)) :=
  ⟨fun G _ _ C _ _ _ _ _ D _ _ _ _ _ _ hG hext hD => IsSolvable.of_isFaithfulExtension k hG hext hD,
    fun G _ _ D _ _ _ _ _ T _ _ hG hD =>
      ⟨Equivariant.isFusion k T, Equivariant.isSolvable k T hG hD⟩,
    fun C _ _ _ _ _ D _ _ _ _ _ h hD => IsSolvable.of_isMoritaEquivalent k h hD,
    fun C _ _ _ _ _ D _ _ _ _ _ E _ _ _ _ _ _ T _ hT hC hD =>
      IsDeligneProduct.isFusion_and_isSolvable k C D E T hT hC hD,
    fun C _ _ _ _ _ P _ hC => isSolvable_fullSubcategory k C P hC,
    fun C _ _ _ _ _ Q _ _ _ _ _ U R hC hQ hU => by
      obtain ⟨𝒜, _, _, _, _, h𝒜, e𝒜⟩ :=
        exists_small_isFusion_isTensorEquivalent.{u, v₁, max u₁ v₁} k C
      exact isSolvable_component_of_isQuotient k R e𝒜
        (hasSolvableAlgebra_of_isSolvable.{u, v₁, u₁} k C 𝒜 e𝒜.symm hC) hQ hU,
    fun G _ _ ω => isSolvable_vecG_iff_and_isSolvable_fdRep_iff k G ω,
    fun A _ _ _ _ _ hA hvec => exists_isInvertible_of_isSolvable k A hA hvec⟩

end TensorCat
