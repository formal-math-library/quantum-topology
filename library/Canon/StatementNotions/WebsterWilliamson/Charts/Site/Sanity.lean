import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Existence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSystems
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.AdicVariety
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.EquivariantDescent
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Tests of Weil sheaves

* An algebraic quotient stack is the quotient of a scheme by a group scheme, which is an algebraic
  stack. The Weil sheaves are the projective systems of lisse-étale sheaves on the base change of
  this stack to the algebraic closure, with a Frobenius isomorphism.
* The sheaf of level `m` has as its sections those of the Weil sheaf on the charts of level `m`.
* The constructible Weil sheaves on a variety are the constructible `ℓ`-adic sheaves on its base
  change with a Frobenius map, and also the constructible `ℓ`-adic sheaves on the variety itself.
* The constructible Weil sheaves on a quotient stack are the equivariant constructible `ℓ`-adic
  sheaves.
-/

namespace WebsterWilliamson.Charts.Sanity

open AlgebraicGeometry CategoryTheory Bicategory Opposite QuotientStack
open Pseudofunctor.CoGrothendieck

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}

/-- **Weil sheaves are projective systems of lisse-étale sheaves with a Frobenius isomorphism.** An
algebraic quotient stack `S` over a finite field `k` is the quotient of a scheme `X` by a group
scheme `G`. The quotient stack `M` of `X` by `G` is an algebraic stack over `k`. The Weil sheaves on
`S` are equivalent to the projective systems of sheaves on the lisse-étale site of the base change
of `M` to `F`, each with an isomorphism with its inverse image under the Frobenius map. -/
theorem exists_equivalence_lisseEtaleSystem (hS : S.IsAlgebraic) :
    ∃ (G X : Over (Spec (.of k))) (_ : GrpObj G) (_ : ModObj G X) (_ : S.SchemeAction G X)
      (M : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{0, 1})
      (φ : Pseudofunctor.StrongTrans (actionPrestack.{1} G X) M) (_ : IsQuotientStack φ)
      (_ : (forget M).IsAlgebraicStack),
      ∀ (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R],
        Nonempty (WeilSheaf S F R ≌ SheafSystem
          (SmoothOver.topology ((forget M).baseProjection (spec k F)))
          (SmoothOver.map (forget M) (specAut (Chart.frobenius k F).symm)) R) := by
  obtain ⟨G, X, _, _, ⟨_, _⟩, ⟨_, _, _⟩, ⟨P⟩⟩ := (isAlgebraic_iff_exists_schemeAction S).1 hS
  have : IsAffineHom G.hom := inferInstance
  obtain ⟨M, φ, hφ⟩ := exists_isQuotientStack G X
  refine ⟨G, X, _, _, P, M, φ, hφ, hφ.isAlgebraicStack, fun F _ _ _ R _ ↦ ?_⟩
  obtain ⟨e, -⟩ := P.exists_weilSheaf_equivalence hφ F R
  exact ⟨e⟩

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- On the schemes that lift to the space, the sheaf of level `m` has as its sections those of the
Weil sheaf on the charts of level `m`. -/
theorem toSystem_obj (E : WeilSheaf S F R) (m : ℕ) (p : LisseEtale S F) :
    (((toSystem S F R).obj E).obj.a.obj (op m)).obj.obj (op p) = E.obj.obj (op (p.toChart m)) :=
  rfl

variable (ℓ : ℕ)

section Variety

variable (p : ℕ) [Fact p.Prime] [CharP k p] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The `ℓ`-adic sheaf `M` of a constructible Weil sheaf on a variety `X` is its restriction to the
étale site of the base change of `X` to `F`. -/
theorem toFrobeniusPair_obj
    (E : (IsConstructible ℓ : ObjectProperty (WeilSheaf (schemeStack X) F R)).FullSubcategory) :
    ((SmallSite.toFrobeniusPair p X F R ℓ).obj E).obj.a =
      ((toSystem (schemeStack X) F R).obj E.obj).obj.a ⋙ SmallSite.etaleModules X F R :=
  rfl

variable [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)]

variable (F R) in
/-- **Constructible Weil sheaves on a variety.** Let `X` be a variety over a finite field, and let
`F` be an algebraic extension of the field. A constructible Weil sheaf on `X` is a constructible
`ℓ`-adic sheaf `M` on the base change of `X` to `F` with an isomorphism `F* : Fr^* M ≅ M`, where
`Fr` is the Frobenius morphism. -/
theorem isEquivalence_toFrobeniusPair : (SmallSite.toFrobeniusPair p X F R ℓ).IsEquivalence :=
  SmallSite.isEquivalence_toFrobeniusPair p X F R ℓ

variable (F R) in
/-- **Constructible sheaves on a variety and Frobenius maps.** Let `X` be a variety over a finite
field `k`, and let `F` be an algebraic closure of `k`. The constructible `ℓ`-adic sheaves `M₀` on
`X` are equivalent to the constructible Weil sheaves on `X`. The pair `(M, F*)` of the Weil sheaf of
`M₀` is the inverse image of `M₀` with its Frobenius map. -/
theorem exists_equivalence_withFrobenius [IsAlgClosed F] :
    ∃ e : (ellAdicSheaf ℓ R X.left).FullSubcategory ≌
        (IsConstructible ℓ : ObjectProperty (WeilSheaf (schemeStack X) F R)).FullSubcategory,
      Nonempty (e.functor ⋙ SmallSite.toFrobeniusPair p X F R ℓ ≅
        SmallSite.withFrobenius p X F ℓ R) :=
  have : IsAlgClosure k F := ⟨inferInstance, inferInstance⟩
  SmallSite.exists_weilSheaf_equivalence p X F R ℓ

end Variety

variable [S.IsAlgebraic] [IsAlgClosed F]

variable (S F R) in
/-- **Constructible Weil sheaves on a quotient stack are equivariant sheaves.** Let an algebraic
group `G` act on a variety `X` over a finite field `k`. The constructible Weil sheaves on the
quotient stack of `X` by `G` are equivalent to the `G`-equivariant constructible `ℓ`-adic sheaves on
`X`: the constructible `ℓ`-adic sheaves on the simplicial scheme `(G ^ n × X)_n`. On an étale scheme
over `k`, the sections of the equivariant sheaf are the sections of the Weil sheaf on the base
change to `F` that the Frobenius map fixes. -/
theorem exists_equivalence_equivariant :
    ∃ e : (IsConstructible ℓ : ObjectProperty (WeilSheaf S F R)).FullSubcategory ≌
        (SimplicialEtale.IsConstructible (R := R) S.simplicialScheme ℓ).FullSubcategory,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ fixedSections S F R ⋙
        (Functor.whiskeringRight ℕᵒᵖ _ _).obj
          ((SimplicialEtale.lisseFunctor S).sheafPushforwardContinuous (ModuleCat.{0} R)
            (SimplicialEtale.topology S.simplicialScheme) (lisseEtaleTopology S k))) :=
  have : IsAlgClosure k F := ⟨inferInstance, inferInstance⟩
  QuotientStack.exists_equivalence_equivariant S F R ℓ

end

end WebsterWilliamson.Charts.Sanity
