import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Spherical
import Canon.Other.Proofs.Lemmas.Category.Splitting.Abelian
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Quotient
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The quotient of tilting modules of quantum `sl₂` as a fusion category

If every tilting module splits through the simple Weyl modules up to negligible morphisms then
these form a splitting family of the quotient, which is then a fusion category.

## Main results

* `Canon.LusztigSpecialisation.isSplittingFamily_weylClass`
* `Canon.LusztigSpecialisation.rankOneQuotient_abelian_exists`
* `Canon.LusztigSpecialisation.isFusionCategory_rankOneQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] rankOneRightRigid rankOnePivotal

variable {ℓ : ℕ} {hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0}

/-- The classes of the simple Weyl modules split the quotient. -/
theorem isSplittingFamily_weylClass (hgen : ∀ X, RankOneSplits hne X) :
    IsSplittingFamily k (weylClass hne) where
  eq_zero _ _ hab f := hom_weylClass_eq_zero hne hab f
  exists_smul _ f := hom_weylClass_eq_smul hne f
  id_ne_zero a := id_weylClass_ne_zero hne a
  id_mem_span X := hgen X.as

/-- The quotient has kernels, cokernels, finite products and only normal monomorphisms and
epimorphisms. -/
theorem rankOneQuotient_abelian_exists (hgen : ∀ X, RankOneSplits hne X) :
    HasKernels (NegligibleQuotient (RankOneTilting ζ)) ∧
      HasCokernels (NegligibleQuotient (RankOneTilting ζ)) ∧
      IsNormalMonoCategory (NegligibleQuotient (RankOneTilting ζ)) ∧
      IsNormalEpiCategory (NegligibleQuotient (RankOneTilting ζ)) :=
  have := hasFiniteBiproducts_rankOneQuotient (ζ := ζ)
  (isSplittingFamily_weylClass hgen).abelian_exists

variable [IsAdditiveSpherical k (RankOneTilting ζ)]

/-- The quotient of the tilting modules of quantum `sl₂` is a fusion category. -/
theorem isFusionCategory_rankOneQuotient (hgen : ∀ X, RankOneSplits hne X)
    [IsNormalMonoCategory (NegligibleQuotient (RankOneTilting ζ))]
    [IsNormalEpiCategory (NegligibleQuotient (RankOneTilting ζ))]
    [HasFiniteProducts (NegligibleQuotient (RankOneTilting ζ))]
    [HasKernels (NegligibleQuotient (RankOneTilting ζ))]
    [HasCokernels (NegligibleQuotient (RankOneTilting ζ))]
    [L : LeftRigidCategory (NegligibleQuotient (RankOneTilting ζ))] :
    letI : Abelian (NegligibleQuotient (RankOneTilting ζ)) := {}
    letI : RigidCategory (NegligibleQuotient (RankOneTilting ζ)) := { L with }
    IsFusionCategory k (NegligibleQuotient (RankOneTilting ζ)) := by
  let : Abelian (NegligibleQuotient (RankOneTilting ζ)) := {}
  let : RigidCategory (NegligibleQuotient (RankOneTilting ζ)) := { L with }
  have hs := isSplittingFamily_weylClass hgen
  have hQ : IsAdditiveSpherical k (NegligibleQuotient (RankOneTilting ζ)) :=
    NegligibleQuotient.isAdditiveSpherical
  exact
    { isSemisimpleObject := fun X => by
        obtain ⟨n, idx, b, hb, hpt⟩ := hs.exists_fin_bicone X
        exact ⟨n, fun a => weylClass hne (idx a), fun a => hs.simple _, b, hb,
          ⟨eqToIso hpt.symm⟩⟩
      finiteDimensional_hom := hQ.finiteDimensional
      finite_simpleClass := hs.finite_simpleClass
      finrank_end_unit :=
        ((LinearEquiv.ofBijective
          (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ (NegligibleQuotient (RankOneTilting ζ)))))
            hQ.unit_bijective).finrank_eq.symm).trans (Module.finrank_self k) }

end Canon.LusztigSpecialisation

end
