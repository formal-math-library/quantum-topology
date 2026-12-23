import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistSystem
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# Half Tate twists

Fix a square root `r` of the number of elements of the finite field. The half Tate sheaf is the
constant sheaf of rank one on which the geometric Frobenius automorphism acts by `r⁻¹`. The twist
`K(d/2)` of a complex `K` is its tensor product with the `d`-th power of the half Tate sheaf.

## Main definitions

* `WebsterWilliamson.Adic.halfTwist S F r d`: the functor `K ↦ K(d/2)`.
* `WebsterWilliamson.Adic.twistShift S F r d`: the functor `⟨d⟩ = [d](d/2)`.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

section

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (r : SquareRoot E k) (d : ℤ)

/-- The half Tate twist `V(d/2)` of an `ℓ`-adic system `V`, its tensor product with the `d`-th power
of the half Tate sheaf: the same sheaves, with `r ^ (-d)` times the isomorphism `F_q^*`. -/
def sheafTwist : ModuleSystem S F E ⥤ ModuleSystem S F E :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Weil.unitTwist S F (r.1 ^ (-d))) fun V ↦ V.property

instance : (sheafTwist S F r d).IsEquivalence :=
  ((Weil.unitTwistEquivalence S F (r.1 ^ (-d))).congrFullSubcategory
    (P := IsModule ℓ) (Q := IsModule ℓ) rfl).isEquivalence_functor

instance : (sheafTwist S F r d).Additive where
  map_add := rfl

instance : (sheafTwist S F r d).Linear (IntegerRing E) where
  map_smul _ _ := rfl

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d : ℤ)

/-- The half Tate twist of a constructible complex is constructible. -/
theorem constructibleComplex_sheafTwist (K : (constructibleComplex S F E).FullSubcategory) :
    constructibleComplex S F E ((sheafTwist S F r d).mapDerivedPlus.obj K.obj) := by
  have : (constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have : ((constructibleComplex S F E).inverseImage
      (sheafTwist S F r d).mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (ObjectProperty.triangEnvelope _).prop_of_retract (r.map _) h⟩
  suffices h : constructibleComplex S F E ≤
      (constructibleComplex S F E).inverseImage (sheafTwist S F r d).mapDerivedPlus from
    h _ K.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact (constructibleComplex S F E).prop_of_iso
    ((singlePlusIso (sheafTwist S F r d)).symm.app V ≪≫ (sheafTwist S F r d).mapDerivedPlus.mapIso e)
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV))

/-- The half Tate twist of constructible complexes. -/
def latticeTwist :
    (constructibleComplex S F E).FullSubcategory ⥤ (constructibleComplex S F E).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (sheafTwist S F r d).mapDerivedPlus)
    (constructibleComplex_sheafTwist S F r d)

instance : (latticeTwist S F r d).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

instance : (latticeTwist S F r d).Linear (IntegerRing E) where
  map_smul f c := ObjectProperty.hom_ext _ ((sheafTwist S F r d).mapDerivedPlus.map_smul c f.hom)

/-- The half Tate twist `K(d/2)` of a complex `K`: the tensor product with the `d`-th power of the
half Tate sheaf, on which the geometric Frobenius automorphism acts by the inverse of the fixed
square root `r` of the number of elements of the finite field.

See more: webster-williamson-geometric-construction-colored p.11
Convention: the isomorphism of a Weil sheaf is the isomorphism `F_q^*` of the geometric Frobenius map; its source is the inverse image under the inverse of the automorphism `a ↦ a ^ q` of the algebraic closure. -/
def halfTwist : RationalComplex S F E ⥤ RationalComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (latticeTwist S F r d)

/-- The functor `⟨d⟩ = [d](d/2)` on complexes.

See more: webster-williamson-geometric-construction-colored p.11 -/
def twistShift : RationalComplex S F E ⥤ RationalComplex S F E :=
  halfTwist S F r d ⋙ shiftFunctor _ d

end WebsterWilliamson.Adic
