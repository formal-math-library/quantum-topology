import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# Hypercohomology

An `ℓ`-adic Weil sheaf on a quotient stack has global sections over the algebraic closure of the
finite field, and the Weil group acts on them. Their derived functors are the hypercohomology of
complexes.

## Main definitions

* `WebsterWilliamson.Adic.derivedPushforward S F E j`: the derived functors of the direct image to a
  point.
* `WebsterWilliamson.Adic.hypercohomology S F E j`: the hypercohomology in degree `j`.
-/

open CategoryTheory Idempotents

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (j : ℤ)

/-- The derived functors of the direct image of `ℓ`-adic systems to a point. -/
def derivedPushforward :
    DerivedCategory.Plus (ModuleSystem S F E) ⥤ Rep.{1} (IntegerRing E) (Multiplicative ℤ) :=
  letI := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  (ObjectProperty.ι _ ⋙ Weil.pushforward S F _).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ j

instance : (derivedPushforward S F E j).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance : (derivedPushforward S F E j).Linear (IntegerRing E) :=
  inferInstanceAs ((_ ⋙ _).Linear _)

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology in degree `j` of complexes with coefficients in the algebraic closure of the
`ℓ`-adic numbers, over the algebraic closure `F` of the finite field: the derived functor of the
direct image to a point. For a constructible complex it is the limit of the cohomology groups of the
members of the complex, with extended coefficients (`nonempty_hypercohomology_iso_lim`). The Weil
group acts on it. Its generator acts as the geometric Frobenius automorphism: the inverse image
under the Frobenius automorphism, followed by the isomorphism of the complex with its inverse image
(`WeilModule.exists_derivedSections_iso`).

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.11
Convention: an `ℓ`-adic sheaf is a projective system and its global sections are the limit, so the derived functor is continuous `ℓ`-adic cohomology. The value carries the action of the Frobenius automorphism of p. 11, whose eigenvalue on the second cohomology of the projective line is `q`. -/
def hypercohomology :
    RationalComplex S F E ⥤ Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ) :=
  (functorExtension _ _).obj <| ScalarExtension.lift
    (((constructibleComplex S F E).ι ⋙ derivedPushforward S F E j) ⋙ extendRep _ _ _)
      (extendRep_map_smul _)

instance : (hypercohomology S F E j).Additive :=
  inferInstanceAs ((functorExtension _ _).obj _).Additive

instance : (hypercohomology S F E j).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs (((functorExtension _ _).obj _).Linear _)

end WebsterWilliamson.Adic
