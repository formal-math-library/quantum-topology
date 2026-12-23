import Canon.Lemmas.Supplements.WebsterWilliamson.FlatNormalised
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Constructible complexes of `ℓ`-adic sheaves

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. A constructible
complex of `ℓ`-adic sheaves is a projective system of bounded complexes of flat modules over the
rings `O / ℓ ^ m` with constructible cohomology sheaves, where each complex is the tensor product of
the next one with `O / ℓ ^ m`, up to quasi-isomorphism. The constructible complexes are a
triangulated subcategory of the derived category of the modules over the projective system of the
rings `O / ℓ ^ m`. This is the equivariant derived category with integral coefficients. The
constructible `ℓ`-adic sheaves without torsion generate it.

## Main definition

* `WebsterWilliamson.Adic.constructibleComplex S F E`: the constructible complexes, the objects of
  the bounded equivariant derived category.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson WebsterWilliamson Adic
open QuotientStack (LisseEtale)

noncomputable section

namespace Supplements

/-- A copy of a property of objects with another definition. It is useful to fix definitional
equalities. -/
protected abbrev copy {C : Type*} [Category* C] (P Q : ObjectProperty C) (_ : Q = P) :
    ObjectProperty C :=
  Q

namespace ModuleSystem

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A complex of systems of modules over the rings `O / ℓ ^ m` is an `ℓ`-adic complex, if it is
isomorphic to a normalised bounded complex of flat modules and its cohomology sheaves are
constructible: every irreducible closed subset of a scheme over the quotient stack has a nonempty
open subset on which they are locally constant with finite stalks, and they are compatible with
inverse images. -/
def IsAdicComplex : ObjectProperty (DerivedCategory.Plus (ModuleSystem S F E)) := fun K ↦
  cohomologyProperty (fun V ↦ ∀ m : ℕ,
    (∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)), IsClosed Z → IsIrreducible Z → ∃ U,
      IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn ((member S F E m).obj V) (Z ∩ U)) ∧
    ∀ {p q : LisseEtale S F} (f : p ⟶ q), Weil.IsInverseImage ((member S F E m).obj V) f) K ∧
  ∃ P : CochainComplex.Plus (ModuleSystem S F E), (∃ n : ℤ, P.obj.IsStrictlyLE n) ∧
    (∀ i : ℤ, IsFlat (P.obj.X i)) ∧ IsNormalised P.obj ∧ Nonempty (DerivedCategory.Plus.Q.obj P ≅ K)

/-- The triangulated subcategory that the constructible `ℓ`-adic sheaves without torsion generate
consists of the `ℓ`-adic complexes. -/
theorem triangEnvelope_eq [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E] :
    (ObjectProperty.map (fun V : ModuleSystem S F E ↦
      Weil.IsConstructible ℓ V.obj.obj.a ∧ IsTorsionFree V)
        (DerivedCategory.Plus.singleFunctor _ 0)).triangEnvelope = IsAdicComplex := by
  ext K
  exact triangEnvelope_iff_isFlat.trans (and_congr_left' (forall_congr' fun j ↦
    ⟨fun h m ↦ WebsterWilliamson.constructibleSheaf_iff.1 (h (op m)),
      fun h m ↦ WebsterWilliamson.constructibleSheaf_iff.2 (h m.unop)⟩))

end ModuleSystem

end Supplements

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k]

section

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {V : ModuleSystem S F E}

/-- A zero system is constructible and has no torsion. -/
theorem isConstructible_and_isTorsionFree_of_isZero (hV : IsZero V) :
    Weil.IsConstructible ℓ V.obj.obj.a ∧ IsTorsionFree V := by
  have h : IsZero V.obj.obj.a :=
    (IsZero.iff_id_eq_zero _).2 congr(($(hV.eq_of_src (𝟙 _) 0)).hom.hom.f)
  have h' (m : ℕ) (p) : Subsingleton ((V.obj.obj.a.obj (op m)).obj.obj p) :=
    ModuleCat.subsingleton_of_isZero (((sheafToPresheaf _ _).map_isZero (h.obj (op m))).obj p)
  exact ⟨Weil.isConstructible_of_isZero h, fun m p s _ ↦ (h' m p).elim _ _⟩

end

/-- The constructible complexes on the quotient of a variety `X` by an affine algebraic group `G`,
with coefficients in the ring `O` of integers of a finite extension `E` of the `ℓ`-adic numbers: the
objects of the bounded equivariant derived category of `X` with integral coefficients. From these
categories arises `RationalComplex`, the one with coefficients in the algebraic closure of the
`ℓ`-adic numbers.

By `equivariantEquivalence` the constructible complexes are, as a triangulated category, the bounded
`ℓ`-adic complexes on the simplicial scheme `(G ^ n × X)_n` over `k` whose cohomology sheaves are
constructible and equivariant. By `constructibleComplex_twoLimit` they are also the 2-limit of the
bounded complexes of flat modules over the rings `O / ℓ ^ m` with constructible cohomology sheaves,
along the derived tensor products.

They are the projective systems of bounded complexes of flat modules over the rings `O / ℓ ^ m` with
constructible cohomology sheaves, where each complex is the tensor product of the next one with
`O / ℓ ^ m`, up to quasi-isomorphism. Equivalently, they form the triangulated subcategory that the
constructible `ℓ`-adic sheaves without torsion generate.

A sheaf with torsion is no object in degree zero, in contrast to the source: the complex of a sheaf
without torsion and a subsheaf stands for their quotient. The systems that are zero in the sense of
Artin and Rees are not inverted. Only normalised complexes are used instead, which have no maps to
these systems.

See more: webster-williamson-geometric-construction-colored p.14
See more: webster-williamson-geometric-construction-colored p.15
See more: bbd-faisceaux-pervers p.72
Convention: the objects of the 2-limit are normalised complexes of projective systems. Null systems are not inverted; a torsion sheaf stands as the complex of a torsion-free sheaf and a subsheaf. Weil sheaves replace those over `k`. Coefficients are integral, `ℓ` is inverted later. Equivariant complexes are those on the quotient stack, for the lisse-étale topology. For finite coefficients, Weil sheaves are the same as sheaves over `k`. -/
@[nolint unusedArguments]
def constructibleComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] :
    ObjectProperty (DerivedCategory.Plus (ModuleSystem S F E)) :=
  Supplements.copy Supplements.ModuleSystem.IsAdicComplex
    (ObjectProperty.map (fun V : ModuleSystem S F E ↦
      Weil.IsConstructible ℓ V.obj.obj.a ∧ IsTorsionFree V)
        (DerivedCategory.Plus.singleFunctor _ 0)).triangEnvelope
    Supplements.ModuleSystem.triangEnvelope_eq

instance {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] : (constructibleComplex S F E).IsTriangulated := by
  obtain ⟨V, hV⟩ := HasZeroObject.zero (C := ModuleSystem S F E)
  have : (ObjectProperty.map (fun V : ModuleSystem S F E ↦
      Weil.IsConstructible ℓ V.obj.obj.a ∧ IsTorsionFree V)
        (DerivedCategory.Plus.singleFunctor _ 0)).Nonempty :=
    ⟨_, ObjectProperty.prop_map_obj _ _ (isConstructible_and_isTorsionFree_of_isZero hV)⟩
  exact inferInstanceAs (ObjectProperty.triangEnvelope _).IsTriangulated

end WebsterWilliamson.Adic
