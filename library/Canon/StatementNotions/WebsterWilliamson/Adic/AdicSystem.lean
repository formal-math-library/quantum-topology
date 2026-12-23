import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# `ℓ`-adic systems of Weil sheaves

Let `O` be the ring of integers of an extension of the field of `ℓ`-adic numbers. The rings
`O / ℓ ^ m` form a projective system. It is a ring in the topos of the projective systems of Weil
sheaves on a quotient stack, and its modules are the systems where `ℓ ^ m` kills the `m`-th sheaf.
They form an abelian category with enough injective objects.

## Main definitions

* `WebsterWilliamson.Adic.IsAdic ℓ`: the modules over the projective system of the rings `R / ℓ ^ m`.
* `WebsterWilliamson.Adic.AdicSystem S F E`: those over the integers of an extension `E`.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k]

section

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {R : Type} [CommRing R] (ℓ : ℕ)

/-- A Weil system of sheaves of `R`-modules is a module over the projective system of the rings
`R / ℓ ^ m`, if `ℓ ^ m` kills its `m`-th member. -/
def IsAdic : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∀ m : ℕ, ℓ ^ m • 𝟙 (V.obj.a.obj (op m)) = 0

instance : (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_smul fun _ ↦ Iff.rfl

instance : (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_smul fun _ ↦ Iff.rfl

instance : (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isClosedUnderLimitsOfShape_of_smul (fun _ ↦ Iff.rfl) _

instance : (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, fun m ↦
    ((forgetSystem S F R ⋙ (evaluation _ _).obj (op m)).map_isZero (isZero_zero _)).eq_of_src _ _⟩

instance : Abelian (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory := inferInstance

/-- A shortcut: with the other path to this instance, the zero morphisms of functors take minutes to
check. -/
instance : HasZeroMorphisms (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  Preadditive.preadditiveHasZeroMorphisms

instance : EnoughInjectives (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  enoughInjectives_of_smul fun _ ↦ Iff.rfl

instance : HasDerivedCategory (IsAdic ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory :=
  .standard _

end

/-- The Weil systems that are modules over the projective system of the rings `O / ℓ ^ m`, for the
ring `O` of integers of an extension `E` of the field of `ℓ`-adic numbers. -/
abbrev AdicSystem (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) : Type 1 :=
  (IsAdic ℓ : ObjectProperty (WeilSystem S F (IntegerRing E))).FullSubcategory

end WebsterWilliamson.Adic
