import Canon.TensorCat.WittNondegenerate
import Canon.TensorCat.Nondegenerate.Sanity
import Canon.TensorCat.Witt.Sanity

/-!
# Tests for Witt equivalence of non-degenerate braided fusion categories

The relation is symmetric, holds only between fusion categories, and depends on each category
only up to braided equivalence.  It is reflexive exactly on the non-degenerate braided fusion
categories, and between two of them it is the relation `TensorCat.IsWittEquivalent`; every
braided category that is Witt equivalent in that wider sense to the category of vector spaces
is non-degenerate.  A braided fusion category whose matrix `S̃` is non-degenerate is Witt
equivalent to itself.  Witt equivalent categories have the same global dimension up to squares
of totally positive numbers.

Examples: the category of vector spaces; the Drinfeld centre of a fusion category in
characteristic zero, which is Witt equivalent to the category of vector spaces; the toric code,
which is Witt equivalent and not braided equivalent to the category of vector spaces; the
Fibonacci category. Non-examples: the Fibonacci category and the category of vector spaces,
two non-degenerate braided fusion categories that are not Witt equivalent; super vector
spaces, a degenerate braided fusion category, which is Witt equivalent to nothing; pairs of
vector spaces, which are not a fusion category.
-/

namespace TensorCat.WittNondegenerateSanity

open CategoryTheory MonoidalCategory

universe w v u₁ u₂ u₃ u

section General

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Property. Witt equivalence of non-degenerate braided fusion categories is symmetric. -/
theorem isNondegenerateWittEquivalent_symm (h : IsNondegenerateWittEquivalent k C D) :
    IsNondegenerateWittEquivalent k D C :=
  ⟨h.2.1, h.1, isWittEquivalent_symm h.2.2⟩

/-- Property. Witt equivalent non-degenerate braided fusion categories are fusion categories
with trivial Müger centre. -/
theorem isFusion_and_hasTrivialMugerCenter (h : IsNondegenerateWittEquivalent k C D) :
    (IsFusion k C ∧ HasTrivialMugerCenter C) ∧ IsFusion k D ∧ HasTrivialMugerCenter D :=
  ⟨⟨h.2.2.isFusion.1, h.1⟩, h.2.2.isFusion.2, h.2.1⟩

/-- Property. Between two braided categories with trivial Müger centre the relation is
`TensorCat.IsWittEquivalent`, which does not ask for non-degeneracy. -/
theorem isNondegenerateWittEquivalent_iff_isWittEquivalent (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) :
    IsNondegenerateWittEquivalent k C D ↔ IsWittEquivalent k C D :=
  ⟨fun h => h.2.2, fun h => ⟨hC, hD, h⟩⟩

/-- Property. The relation depends on its first category only up to braided equivalence. -/
theorem isNondegenerateWittEquivalent_of_isBraidedEquivalent_left
    {C' : Type u₁} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [BraidedCategory C'] (h : IsBraidedEquivalent k C' C)
    (hW : IsNondegenerateWittEquivalent k C D) : IsNondegenerateWittEquivalent k C' D :=
  ⟨h.hasTrivialMugerCenter_iff.2 hW.1, hW.2.1,
    isWittEquivalent_of_isBraidedEquivalent_left h hW.2.2⟩

/-- Property. Witt equivalent non-degenerate braided fusion categories over a field of
characteristic zero have the same global dimension up to squares of totally positive
numbers. -/
theorem globalDim_mul_sq_eq [CharZero k] [RightRigidCategory C] [RightRigidCategory D]
    [IsFusion k C] [IsFusion k D] (h : IsNondegenerateWittEquivalent k C D) :
    ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
      globalDim k C * a ^ 2 = globalDim k D * b ^ 2 :=
  isWittEquivalent_globalDim h.2.2

end General

section Reflexive

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Property. The relation is reflexive exactly on the non-degenerate braided fusion
categories: a braided category is Witt equivalent to itself if and only if it is a fusion
category with trivial Müger centre. -/
theorem isNondegenerateWittEquivalent_self_iff :
    IsNondegenerateWittEquivalent k C C ↔ IsFusion k C ∧ HasTrivialMugerCenter C :=
  ⟨fun h => ⟨h.2.2.isFusion.1, h.1⟩,
    fun h => have := h.1; ⟨h.2, h.2, isWittEquivalent_refl_of_hasTrivialMugerCenter h.2⟩⟩

/-- Property. A braided category that is braided equivalent to a non-degenerate braided fusion
category is Witt equivalent to it. -/
theorem isNondegenerateWittEquivalent_of_isBraidedEquivalent [IsFusion k C]
    (hC : HasTrivialMugerCenter C) {D : Type (v + 1)} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] (h : IsBraidedEquivalent k D C) :
    IsNondegenerateWittEquivalent k D C :=
  ⟨h.hasTrivialMugerCenter_iff.2 hC, hC, isWittEquivalent_of_isBraidedEquivalent hC h⟩

/-- Property. A braided fusion category that is non-degenerate in the sense of the matrix `S̃`
(`TensorCat.IsNondegenerate`) is Witt equivalent to itself: its Müger centre is trivial,
because a transparent simple object is isomorphic to the unit object. -/
theorem isNondegenerateWittEquivalent_self_of_isNondegenerate (h : IsNondegenerate k C) :
    IsNondegenerateWittEquivalent k C C := by
  obtain ⟨hF, -, -, -⟩ := id h
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  refine isNondegenerateWittEquivalent_self_iff.2 ⟨hF,
    (hasTrivialMugerCenter_iff_forall_simple k).2 fun X hX hT => ?_⟩
  exact NondegenerateSanity.nonempty_iso_unit_of_isNondegenerate k h X
    fun Y => (mugerCenter_iff C).1 hT Y

end Reflexive

section Vec

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Example. The category of finite-dimensional vector spaces over an algebraically closed
field is a non-degenerate braided fusion category, Witt equivalent to itself. -/
theorem isNondegenerateWittEquivalent_fgModuleCat :
    IsNondegenerateWittEquivalent k (FGModuleCat.{u} k) (FGModuleCat.{u} k) :=
  ⟨isWittEquivalent_fgModuleCat_hasTrivialMugerCenter (isWittEquivalent_fgModuleCat k),
    isWittEquivalent_fgModuleCat_hasTrivialMugerCenter (isWittEquivalent_fgModuleCat k),
    isWittEquivalent_fgModuleCat k⟩

/-- Property. The trivial class: a braided category that is Witt equivalent, in the sense that
does not ask for non-degeneracy, to the category of vector spaces is a non-degenerate braided
fusion category in that class. -/
theorem isNondegenerateWittEquivalent_fgModuleCat_iff :
    IsNondegenerateWittEquivalent k C (FGModuleCat.{u} k) ↔
      IsWittEquivalent k C (FGModuleCat.{u} k) :=
  ⟨fun h => h.2.2, fun h => ⟨isWittEquivalent_fgModuleCat_hasTrivialMugerCenter h,
    isNondegenerateWittEquivalent_fgModuleCat.1, h⟩⟩

/-- Non-example. The category of pairs of vector spaces, a multifusion category whose unit
object is not simple, is not Witt equivalent to itself. -/
theorem not_isNondegenerateWittEquivalent_pairFGModuleCat :
    ¬ IsNondegenerateWittEquivalent k (Discrete Limits.WalkingPair ⥤ FGModuleCat.{u} k)
      (Discrete Limits.WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => not_isWittEquivalent_pairFGModuleCat k h.2.2

end Vec

section Center

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type (v + 1)} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Example. In characteristic zero the Drinfeld centre of a fusion category is a
non-degenerate braided fusion category that is Witt equivalent to the category of vector
spaces: the Drinfeld centres form the trivial class. -/
theorem isNondegenerateWittEquivalent_center_fgModuleCat [IsFusion k A] :
    IsNondegenerateWittEquivalent k (DrinfeldCenter A) (FGModuleCat.{v} k) :=
  isNondegenerateWittEquivalent_fgModuleCat_iff.2
    (isWittEquivalent_center_fgModuleCat_of_charZero A)

end Center

/-- Example. The toric code, the Drinfeld centre of the vector spaces graded by the group with
two elements, is Witt equivalent to the category of vector spaces and is not braided
equivalent to it: Witt equivalence is coarser than braided equivalence. -/
theorem isNondegenerateWittEquivalent_toricCode
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) (hω : ω = 1) :
    IsNondegenerateWittEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (FGModuleCat.{0} ℂ) ∧
      ¬ IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (FGModuleCat.{0} ℂ) :=
  ⟨isNondegenerateWittEquivalent_fgModuleCat_iff.2
    (isWittEquivalent_and_not_isBraidedEquivalent_toricCode ω hω).1,
    (isWittEquivalent_and_not_isBraidedEquivalent_toricCode ω hω).2⟩

open FSymbol.Fibonacci in
/-- Example. The Fibonacci category over the complex numbers is a non-degenerate braided
fusion category, Witt equivalent to itself. -/
theorem isNondegenerateWittEquivalent_fib :
    IsNondegenerateWittEquivalent ℂ (Fib complexDatum) (Fib complexDatum) :=
  ⟨not_isWittEquivalent_fib_fgModuleCat.2.1, not_isWittEquivalent_fib_fgModuleCat.2.1,
    isWittEquivalent_fib⟩

open FSymbol.Fibonacci in
/-- Non-example. The Fibonacci category and the category of vector spaces over the complex
numbers are non-degenerate braided fusion categories that are not Witt equivalent: the global
dimension of the Fibonacci category is not a totally positive square multiple of `1`. -/
theorem not_isNondegenerateWittEquivalent_fib_fgModuleCat :
    ¬ IsNondegenerateWittEquivalent ℂ (Fib complexDatum) (FGModuleCat.{0} ℂ) :=
  fun h => not_isWittEquivalent_fib_fgModuleCat.2.2 h.2.2

/-- Non-example. The category of super vector spaces, a braided fusion category whose Müger
centre is the whole category, is degenerate: it is Witt equivalent to no braided category, not
even to itself. -/
theorem not_isNondegenerateWittEquivalent_sVec {D : Type u₂} [Category.{0} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] :
    ¬ IsNondegenerateWittEquivalent ℂ SVec.1 D := fun h => by
  have h1 := h.1
  have : IsSemisimple SVec.1 := inferInstance
  rw [hasTrivialMugerCenter_iff_forall_simple ℂ] at h1
  exact SVec.not_nonempty_fermion_iso_unit
    (h1 SVec.fermion SVec.simple_fermion (SVec.mugerCenter_eq_top ▸ trivial))

end TensorCat.WittNondegenerateSanity
