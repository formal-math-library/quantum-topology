/-
Tests for integral fusion categories.
-/
import Canon.TensorCat.IntegralFusionCategory
import Canon.TensorCat.Integral.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.TensorCat.Equivalence.Integral
import Canon.Lemmas.TensorCat.FPdimComparison

/-!
# Tests for `TensorCat.IsIntegralFusionCategory`

* Link: a linear monoidal category satisfies `TensorCat.IsIntegral` exactly when it is a fusion
  category that is integral in the sense of this file.
* Link: the second description in the library, `CategoryTheory.IsIntegralFusionCategory`, which
  spells out the clauses of a fusion category and reads the dimensions of the simple objects
  off the matrices of multiplicities, holds exactly when the category is a fusion category
  that is integral in the sense of this file.
* Integrality may be tested on the simple objects, or on the basis of the Grothendieck ring;
  the dimensions are then natural numbers, positive on non-zero objects; the dimension of the
  category is an integer; a pointed fusion category is integral; a fusion category of odd
  integer dimension is integral; integrality is invariant under tensor equivalence, holds when
  there is an exact monoidal functor to vector spaces, and passes to the Drinfeld centre.
* Examples: vector spaces, representations of a finite group, the Tambara–Yamagami categories
  of a group of square order, and the Verlinde category of quantum `sl₂` for `ℓ = 3`.
* Non-examples: the Ising categories, whose dimension `4` is an integer, the Verlinde category
  for `ℓ = 4`, the Tambara–Yamagami categories of a group whose order is not a square, and the
  Fibonacci categories.
-/

namespace TensorCat

namespace IntegralFusionCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open TensorCat.FrobeniusPerron

universe w v u v' u'

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion
  FSymbol.Fibonacci.Fib.isFusion TambaraYamagami.isFusion

/-! ### Every fusion category -/

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **Link.** A linear monoidal category satisfies `TensorCat.IsIntegral` exactly when it is a
fusion category and, as such, is integral. -/
theorem isIntegral_iff_exists_isIntegralFusionCategory :
    IsIntegral k C ↔ ∃ _ : IsFusion k C, IsIntegralFusionCategory k C :=
  Iff.rfl

variable [IsFusion k C]

/-- **Link.** For a fusion category, being integral is the property `TensorCat.IsIntegral`. -/
theorem isIntegralFusionCategory_iff_isIntegral :
    IsIntegralFusionCategory k C ↔ IsIntegral k C :=
  (isIntegral_iff k).symm

/-- **Simple objects suffice.** A fusion category is integral exactly when the
Frobenius–Perron dimension of each of its simple objects is an integer. -/
theorem isIntegralFusionCategory_iff_forall_simple :
    IsIntegralFusionCategory k C ↔ ∀ X : C, Simple X → ∃ n : ℤ, FPdim X = n :=
  (isIntegralFusionCategory_iff_isIntegral k).trans (isIntegral_iff_forall_simple k)

/-- **Through the Grothendieck ring.** A fusion category is integral exactly when the classes
of its simple objects, a basis of the Grothendieck ring, have integers for Frobenius–Perron
dimensions in that ring. -/
theorem isIntegralFusionCategory_iff_forall_basis {ι : Type*}
    (b : Basis ι ℤ (GrothendieckRing C)) (hb : Set.range b = GrothendieckRing.simpleClasses C) :
    IsIntegralFusionCategory k C ↔ ∀ i, ∃ n : ℤ, ZPlusRingB.FPdim b (b i) = n :=
  (isIntegralFusionCategory_iff_isIntegral k).trans (isIntegral_iff_forall_basis k b hb)

/-- In an integral fusion category the dimension of a non-zero object is a positive natural
number. -/
theorem exists_pos_nat_FPdim_eq (h : IsIntegralFusionCategory k C) (X : C) (hX : ¬ IsZero X) :
    ∃ n : ℕ, 0 < n ∧ FPdim X = n := by
  obtain ⟨n, hn⟩ :=
    (isIntegral_iff_forall_exists_nat k).1 ((isIntegralFusionCategory_iff_isIntegral k).1 h) X
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, hn⟩
  have h1 : (1 : ℝ) ≤ FPdim X := one_le_FPdim k X hX
  rw [hn, h0, Nat.cast_zero] at h1
  exact absurd h1 (by norm_num)

/-- In an integral fusion category the dimension of a tensor product is the product of two
natural numbers, the dimensions of the factors. -/
theorem exists_nat_FPdim_tensor_eq (h : IsIntegralFusionCategory k C) (X Y : C) :
    ∃ m n : ℕ, FPdim X = m ∧ FPdim Y = n ∧ FPdim (X ⊗ Y) = (m * n : ℕ) := by
  have h' := (isIntegral_iff_forall_exists_nat k).1 ((isIntegralFusionCategory_iff_isIntegral k).1 h)
  obtain ⟨m, hm⟩ := h' X
  obtain ⟨n, hn⟩ := h' Y
  exact ⟨m, n, hm, hn, by rw [FPdim_tensor k X Y, hm, hn, Nat.cast_mul]⟩

/-- **Integral implies weakly integral.** The Frobenius–Perron dimension of an integral fusion
category over an algebraically closed field is an integer. -/
theorem exists_int_FPdimCat_eq [IsAlgClosed k] (h : IsIntegralFusionCategory k C) :
    ∃ n : ℤ, FPdimCat k C = n :=
  (((isIntegralFusionCategory_iff_isIntegral k).1 h).isWeaklyIntegral k).2

/-- **Pointed fusion categories are integral**: their simple objects are invertible and have
dimension `1`. -/
theorem isIntegralFusionCategory_of_isPointed (h : IsPointed C) : IsIntegralFusionCategory k C :=
  (isIntegralFusionCategory_iff_isIntegral k).2 (h.isIntegral k)

/-- **Odd dimension.** A fusion category over an algebraically closed field whose
Frobenius–Perron dimension is an odd integer is integral. -/
theorem isIntegralFusionCategory_of_odd_FPdimCat [IsAlgClosed k] (n : ℤ)
    (hn : FPdimCat k C = n) (hodd : Odd n) : IsIntegralFusionCategory k C :=
  (isIntegralFusionCategory_iff_isIntegral k).2 (isIntegral_of_odd_FPdimCat k n hn hodd)

/-- **Fibre functors.** A fusion category with a monoidal functor to finite-dimensional vector
spaces that preserves zero morphisms, finite limits and finite colimits is integral, and the
dimension of an object is the dimension of its vector space. The representations of a
semisimple Hopf algebra, with the functor that forgets the action, are of this kind. -/
theorem isIntegralFusionCategory_of_fibreFunctor (F : C ⥤ FGModuleCat.{w} k) [F.Monoidal]
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsIntegralFusionCategory k C ∧ ∀ X : C, FPdim X = finrank k (F.obj X) :=
  ⟨(isIntegralFusionCategory_iff_isIntegral k).2 (isIntegral_of_fibreFunctor k F).1,
    (isIntegral_of_fibreFunctor k F).2⟩

/-- **Invariance.** Tensor equivalent fusion categories are integral together. -/
theorem isIntegralFusionCategory_iff_of_isTensorEquivalent {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsTensorEquivalent k C D) :
    IsIntegralFusionCategory k C ↔ IsIntegralFusionCategory k D :=
  ((isIntegralFusionCategory_iff_isIntegral k).trans h.isIntegral_iff).trans
    (isIntegralFusionCategory_iff_isIntegral k).symm

end Fusion

section Center

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C]

/-- **The Drinfeld centre.** Over an algebraically closed field of characteristic zero the
Drinfeld centre of an integral fusion category is a fusion category, and it is integral. -/
theorem exists_isIntegralFusionCategory_drinfeldCenter (h : IsIntegralFusionCategory k C) :
    ∃ _ : IsFusion k (DrinfeldCenter C), IsIntegralFusionCategory k (DrinfeldCenter C) :=
  ((isIntegralFusionCategory_iff_isIntegral k).1 h).drinfeldCenter_of_charZero k

end Center

/-! ### Examples -/

section Vec

variable (k : Type w) [Field k]

/-- **Vector spaces.** The fusion category of finite-dimensional vector spaces is integral. -/
theorem isIntegralFusionCategory_fgModuleCat : IsIntegralFusionCategory k (FGModuleCat.{w} k) :=
  (isIntegralFusionCategory_iff_isIntegral k).2 (isIntegral_fgModuleCat k)

end Vec

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- **Representations of a finite group.** The fusion category of the finite-dimensional
representations of a finite group whose order is not zero in the field is integral. -/
theorem isIntegralFusionCategory_fdRep : IsIntegralFusionCategory k (FDRep k G) :=
  (isIntegralFusionCategory_iff_isIntegral k).2 isIntegral_fdRep

end Rep

section TambaraYamagami

open TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- **Tambara–Yamagami categories.** The Tambara–Yamagami category of a finite abelian group
`A` is integral exactly when the order of `A` is a square: its non-invertible simple object has
dimension `√|A|`. -/
theorem isIntegralFusionCategory_TY_iff (d : Datum k A) :
    IsIntegralFusionCategory k (TY d).1 ↔ IsSquare (Fintype.card A) :=
  (isIntegralFusionCategory_iff_isIntegral k).trans (isIntegral_TY_iff d)

/-- **The Ising categories are not integral**, although their Frobenius–Perron dimension is
the integer `4`: one simple object has dimension `√2`. -/
theorem not_isIntegralFusionCategory_ising (d : Datum ℂ (Multiplicative (ZMod 2))) :
    ¬ IsIntegralFusionCategory ℂ (TY d).1 ∧ FPdimCat ℂ (TY d).1 = 4 := by
  refine ⟨fun h => not_isIntegral_ising d ((isIntegralFusionCategory_iff_isIntegral ℂ).1 h), ?_⟩
  rw [FPdimCat_TY d, Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- There is an Ising category, so a fusion category whose dimension is an integer need not be
integral. -/
theorem exists_ising_not_isIntegralFusionCategory :
    ∃ d : Datum ℂ (Multiplicative (ZMod 2)),
      ¬ IsIntegralFusionCategory ℂ (TY d).1 ∧ ∃ n : ℤ, FPdimCat ℂ (TY d).1 = n := by
  obtain ⟨d⟩ := nonempty_datum_of_isAlgClosed ℂ (Multiplicative (ZMod 2))
  exact ⟨d, (not_isIntegralFusionCategory_ising d).1, 4,
    by rw [(not_isIntegralFusionCategory_ising d).2]; norm_num⟩

end TambaraYamagami

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k]

/-- **The Fibonacci categories are not integral**: the object `τ` has the golden ratio for
dimension. -/
theorem not_isIntegralFusionCategory_fib (d : FSymbol.Fibonacci.Datum k) :
    ¬ IsIntegralFusionCategory k (Fib d) :=
  fun h => not_isIntegral_fib d ((isIntegralFusionCategory_iff_isIntegral k).1 h)

end Fibonacci

section Verlinde

open QuantumSl2

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}

/-- **The Verlinde category for `ℓ = 3`** is a fusion category, and it is integral. -/
theorem exists_isIntegralFusionCategory_verlindeCat_three
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 3) :
    ∃ _ : IsFusion k (VerlindeCat s), IsIntegralFusionCategory k (VerlindeCat s) :=
  (isIntegral_verlindeCat_three hs).1

/-- **The Verlinde category for `ℓ = 4`** is a fusion category of dimension `4`, and it is not
integral: it has a simple object of dimension `√2`. -/
theorem exists_not_isIntegralFusionCategory_verlindeCat_four
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∃ _ : IsFusion k (VerlindeCat s),
      ¬ IsIntegralFusionCategory k (VerlindeCat s) ∧ FPdimCat k (VerlindeCat s) = 4 := by
  obtain ⟨-, ⟨hF, hdim⟩, hnot, -⟩ := isWeaklyIntegral_verlindeCat_four hs
  exact ⟨hF, fun h => hnot ⟨hF, h⟩, hdim⟩

end Verlinde

/-! ### The second description in the library -/

section SecondDescription

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- **Link to the second description in the library.** For an abelian linear rigid monoidal
category with bilinear tensor product over an algebraically closed field, the predicate
`CategoryTheory.IsIntegralFusionCategory`, which spells out the clauses of a fusion category
and asks that each simple object have a natural number for the largest eigenvalue of its
matrix of multiplicities, holds exactly when the category is a fusion category that is
integral in the present sense: the two Frobenius–Perron dimensions of an object agree, and
integrality may be tested on the simple objects. -/
theorem isIntegralFusionCategory_iff_exists_isIntegralFusionCategory :
    CategoryTheory.IsIntegralFusionCategory k C ↔
      ∃ _ : IsFusion k C, IsIntegralFusionCategory k C := by
  constructor
  · rintro ⟨hF, hdim⟩
    have hfus : IsFusion k C := isFusionCategory_iff_isFusion.1 hF
    refine ⟨hfus, (isIntegralFusionCategory_iff_forall_simple k).2 fun X hX => ?_⟩
    obtain ⟨n, hn⟩ := hdim X hX
    exact ⟨n, by rw [← frobeniusPerronDim_eq_FPdim k X, hn, Int.cast_natCast]⟩
  · rintro ⟨hfus, h⟩
    refine ⟨isFusionCategory_iff_isFusion.2 hfus, fun X hX => ?_⟩
    obtain ⟨n, -, hn⟩ := exists_pos_nat_FPdim_eq k h X (Simple.not_isZero X)
    exact ⟨n, by rw [frobeniusPerronDim_eq_FPdim k X, hn]⟩

/-- **Vector spaces, in the second description.** Over an algebraically closed field the
category of finite-dimensional vector spaces satisfies
`CategoryTheory.IsIntegralFusionCategory`: by the link, this is the example
`isIntegralFusionCategory_fgModuleCat`. -/
theorem isIntegralFusionCategory_fgModuleCat_second :
    letI : RigidCategory (FGModuleCat.{w} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
    CategoryTheory.IsIntegralFusionCategory k (FGModuleCat.{w} k) :=
  letI : RigidCategory (FGModuleCat.{w} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
  (isIntegralFusionCategory_iff_exists_isIntegralFusionCategory k (FGModuleCat.{w} k)).2
    ⟨inferInstance, isIntegralFusionCategory_fgModuleCat k⟩

end SecondDescription

end IntegralFusionCategorySanity

end TensorCat
