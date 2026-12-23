/-
Tests for integral and weakly integral fusion categories.
-/
import Canon.TensorCat.Integral
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.Grothendieck.WeaklyIntegral
import Canon.Lemmas.QuantumSl2.FrobeniusPerron
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for integral and weakly integral fusion categories

* Vector spaces and representations of a finite group are integral: the Frobenius–Perron
  dimension of an object is its dimension.
* An integral category is weakly integral.
* The field matters: complex vector spaces, linear over the real numbers, have integers as
  dimensions and are not integral over `ℝ`, their unit having more endomorphisms than scalars.
* A Tambara–Yamagami category `TY(A, χ, τ)` is weakly integral, of dimension `2 |A|`; it is
  integral exactly when `|A|` is a square. The Ising categories, `A` of order two, are weakly
  integral and not integral: the object `m` has dimension `√2`.
* A Fibonacci category is not weakly integral: its dimension is `(5 + √5) / 2`.
* A fusion category with the fusion rules of `C(sl₂, q, ℓ)`, simple objects `W 0, …, W (ℓ - 2)`
  with the truncated Clebsch–Gordan rule, has dimension `ℓ / (2 sin² (π / ℓ))` and is not
  weakly integral for `ℓ = 5` and for `ℓ ≥ 7` (Exercise 9.6.3; for `ℓ = 6` the dimension
  is `12`).
* The Verlinde category `C(sl₂, q, ℓ)` of quantum `sl₂` itself, for `q ^ 2` a primitive root of
  unity of order `ℓ`: it is integral of dimension `2` for `ℓ = 3`, weakly integral of dimension
  `4` and not integral for `ℓ = 4`, with a simple object of dimension `√2`, and not weakly
  integral for `ℓ = 5` and for `ℓ ≥ 7`.
* In a fusion category integrality may be tested on the simple objects, and a pointed fusion
  category is integral, of dimension its rank.
* Both notions can be read in the Grothendieck ring with its basis of simple classes: the
  category is integral when the basis elements have integers as dimensions, and weakly integral
  when the ring has an integer as dimension (the remark after Definition 9.6.1).
* Integrality descends along exact monoidal functors, which preserve Frobenius–Perron
  dimensions: a fusion category with an exact monoidal functor to vector spaces is integral,
  with the dimensions of the vector spaces as Frobenius–Perron dimensions, and the Drinfeld
  centre of an integral fusion category is integral when it is a fusion category, as it is
  over an algebraically closed field of characteristic zero, through the forgetful functor.
* In a weakly integral fusion category the dimension of a simple object is the square root of
  a natural number, the product of the dimensions of simple objects `X`, `Y`, `Z` with `Z`
  occurring in `X ⊗ Y` is an integer, and a fusion category whose dimension is an odd integer
  is integral (Etingof–Gelaki–Nikshych–Ostrik, Proposition 9.6.9 and Corollary 9.6.10).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open TensorCat.FrobeniusPerron

universe w v u v' u'

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A weakly integral category is a fusion category. -/
theorem IsWeaklyIntegral.isFusion [IsAlgClosed k] (h : IsWeaklyIntegral k C) : IsFusion k C :=
  h.1

/-- **The source's wording.** A fusion category is weakly integral exactly when its
Frobenius–Perron dimension is an integer. -/
theorem isWeaklyIntegral_iff [IsAlgClosed k] [IsFusion k C] :
    IsWeaklyIntegral k C ↔ ∃ n : ℤ, FPdimCat k C = n :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

/-- The Frobenius–Perron dimension of a fusion category is not negative, so a weakly integral
category has a natural number as dimension. -/
theorem isWeaklyIntegral_iff_exists_nat [IsAlgClosed k] [IsFusion k C] :
    IsWeaklyIntegral k C ↔ ∃ n : ℕ, FPdimCat k C = n := by
  rw [isWeaklyIntegral_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h0 : (0 : ℝ) ≤ n := hn ▸ FPdimCat_nonneg k
    have h1 : 0 ≤ n := by exact_mod_cast h0
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg h1).symm
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; simp⟩

/-- An integral category is a fusion category. -/
theorem IsIntegral.isFusion (h : IsIntegral k C) : IsFusion k C :=
  h.1

/-- **The source's wording.** A fusion category is integral exactly when the Frobenius–Perron
dimension of each of its objects is an integer. -/
theorem isIntegral_iff [IsFusion k C] : IsIntegral k C ↔ ∀ X : C, ∃ n : ℤ, FPdim X = n :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

/-- The Frobenius–Perron dimension of an object is not negative, so the objects of an
integral fusion category have natural numbers as dimensions. -/
theorem isIntegral_iff_forall_exists_nat [IsFusion k C] :
    IsIntegral k C ↔ ∀ X : C, ∃ n : ℕ, FPdim X = n := by
  rw [isIntegral_iff]
  constructor
  · intro h X
    obtain ⟨n, hn⟩ := h X
    have h0 : (0 : ℝ) ≤ n := hn ▸ FPdim_nonneg X
    have h1 : 0 ≤ n := by exact_mod_cast h0
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg h1).symm
  · intro h X
    obtain ⟨n, hn⟩ := h X
    exact ⟨n, by rw [hn]; simp⟩

/-- An integral fusion category is weakly integral: a finite sum of squares of integers is an
integer. -/
theorem IsIntegral.isWeaklyIntegral [IsAlgClosed k] (h : IsIntegral k C) :
    IsWeaklyIntegral k C :=
  have := h.1
  ⟨h.1, GrothendieckRing.exists_int_finsum_simpleClass_sq k h.2⟩

/-- **Simple objects suffice.** A fusion category is integral exactly when the
Frobenius–Perron dimension of each of its simple objects is an integer: every object is a
finite direct sum of simple objects and the dimension is additive. -/
theorem isIntegral_iff_forall_simple [IsFusion k C] :
    IsIntegral k C ↔ ∀ X : C, Simple X → ∃ n : ℤ, FPdim X = n :=
  (isIntegral_iff k).trans
    ⟨fun h X _ => h X, fun h => GrothendieckRing.exists_int_perronEigenvalue_mk_of_simple k h⟩

/-- **Integrality through the Grothendieck ring** (the remark after Definition 9.6.1). A fusion
category is integral exactly when the basis elements of its Grothendieck ring, the classes of
the simple objects, have integers as Frobenius–Perron dimensions in that ring. -/
theorem isIntegral_iff_forall_basis [IsFusion k C] {ι : Type*}
    (b : Basis ι ℤ (GrothendieckRing C)) (hb : Set.range b = GrothendieckRing.simpleClasses C) :
    IsIntegral k C ↔ ∀ i, ∃ n : ℤ, ZPlusRingB.FPdim b (b i) = n := by
  rw [isIntegral_iff_forall_simple]
  constructor
  · intro h i
    have hi : b i ∈ GrothendieckRing.simpleClasses C := hb ▸ Set.mem_range_self i
    obtain ⟨X, hX, hXi⟩ := hi
    obtain ⟨n, hn⟩ := h X hX
    exact ⟨n, by rw [hXi, ← GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb X]; exact hn⟩
  · intro h X hX
    have hi : GrothendieckRing.mk X ∈ Set.range b := hb ▸ ⟨X, hX, rfl⟩
    obtain ⟨i, hi⟩ := hi
    obtain ⟨n, hn⟩ := h i
    refine ⟨n, ?_⟩
    rw [← hn, hi]
    exact GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb X

/-- **Weak integrality through the Grothendieck ring** (the remark after Definition 9.6.1). A
fusion category is weakly integral exactly when its Grothendieck ring, with the basis formed by
the classes of the simple objects, has an integer as Frobenius–Perron dimension. -/
theorem exists_basis_isWeaklyIntegral_iff [IsAlgClosed k] [IsFusion k C] :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = GrothendieckRing.mk a.out) ∧
        (IsWeaklyIntegral k C ↔ ∃ n : ℤ, ZPlusRingB.FPdimRing b = n) := by
  obtain ⟨b, hb, h⟩ := GrothendieckRing.exists_basis_finsum_sq_eq_FPdimRing k (C := C)
  refine ⟨b, hb, ?_⟩
  rw [isWeaklyIntegral_iff, ← h]
  rfl

/-- A pointed fusion category is integral: its simple objects are invertible, so they have
Frobenius–Perron dimension `1`. -/
theorem IsPointed.isIntegral [IsFusion k C] (h : IsPointed C) : IsIntegral k C :=
  (isIntegral_iff_forall_simple k).2 fun X hX =>
    ⟨1, by rw [(isPointed_iff_forall_simple_FPdim_eq_one k).1 h X hX, Int.cast_one]⟩

/-- A pointed fusion category is weakly integral: its Frobenius–Perron dimension is the
number of isomorphism classes of its simple objects. -/
theorem IsPointed.isWeaklyIntegral [IsAlgClosed k] [IsFusion k C] (h : IsPointed C) :
    IsWeaklyIntegral k C :=
  ⟨inferInstance, rank C, by rw [(isPointed_iff_FPdimCat_eq_rank k).1 h, Int.cast_natCast]⟩

/-- **Dimensions of simple objects** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 9.6.9 (i)).
In a weakly integral fusion category the Frobenius–Perron dimension of every simple object is
the square root of a natural number. -/
theorem IsWeaklyIntegral.exists_nat_FPdim_eq_sqrt [IsAlgClosed k] (h : IsWeaklyIntegral k C)
    (X : C) [Simple X] : ∃ n : ℕ, FPdim X = √n := by
  obtain ⟨_, N, hN⟩ := h
  obtain ⟨n, hn⟩ := GrothendieckRing.exists_int_perronEigenvalue_mk_sq k N hN X
  have h0 : (0 : ℝ) ≤ n := hn ▸ sq_nonneg _
  have h1 : 0 ≤ n := by exact_mod_cast h0
  refine ⟨n.toNat, ?_⟩
  have h2 : ((n.toNat : ℕ) : ℝ) = FPdim X ^ 2 := by
    rw [show FPdim X ^ 2 = (n : ℝ) from hn]
    exact_mod_cast Int.toNat_of_nonneg h1
  rw [h2, Real.sqrt_sq (FPdim_nonneg X)]

/-- **The degree is a grading** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 9.6.9 (ii)). In
a weakly integral fusion category, if a simple object `Z` has a non-zero morphism to the
tensor product `X ⊗ Y` of two simple objects, then `FPdim X * FPdim Y * FPdim Z` is an
integer. -/
theorem IsWeaklyIntegral.exists_int_FPdim_mul_mul [IsAlgClosed k] (h : IsWeaklyIntegral k C)
    (X Y Z : C) [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    ∃ n : ℤ, FPdim X * FPdim Y * FPdim Z = n := by
  obtain ⟨_, N, hN⟩ := h
  exact GrothendieckRing.exists_int_perronEigenvalue_mk_mul_mul k N hN X Y Z f hf

/-- In a weakly integral fusion category, if a simple object `Z` has a non-zero morphism to
the tensor product `X ⊗ Y` of two simple objects, then `FPdim X * FPdim Y` is a rational
multiple of `FPdim Z`: the class of `FPdim Z ^ 2` modulo squares of rational numbers is the
product of the classes of `FPdim X ^ 2` and `FPdim Y ^ 2`. -/
theorem IsWeaklyIntegral.exists_rat_FPdim_mul_eq [IsAlgClosed k] (h : IsWeaklyIntegral k C)
    (X Y Z : C) [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    ∃ q : ℚ, FPdim X * FPdim Y = q * FPdim Z := by
  obtain ⟨n, hn⟩ := h.exists_int_FPdim_mul_mul k X Y Z f hf
  obtain ⟨hF, N, hN⟩ := h
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_int_perronEigenvalue_mk_sq k N hN Z
  have hZ : (1 : ℝ) ≤ FPdim Z := one_le_FPdim k Z (Simple.not_isZero Z)
  have hm' : FPdim Z ^ 2 = (m : ℝ) := hm
  refine ⟨n / m, ?_⟩
  have hZ0 : FPdim Z ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by rw [← hm']; positivity
  push_cast
  rw [← hn, ← hm']
  field_simp

/-- **Odd dimension** (Etingof–Gelaki–Nikshych–Ostrik, Corollary 9.6.10). A fusion category
over an algebraically closed field whose Frobenius–Perron dimension is an odd integer is
integral. -/
theorem isIntegral_of_odd_FPdimCat [IsAlgClosed k] [IsFusion k C] (n : ℤ)
    (hn : FPdimCat k C = n) (hodd : Odd n) : IsIntegral k C :=
  (isIntegral_iff_forall_simple k).2 fun X _ =>
    GrothendieckRing.exists_int_perronEigenvalue_mk_of_odd k n hn hodd X

/-- A weakly integral fusion category over an algebraically closed field that is not integral
has even Frobenius–Perron dimension, as the Ising categories, of dimension `4`, do. -/
theorem exists_even_FPdimCat_of_not_isIntegral [IsAlgClosed k] [IsFusion k C]
    (h : IsWeaklyIntegral k C) (hC : ¬ IsIntegral k C) : ∃ n : ℤ, Even n ∧ FPdimCat k C = n := by
  obtain ⟨_, n, hn⟩ := h
  exact ⟨n, Int.not_odd_iff_even.1 fun hodd => hC (isIntegral_of_odd_FPdimCat k n hn hodd), hn⟩

end Fusion

section Vec

variable (k : Type w) [Field k]

/-- Finite-dimensional vector spaces form an integral category: the Frobenius–Perron
dimension of a vector space is its dimension. -/
theorem isIntegral_fgModuleCat : IsIntegral k (FGModuleCat.{w} k) :=
  ⟨fgModuleCat_isFusion, fun V => ⟨finrank k V, by rw [FPdim_fgModuleCat]; simp⟩⟩

/-- Finite-dimensional vector spaces over an algebraically closed field form a weakly integral
category, of dimension `1`. -/
theorem isWeaklyIntegral_fgModuleCat [IsAlgClosed k] : IsWeaklyIntegral k (FGModuleCat.{w} k) :=
  ⟨fgModuleCat_isFusion, 1, by rw [FPdimCat_fgModuleCat]; simp⟩

/-- Finite-dimensional rational vector spaces form an integral category. -/
theorem isIntegral_fgModuleCat_rat : IsIntegral ℚ (FGModuleCat ℚ) :=
  isIntegral_fgModuleCat ℚ

/-- The unit object must have only the scalars as endomorphisms: finite-dimensional complex
vector spaces, in which every object has an integer as Frobenius–Perron dimension, are not
integral over the real numbers. -/
theorem not_isIntegral_real_complex : ¬ IsIntegral ℝ (FGModuleCat.{0} ℂ) := fun h =>
  not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.1.unit_end).2

end Vec

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The representations of a finite group whose order is invertible in the field form an
integral category: the Frobenius–Perron dimension of a representation is its dimension. -/
theorem isIntegral_fdRep : IsIntegral k (FDRep k G) :=
  ⟨fdRep_isFusion k G, fun V => ⟨finrank k V, by rw [FPdim_fdRep]; simp⟩⟩

/-- The representations of a finite group whose order is invertible in an algebraically closed
field form a weakly integral category. -/
theorem isWeaklyIntegral_fdRep [IsAlgClosed k] : IsWeaklyIntegral k (FDRep k G) :=
  isIntegral_fdRep.isWeaklyIntegral k

end Rep

section Functor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (k' : Type w) [Field k'] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k' D] [MonoidalCategory D]

/-- **Integrality descends along exact monoidal functors.** If a monoidal functor between
fusion categories preserves zero morphisms, finite limits and finite colimits, and its target
is integral, then its source is integral: such a functor preserves Frobenius–Perron
dimensions. -/
theorem IsIntegral.of_functor (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : IsIntegral k' D) :
    IsIntegral k C := by
  obtain ⟨hD, h⟩ := h
  refine ⟨inferInstance, fun X => ?_⟩
  obtain ⟨n, hn⟩ := h (F.obj X)
  exact ⟨n, by rw [← hn, FPdim_map_obj k k' F X]⟩

attribute [local instance] fgModuleCat_isFusion in
/-- **Fibre functors.** A fusion category with an exact monoidal functor to finite-dimensional
vector spaces, such as the representations of a semisimple Hopf algebra with the functor that
forgets the action, is integral, and the Frobenius–Perron dimension of an object is the
dimension of its vector space. -/
theorem isIntegral_of_fibreFunctor (F : C ⥤ FGModuleCat.{w} k) [F.Monoidal]
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsIntegral k C ∧ ∀ X : C, FPdim X = finrank k (F.obj X) :=
  ⟨IsIntegral.of_functor k k F (isIntegral_fgModuleCat k), fun X => by
    rw [← FPdim_map_obj k k F X, FPdim_fgModuleCat]⟩

end Functor

section Center

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The centre of an integral fusion category is integral**, when it is a fusion category:
the forgetful functor from the Drinfeld centre preserves Frobenius–Perron dimensions. -/
theorem IsIntegral.drinfeldCenter [IsFusion k (DrinfeldCenter C)] (h : IsIntegral k C) :
    IsIntegral k (DrinfeldCenter C) := by
  have hC := h.1
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have h1 : PreservesFiniteLimits (DrinfeldCenter.forget C) :=
    preservesFiniteLimits_of_isSemisimple k _
  have h2 : PreservesFiniteColimits (DrinfeldCenter.forget C) :=
    preservesFiniteColimits_of_isSemisimple k _
  exact IsIntegral.of_functor k k (DrinfeldCenter.forget C) h

/-- **The centre of an integral fusion category is integral.** Over an algebraically closed
field of characteristic zero the Drinfeld centre of a fusion category is a fusion category, and
the forgetful functor to the category preserves Frobenius–Perron dimensions. -/
theorem IsIntegral.drinfeldCenter_of_charZero [IsAlgClosed k] [CharZero k] (h : IsIntegral k C) :
    IsIntegral k (DrinfeldCenter C) :=
  have := h.1
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero k (C := C)
  h.drinfeldCenter k

end Center

section Pieri

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] (ℓ : ℕ) (W : ℕ → C) (V : C)

/-- **The fusion rules of `C(sl₂, q, ℓ)`** (Exercise 9.6.3). Let `W 0 ≅ 𝟙`, …, `W (ℓ - 2)` be a
complete list of pairwise non-isomorphic simple objects of a category, `W (ℓ - 1)` a zero
object, and `V` an object with `W 0 ⊗ V ≅ W 1` for which the dimensions obey the truncated
Clebsch–Gordan rule `W (n + 1) ⊗ V ≅ W (n + 2) ⊕ W n`.  If the category is a fusion category,
its Frobenius–Perron dimension is `ℓ / (2 sin² (π / ℓ))`, which for `ℓ = 5` and for `ℓ ≥ 7` is
not an integer: the category is not weakly integral.  For `ℓ = 6` the dimension is the
integer `12`, so that case has to be left out. -/
theorem not_isWeaklyIntegral_of_pieri (hℓ : 4 < ℓ) (hℓ' : ℓ ≠ 6)
    (hsimple : ∀ n, n + 1 < ℓ → Simple (W n))
    (hzero : IsZero (W (ℓ - 1))) (hunit : Nonempty (W 0 ≅ 𝟙_ C))
    (h0 : Nonempty (W 0 ⊗ V ≅ W 1))
    (hpieri : ∀ n, n + 2 < ℓ → FPdim (W (n + 1) ⊗ V) = FPdim (W (n + 2)) + FPdim (W n))
    (hinj : ∀ m n, m + 1 < ℓ → n + 1 < ℓ → Nonempty (W m ≅ W n) → m = n)
    (hsurj : ∀ X : C, Simple X → ∃ n, n + 1 < ℓ ∧ Nonempty (X ≅ W n)) :
    ¬ IsWeaklyIntegral k C := by
  rintro ⟨_, hn⟩
  rw [QuantumSl2.FPdimCat_eq_of_pieri k ℓ W V (by omega) hsimple hzero hunit h0 hpieri hinj
    hsurj] at hn
  have h2 := (QuantumSl2.exists_int_eq_div_sin_sq_iff ℓ (by omega)).1 hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
  omega

end Pieri

section Verlinde

open QuantumSl2

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ}

/-- **The category `C(sl₂, q, ℓ)`** (Exercise 9.6.3). When `q ^ 2 = s ^ 4` is a primitive root
of unity of order `ℓ`, with `ℓ = 5` or `ℓ ≥ 7`, the Verlinde category of quantum `sl₂` is not
weakly integral: its Frobenius–Perron dimension `ℓ / (2 sin² (π / ℓ))` is not an integer. -/
theorem not_isWeaklyIntegral_verlindeCat [IsAlgClosed k] (hℓ : 4 < ℓ) (hℓ' : ℓ ≠ 6)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) : ¬ IsWeaklyIntegral k (VerlindeCat s) := by
  rintro ⟨_, hn⟩
  rw [VerlindeCat.FPdimCat_eq (by omega) hs] at hn
  have h2 := (exists_int_eq_div_sin_sq_iff ℓ (by omega)).1 hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
  omega

/-- For `ℓ = 4` the Verlinde category of quantum `sl₂` is weakly integral, of Frobenius–Perron
dimension `4`, and not integral: the image of the fundamental module is a simple object of
dimension `√2`. -/
theorem isWeaklyIntegral_verlindeCat_four [IsAlgClosed k]
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    IsWeaklyIntegral k (VerlindeCat s) ∧
      (∃ _ : IsFusion k (VerlindeCat s), FPdimCat k (VerlindeCat s) = 4) ∧
      ¬ IsIntegral k (VerlindeCat s) ∧ ∃ X : VerlindeCat s, Simple X ∧ FPdim X = √2 := by
  have hF := VerlindeCat.isFusion (by norm_num) hs
  have hdim : FPdimCat k (VerlindeCat s) = 4 := by
    rw [VerlindeCat.FPdimCat_eq (by norm_num) hs, Nat.cast_ofNat, Real.sin_pi_div_four]
    have h2 : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2]
    norm_num
  have hne : (s : k) ^ 4 ≠ -1 := fun h =>
    hs.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by norm_num) (show 2 < 4 by norm_num)
      (by rw [h]; norm_num)
  have hW : FPdim (VerlindeCat.fundamental s) = √2 := VerlindeCat.FPdim_fundamental_of_four hs
  refine ⟨⟨hF, 4, by rw [hdim]; norm_num⟩, ⟨hF, hdim⟩, ?_,
    _, VerlindeCat.simple_fundamental s hne, hW⟩
  rintro ⟨_, hint⟩
  obtain ⟨n, hn⟩ := hint (VerlindeCat.fundamental s)
  rw [hW] at hn
  exact irrational_sqrt_two ⟨n, by rw [hn]; norm_cast⟩

/-- For `ℓ = 3` the Verlinde category of quantum `sl₂` is integral, of Frobenius–Perron
dimension `2`: its two simple objects have dimension `1`. -/
theorem isIntegral_verlindeCat_three [IsAlgClosed k] (hs : IsPrimitiveRoot ((s : k) ^ 4) 3) :
    IsIntegral k (VerlindeCat s) ∧
      ∃ _ : IsFusion k (VerlindeCat s), FPdimCat k (VerlindeCat s) = 2 := by
  have hF := VerlindeCat.isFusion (by norm_num) hs
  have hsin : Real.sin (Real.pi / ((3 : ℕ) : ℝ)) = √3 / 2 := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_three]
  have h3 : (√3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(isIntegral_iff_forall_simple k).2 fun X hX => ?_, ?_⟩
  · obtain ⟨n, hn, ⟨e⟩⟩ := VerlindeCat.exists_weylSeq_iso_of_simple (by norm_num) hs X hX
    refine ⟨1, ?_⟩
    rw [FPdim_eq_of_iso e, VerlindeCat.FPdim_weylSeq (by norm_num) hs (by omega), hsin]
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · rw [show ((0 + 1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
        Real.sin_pi_div_three]
      have : (√3 : ℝ) ≠ 0 := by positivity
      field_simp
      norm_num
    · rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
        push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      have : (√3 : ℝ) ≠ 0 := by positivity
      field_simp
      norm_num
  · refine ⟨hF, ?_⟩
    rw [VerlindeCat.FPdimCat_eq (by norm_num) hs, hsin, h3]
    norm_num

end Verlinde

section TambaraYamagami

open TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- A Tambara–Yamagami category over an algebraically closed field is weakly integral: its
dimension is `2 |A|`. -/
theorem isWeaklyIntegral_TY [IsAlgClosed k] (d : Datum k A) : IsWeaklyIntegral k (TY d).1 :=
  ⟨isFusion d, 2 * Fintype.card A, by rw [FPdimCat_TY]; simp⟩

/-- A Tambara–Yamagami category is integral exactly when the order of the group is a square:
its non-invertible simple object has dimension `√|A|`. -/
theorem isIntegral_TY_iff (d : Datum k A) :
    IsIntegral k (TY d).1 ↔ IsSquare (Fintype.card A) := by
  constructor
  · intro h
    by_contra hsq
    exact not_exists_int_FPdim_X_none d hsq (h.2 _)
  · intro h
    exact ⟨isFusion d, fun Y => exists_int_FPdim_of_isSquare d h Y⟩

/-- The order of the group with two elements is not a square. -/
theorem not_isSquare_card_zmod_two : ¬ IsSquare (Fintype.card (Multiplicative (ZMod 2))) := by
  rw [Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- The Ising categories, the Tambara–Yamagami categories of the group of order two over the
complex numbers, are weakly integral, of dimension `4`. -/
theorem isWeaklyIntegral_ising :
    ∀ d : Datum ℂ (Multiplicative (ZMod 2)), IsWeaklyIntegral ℂ (TY d).1 :=
  fun d => isWeaklyIntegral_TY d

/-- The Ising categories are not integral: one simple object has dimension `√2`. -/
theorem not_isIntegral_ising :
    ∀ d : Datum ℂ (Multiplicative (ZMod 2)), ¬ IsIntegral ℂ (TY d).1 :=
  fun d h => not_isSquare_card_zmod_two ((isIntegral_TY_iff d).1 h)

/-- Weak integrality does not imply integrality: there is an Ising category, and it is weakly
integral and not integral. -/
theorem exists_isWeaklyIntegral_not_isIntegral :
    ∃ d : Datum ℂ (Multiplicative (ZMod 2)),
      IsWeaklyIntegral ℂ (TY d).1 ∧ ¬ IsIntegral ℂ (TY d).1 := by
  obtain ⟨d⟩ := nonempty_datum_of_isAlgClosed ℂ (Multiplicative (ZMod 2))
  exact ⟨d, isWeaklyIntegral_ising d, not_isIntegral_ising d⟩

end TambaraYamagami

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k]

/-- A Fibonacci category over an algebraically closed field is not weakly integral: its
dimension is `(5 + √5) / 2`. -/
theorem not_isWeaklyIntegral_fib [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    ¬ IsWeaklyIntegral k (Fib d) :=
  fun ⟨_, h⟩ => not_exists_int_FPdimCat_Fib d h

/-- A Fibonacci category is not integral: the object `τ` has the golden ratio as
dimension. -/
theorem not_isIntegral_fib (d : FSymbol.Fibonacci.Datum k) : ¬ IsIntegral k (Fib d) :=
  fun h => not_exists_int_FPdim_obj_one d (h.2 _)

/-- The complex Fibonacci category is not weakly integral. -/
theorem not_isWeaklyIntegral_fib_complex : ¬ IsWeaklyIntegral ℂ (Fib complexDatum) :=
  not_isWeaklyIntegral_fib complexDatum

end Fibonacci

end TensorCat
