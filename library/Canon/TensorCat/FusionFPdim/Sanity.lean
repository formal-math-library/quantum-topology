/-
Tests for the Frobenius–Perron dimension of a fusion category.
-/
import Canon.TensorCat.FusionFPdim
import Canon.TensorCat.FPdim.Sanity
import Canon.TensorCat.FrobeniusPerronDimension
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.VecG.Pointed

/-!
# Tests for `TensorCat.fusionFPdim`

* It is `TensorCat.FPdimCat`, and the second entry of `TensorCat.frobeniusPerronDimension`.
* Every fusion category: the sum of the squares of the Frobenius–Perron dimensions over any
  representatives of the isomorphism classes of simple objects, a finite sum; an algebraic
  integer; at least the number of these classes and at least `1`, with equality to the number
  of classes exactly when all simple objects have dimension `1`.
* Values: `1` for vector spaces; the sum of the squares of the dimensions of the simple
  representations for the representations of a finite group, which is the order of the group
  (the dimension of the group algebra), so `2` for the group of order two and `p` for the cyclic
  group of prime order `p`; the order of `G` for the `G`-graded vector spaces with any
  `3`-cocycle; `(5 + √5) / 2` for a Fibonacci category, which is no natural number, so not the
  number of classes; `2 |A|` for the Tambara–Yamagami category of a finite abelian group `A`, so
  `4` for a group of order two, the dimension of an Ising category.
-/

namespace TensorCat

namespace FusionFPdimSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion
  FSymbol.Fibonacci.Fib.isFusion TambaraYamagami.isFusion

/-! ### Every fusion category -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of a fusion category is `TensorCat.FPdimCat`. -/
theorem fusionFPdim_eq_FPdimCat : fusionFPdim k C = FPdimCat k C :=
  rfl

/-- The Frobenius–Perron dimension of a fusion category is the second entry of the pair
`TensorCat.frobeniusPerronDimension`. -/
theorem fusionFPdim_eq_snd : fusionFPdim k C = (frobeniusPerronDimension k C).2 :=
  rfl

/-- **One representative for each class.** The Frobenius–Perron dimension of a fusion category
adds up the squared dimensions `FPdim (r a) ^ 2` of simple objects, with one term for each
isomorphism class `a` and any choice `r` of representatives of these classes. -/
theorem fusionFPdim_eq_finsum_sq (r : SimpleClass C → C) (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    fusionFPdim k C = ∑ᶠ a : SimpleClass C, FPdim (r a) ^ 2 :=
  FPdimSanity.FPdimCat_eq_finsum_of_iso k r hr

/-- **A finite sum.** With the classes of simple objects enumerated, the Frobenius–Perron
dimension of a fusion category is the finite sum of the squared dimensions over them. -/
theorem fusionFPdim_eq_sum [Fintype (SimpleClass C)] :
    fusionFPdim k C = ∑ a : SimpleClass C, FPdim a.out ^ 2 :=
  FPdimSanity.FPdimCat_eq_sum k

/-- The Frobenius–Perron dimension of a fusion category is an algebraic integer. -/
theorem isIntegral_fusionFPdim : IsIntegral ℤ (fusionFPdim k C) :=
  FPdimSanity.isIntegral_FPdimCat k

/-- The Frobenius–Perron dimension of a fusion category is at least its number of classes of
simple objects. -/
theorem rank_le_fusionFPdim : (rank C : ℝ) ≤ fusionFPdim k C :=
  FPdimSanity.rank_le_FPdimCat k

/-- The Frobenius–Perron dimension of a fusion category is at least `1`. -/
theorem one_le_fusionFPdim : 1 ≤ fusionFPdim k C :=
  FPdimSanity.one_le_FPdimCat k

/-- **Pointed fusion categories.** All simple objects have Frobenius–Perron dimension `1`
exactly when the Frobenius–Perron dimension of the category is its number of classes of simple
objects. -/
theorem forall_simple_FPdim_eq_one_iff :
    (∀ X : C, Simple X → FPdim X = 1) ↔ fusionFPdim k C = rank C :=
  FPdimSanity.forall_simple_FPdim_eq_one_iff k

end Fusion

/-! ### Vector spaces and representations of finite groups -/

/-- The category of finite-dimensional vector spaces has Frobenius–Perron dimension `1`. -/
theorem fusionFPdim_fgModuleCat (k : Type w) [Field k] [IsAlgClosed k] :
    fusionFPdim k (FGModuleCat.{w} k) = 1 :=
  FPdimSanity.FPdimCat_fgModuleCat k

/-- The category of complex vector spaces has Frobenius–Perron dimension `1`. -/
theorem fusionFPdim_complex : fusionFPdim ℂ (FGModuleCat.{0} ℂ) = 1 :=
  fusionFPdim_fgModuleCat ℂ

/-- The category of the representations of a finite group whose order is invertible in `k` has
for Frobenius–Perron dimension the sum of the squares of the dimensions of the simple
representations. -/
theorem fusionFPdim_fdRep {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
    [Finite G] [NeZero (Nat.card G : k)] :
    fusionFPdim k (FDRep k G) = ∑ᶠ a : SimpleClass (FDRep k G), (finrank k a.out : ℝ) ^ 2 :=
  FPdimSanity.FPdimCat_fdRep

attribute [local instance] FPdimSanity.neZero_card_units_int_complex in
/-- The category of the complex representations of the group of order two has Frobenius–Perron
dimension `2`. -/
theorem fusionFPdim_fdRep_complex_units_int : fusionFPdim ℂ (FDRep ℂ ℤˣ) = 2 :=
  FPdimSanity.FPdimCat_fdRep_complex_units_int

/-- **Representations of a semisimple Hopf algebra.** For the group algebra `k[G]` of a finite
group whose order is invertible in `k`, the category of representations has for
Frobenius–Perron dimension the order of the group, the dimension of the Hopf algebra. -/
theorem fusionFPdim_fdRep_eq_card {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
    [Finite G] [NeZero (Nat.card G : k)] :
    fusionFPdim k (FDRep k G) = Nat.card G := by
  have hfin : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (SimpleClass (FDRep k G))
  rw [fusionFPdim_fdRep, finsum_eq_sum_of_fintype, ← fdRep_sum_sq_finrank k G, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_pow]

/-- The order of the cyclic group of order `n ≠ 0` is not zero in the complex numbers. -/
theorem neZero_card_zmod_complex (n : ℕ) [NeZero n] :
    NeZero (Nat.card (Multiplicative (ZMod n)) : ℂ) :=
  ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Nat.cast_ne_zero.2 (NeZero.ne n)⟩

attribute [local instance] neZero_card_zmod_complex in
/-- **Fusion categories of prime dimension.** The complex representations of the cyclic group
of prime order `p` form a fusion category of Frobenius–Perron dimension `p`. -/
theorem fusionFPdim_fdRep_zmod_prime (p : ℕ) [Fact p.Prime] :
    fusionFPdim ℂ (FDRep ℂ (Multiplicative (ZMod p))) = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [fusionFPdim_fdRep_eq_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-! ### Pointed categories -/

/-- The category `Vec_G^ω` of `G`-graded vector spaces, with the associativity constraint of a
`3`-cocycle `ω`, has for Frobenius–Perron dimension the order of `G`. -/
theorem fusionFPdim_vecG (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : fusionFPdim k (VecG k ω) = Nat.card G :=
  VecG.FPdimCat_eq k ω

/-- A second fusion category of prime Frobenius–Perron dimension `p`: the vector spaces graded
by the cyclic group of order `p`, for any `3`-cocycle. -/
theorem fusionFPdim_vecG_zmod_prime (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) :
    fusionFPdim k (VecG k ω) = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [fusionFPdim_vecG, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-! ### Fibonacci and Tambara–Yamagami categories -/

/-- A Fibonacci category has Frobenius–Perron dimension `(5 + √5) / 2`. -/
theorem fusionFPdim_fibonacci {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) :
    fusionFPdim k (FSymbol.Fibonacci.Fib d) = (5 + √5) / 2 :=
  FPdimSanity.FPdimCat_fibonacci_eq d

/-- The Frobenius–Perron dimension of a Fibonacci category is not its number of classes of
simple objects: it is not a natural number. -/
theorem fusionFPdim_fibonacci_ne_natCast {k : Type} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) (n : ℕ) :
    fusionFPdim k (FSymbol.Fibonacci.Fib d) ≠ n := by
  rw [fusionFPdim_fibonacci]
  intro h
  have h5 : Irrational (√(5 : ℝ)) := by
    have := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
    simpa using this
  exact h5.ne_rat (2 * n - 5) (by push_cast; linarith)

/-- The Tambara–Yamagami category of a finite abelian group `A` has Frobenius–Perron dimension
`2 |A|`. -/
theorem fusionFPdim_tambaraYamagami {k : Type} [Field k] [IsAlgClosed k] {A : Type}
    [CommGroup A] [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A) :
    fusionFPdim k (TambaraYamagami.TY d).1 = 2 * (Fintype.card A : ℝ) :=
  FPdimSanity.FPdimCat_tambaraYamagami d

/-- **Ising categories.** The Tambara–Yamagami category of a group of order two, a category
with the Ising fusion rules, has Frobenius–Perron dimension `4`. -/
theorem fusionFPdim_tambaraYamagami_of_card_eq_two {k : Type} [Field k] [IsAlgClosed k]
    {A : Type} [CommGroup A] [Fintype A] [DecidableEq A] (d : TambaraYamagami.Datum k A)
    (hA : Fintype.card A = 2) : fusionFPdim k (TambaraYamagami.TY d).1 = 4 := by
  rw [fusionFPdim_tambaraYamagami, hA]
  norm_num

end FusionFPdimSanity

end TensorCat
