import Canon.PropertyF.Factor
import Canon.PropertyF.Basic.Sanity
import Canon.Lemmas.PropertyF.SurjectiveFactor

/-!
# Tests for property F as a factorisation through finite groups

On braided fusion categories the factorised form is the same property as
`PropertyF.HasPropertyF`, which asks for finite images. With it every braid acts with finite order
on every space `Hom(a, X^{⊗m})`. It holds for the toric code, for pointed braided fusion categories and for graded lines whose braiding
`q ^ (a * b)` has `q` of finite order; it fails for the lines with `q = 2` and for the Fibonacci
categories.
-/

namespace PropertyF.FactorSanity

open CategoryTheory MonoidalCategory GradedLines

universe w v u

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The factorised form of property F says that the braid group representations on the spaces
`Hom(a, X^{⊗m})`, `a` simple, have finite image. -/
theorem braidRepsFactorThroughFinite_iff_finite_range :
    BraidRepsFactorThroughFinite k C ↔ ∀ (X : C) (m : ℕ) (a : C), Simple a →
      (Set.range (BraidRep.homRep k a X m)).Finite := by
  constructor
  · intro h X m a ha
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · apply BraidRep.finite_range_homRep
      rw [BraidRep.range_rep_of_le_one _ (Nat.zero_le 1)]
      exact Set.finite_singleton 1
    · exact (MonoidHom.finite_range_iff_exists_surjective_factor _).2 (h X m hm a ha)
  · intro h X m _ a ha
    exact (MonoidHom.finite_range_iff_exists_surjective_factor _).1 (h X m a ha)

/-- With property F in the factorised form, every braid on `m ≥ 1` strands acts on every space
`Hom(a, X^{⊗m})`, `a` simple, by a linear map of finite order. -/
theorem exists_pow_homRep_eq_one (h : BraidRepsFactorThroughFinite k C) (X : C) (m : ℕ)
    (a : C) (b : Braid.BraidGroup m) :
    0 < m → Simple a → ∃ n : ℕ, 0 < n ∧ BraidRep.homRep k a X m b ^ n = 1 := by
  intro hm ha
  obtain ⟨G, _, _, π, σ, -, hσ⟩ := h X m hm a ha
  obtain ⟨n, hn, hb⟩ := (isOfFinOrder_of_finite (π b)).exists_pow_eq_one
  refine ⟨n, hn, ?_⟩
  rw [hσ, MonoidHom.comp_apply, ← map_pow, hb, map_one]

end Linear

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [hC : TensorCat.IsFusion k C]

/-- On a braided fusion category the factorised form of property F is the property
`PropertyF.HasPropertyF`. -/
theorem braidRepsFactorThroughFinite_iff_hasPropertyF :
    BraidRepsFactorThroughFinite k C ↔ HasPropertyF k C :=
  (braidRepsFactorThroughFinite_iff_finite_range k).trans (and_iff_right hC).symm

end Fusion

section Examples

/-- The toric code, the Drinfeld centre of the vector spaces graded by the group with two
elements over an algebraically closed field, has property F in the factorised form. -/
theorem braidRepsFactorThroughFinite_toricCode (k : Type u) [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) :
    BraidRepsFactorThroughFinite k (TensorCat.DrinfeldCenter
      (TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) :=
  have h := (Sanity.hasPropertyF_toricCode k h2).2
  have := h.1
  (braidRepsFactorThroughFinite_iff_hasPropertyF k).2 h

/-- A pointed braided fusion category over an algebraically closed field has property F in the
factorised form. -/
theorem braidRepsFactorThroughFinite_pointed {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C] :
    TensorCat.IsPointed C → BraidRepsFactorThroughFinite k C :=
  fun hC => (braidRepsFactorThroughFinite_iff_hasPropertyF k).2 (Sanity.hasPropertyF_pointed hC).2

/-- Over a field, the integer-graded lines with braiding `q ^ (a * b)` have property F in the
factorised form exactly when `q` has finite order. -/
theorem braidRepsFactorThroughFinite_lines_iff_isOfFinOrder {k : Type w} [Field k] (q : kˣ) :
    BraidRepsFactorThroughFinite k (Lines (intBichar q)) ↔ IsOfFinOrder q := by
  rw [braidRepsFactorThroughFinite_iff_finite_range,
    ← Sanity.hasFiniteBraidGroupImages_lines_iff_isOfFinOrder q]
  constructor
  · intro h X n
    exact (BraidRep.finite_range_rep_iff_homRep_self k X n).2
      (h X n (BraidRep.tensorPow X n) (Lines.simple_of_field _))
  · intro h X m a _
    exact BraidRep.finite_range_homRep k a X m (h X m)

/-- The rational lines with the sign braiding `(-1) ^ (a * b)` have property F in the factorised
form. -/
theorem braidRepsFactorThroughFinite_lines_sign :
    BraidRepsFactorThroughFinite ℚ (Lines (intBichar ratNegOne)) :=
  (braidRepsFactorThroughFinite_lines_iff_isOfFinOrder ratNegOne).2
    ((Sanity.hasFiniteBraidGroupImages_lines_iff_isOfFinOrder ratNegOne).1
      Sanity.hasFiniteBraidGroupImages_lines_sign)

/-- The rational lines with braiding `2 ^ (a * b)` do not have property F in the factorised
form. -/
theorem not_braidRepsFactorThroughFinite_lines_two :
    ¬ BraidRepsFactorThroughFinite ℚ (Lines (intBichar ratTwo)) :=
  fun h => not_isOfFinOrder_ratTwo
    ((braidRepsFactorThroughFinite_lines_iff_isOfFinOrder ratTwo).1 h)

/-- A Fibonacci category over a field of characteristic zero, with simple objects `𝟙` and `τ`
and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is a fusion category without property F in the factorised form, whatever
braiding it is given. -/
theorem isFusion_fib_and_not_braidRepsFactorThroughFinite {k : Type v} [Field k] [CharZero k]
    (d : FSymbol.Fibonacci.Datum k) [BraidedCategory (FSymbol.Fibonacci.Fib d)] :
    TensorCat.IsFusion k (FSymbol.Fibonacci.Fib d) ∧
      ¬ BraidRepsFactorThroughFinite k (FSymbol.Fibonacci.Fib d) :=
  have := (Sanity.isFusion_fib_and_not_hasPropertyF d).1
  ⟨this, fun h => (Sanity.isFusion_fib_and_not_hasPropertyF d).2
      ((braidRepsFactorThroughFinite_iff_hasPropertyF k).1 h)⟩

/-- The Fibonacci category over the complex numbers with its braiding at `e^{πi/5}` does not
have property F in the factorised form. -/
theorem not_braidRepsFactorThroughFinite_fib_complex :
    ¬ BraidRepsFactorThroughFinite ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) :=
  fun h => (isFusion_fib_and_not_braidRepsFactorThroughFinite
    FSymbol.Fibonacci.complexDatum).2 h

end Examples

end PropertyF.FactorSanity
