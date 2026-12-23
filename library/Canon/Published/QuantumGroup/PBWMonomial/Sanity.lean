import Canon.Lemmas.Links.QuantumGroup.PBWMonomial
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published.QuantumGroup.PBWMonomial

/-!
# Tests for the PBW monomials with given exponents

* The image of a monomial in the quantized enveloping algebra is `E^(c)`, and the monomial is the
  only element with this image; the monomials of one letter are the divided powers of `θ_i`, and
  those of two letters `i`, `j` with `a i j = -1` are `(θ_i θ_j - q_i θ_j θ_i)^(b) θ_i^(a)`.
* For a longest word the monomials are those of Lusztig for the opposite word.
* Monomials with different exponents are orthogonal for Lusztig's form, and the norm of a monomial
  is a product over the letters of the word; so the monomials are linearly independent, and for a
  longest word they span `f`.  The longest word `0, 1, 0` of type `A₂` is an example.
-/

namespace Published.QuantumGroup.PBWMonomialSanity

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {w : List I} (hw : C.IsReducedWord w)

/-- The image of a PBW monomial of `f` in the quantized enveloping algebra is the monomial `E^(c)`
with the same exponents. -/
theorem toUqPos_pbwMonomial (c : Fin w.length → ℕ) :
    LusztigAlgebraB.toUqPos C (pbwMonomial hC hw c) =
      Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c :=
  QuantumGroup.toUqPos_pbwMonomial hC hw c

/-- A PBW monomial is the only element of `f` with its image in the quantized enveloping
algebra. -/
theorem eq_pbwMonomial_iff (c : Fin w.length → ℕ) (x : LusztigAlgebraB C) :
    x = pbwMonomial hC hw c ↔ LusztigAlgebraB.toUqPos C x =
      Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c :=
  QuantumGroup.eq_pbwMonomial_iff hC hw c x

/-- **The monomials of Lusztig.**  Let a longest word `w` send every simple root `α_i` to
`-α_(σ i)`.  The PBW monomials of `w` are those that Lusztig attaches to the word `w` read backwards
with `σ` applied to its letters. -/
theorem range_pbwMonomial (hw : C.IsLongestWord w) {σ : I → I}
    (hσ : ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1) :
    Set.range (pbwMonomial hC hw.1) = LusztigAlgebraB.pbwMonomials C (w.map σ).reverse :=
  QuantumGroup.range_pbwMonomial hC hw hσ

/-- The PBW monomials of a word of one letter are the divided powers of `θ_i`. -/
theorem pbwMonomial_singleton {i : I} (hi : C.IsReducedWord [i]) (n : ℕ) :
    pbwMonomial hC hi ![n] =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n := by
  refine ((eq_pbwMonomial_iff hC hi _ _).mpr ?_).symm
  have hθ : LusztigAlgebraB.toUqPos C (LusztigAlgebraB.theta C i) = _ :=
    LusztigAlgebraB.toUq_theta hC i
  rw [map_dividedPower, hθ, ← dividedPower_inv]
  simp [Uq.posDividedMonomial, Uq.posRootVector, rootVectorE]

/-- For two letters `i`, `j` with `a i j = -1` the monomials of `f` are
`(θ_i θ_j - q_i θ_j θ_i)^(b) θ_i^(a)`. -/
theorem pbwMonomial_pair {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (hw : C.IsReducedWord [i, j]) (a b : ℕ) :
    pbwMonomial hC hw ![a, b] =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j -
            (RatFunc.X : RatFunc ℚ) ^ C.d i •
              (LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i)) b *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) a := by
  refine ((eq_pbwMonomial_iff hC hw _ _).mpr ?_).symm
  have hθ : ∀ i, LusztigAlgebraB.toUqPos C (LusztigAlgebraB.theta C i) = _ :=
    LusztigAlgebraB.toUq_theta hC
  rw [map_mul, map_dividedPower, map_dividedPower, map_sub, map_smul, map_mul, map_mul, hθ, hθ,
    ← dividedPower_inv, ← dividedPower_inv (_ ^ C.d i)]
  simp [Uq.posDividedMonomial, Uq.posRootVector, rootVectorE, braidSubst, dividedPowerB, hij, h,
    qFactorial, Finset.sum_range_succ, qInt, sub_eq_add_neg]

/-- **Orthogonality and norms.**  Lusztig's form of two PBW monomials is `0` if their exponents
differ, and `∏_r ∏_(s = 1)^(c_r) (1 - q_(i_r) ^ (2 s))⁻¹` if not. -/
theorem form_pbwMonomial (c c' : Fin w.length → ℕ) :
    LusztigAlgebraB.form C (pbwMonomial hC hw c) (pbwMonomial hC hw c') =
      if c = c' then ∏ r : Fin w.length, ∏ s ∈ Finset.range (c r),
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)))⁻¹ else 0 :=
  QuantumGroup.form_pbwMonomial hC hw c c'

/-- Different exponents give different monomials, and these are linearly independent. -/
theorem linearIndependent_pbwMonomial :
    LinearIndependent (RatFunc ℚ) (pbwMonomial hC hw) :=
  QuantumGroup.linearIndependent_pbwMonomial hC hw

/-- The PBW monomials of a longest word span `f`. -/
theorem span_range_pbwMonomial (hw : C.IsLongestWord w) :
    Submodule.span (RatFunc ℚ) (Set.range (pbwMonomial hC hw.1)) = ⊤ :=
  QuantumGroup.span_range_pbwMonomial hC hw

/-- In type `A₂` the PBW monomials of the longest word `0, 1, 0` are a basis of `f`. -/
theorem typeA2_basis :
    LinearIndependent (RatFunc ℚ) (pbwMonomial (CartanDatum.isFiniteType_typeA 2)
      CartanDatum.isLongestWord_typeA_two.1) ∧
    Submodule.span (RatFunc ℚ) (Set.range (pbwMonomial (CartanDatum.isFiniteType_typeA 2)
      CartanDatum.isLongestWord_typeA_two.1)) = ⊤ :=
  ⟨linearIndependent_pbwMonomial _ _, span_range_pbwMonomial _ CartanDatum.isLongestWord_typeA_two⟩

end Published.QuantumGroup.PBWMonomialSanity
