/-
Statements on Lusztig's canonical basis of the algebra `f`.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.QuantumGroup.LusztigPBW
import Canon.QuantumGroup.LusztigComul
import Canon.RootSystem.Basic
import Canon.RootSystem.ReducedWord

/-!
# Lusztig's canonical basis of `f`: statements
-/

namespace QuantumGroup

/-- Existence and uniqueness of Lusztig's canonical basis of `f`.  For every Cartan datum the
canonical basis is a basis of the integral form `A_f` over `ℤ[q, q⁻¹]` that is fixed elementwise
by the bar involution and almost orthonormal, and it contains `1`; two bases with these
properties differ by a bijection changing each element at most by a sign; and in finite type, for
every reduced word of the longest element of the Weyl group, the canonical basis is in bijection
with the PBW monomials of that word, each element being congruent to its monomial modulo the
`q ℤ[q]`-span of the PBW monomials.

Catalogue: qt-thm-lusztig-canonical-basis-of-the-negative-half
First proved or stated (we believe): Lusztig (1990), Canonical bases arising from quantized enveloping algebras [simply laced finite types]; Lusztig (1991), Quivers, perverse sheaves, and quantized enveloping algebras [symmetric data]; Lusztig (1993), Introduction to Quantum Groups [symmetrizable data]. -/
theorem lusztig_canonical_basis_negative_half {I : Type*} [Fintype I] (C : CartanDatum I) :
    (LusztigAlgebraB.IsCanonicalBasisUpToSign C (LusztigAlgebraB.canonicalBasis C) ∧
      (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.canonicalBasis C) ∧
    (∀ B B' : Set (LusztigAlgebraB C),
      LusztigAlgebraB.IsCanonicalBasisUpToSign C B → (1 : LusztigAlgebraB C) ∈ B →
      LusztigAlgebraB.IsCanonicalBasisUpToSign C B' → (1 : LusztigAlgebraB C) ∈ B' →
      ∃ e : B ≃ B', ∀ b : B, (e b : LusztigAlgebraB C) = b ∨ (e b : LusztigAlgebraB C) = -b) ∧
    (C.IsFiniteType → ∀ w : List I, C.IsLongestWord w →
      ∃ e : LusztigAlgebraB.canonicalBasis C ≃ LusztigAlgebraB.pbwMonomials C w,
        ∀ b : LusztigAlgebraB.canonicalBasis C,
          (b : LusztigAlgebraB C) - e b ∈
            Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
              ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' LusztigAlgebraB.pbwMonomials C w)) :=
  sorry

/-- Lusztig's positivity of the structure constants of the canonical basis.  For a symmetric
Cartan datum, one with `i · i = 2` for every `i`, the canonical basis `B` of `f`, which is a
canonical basis up to signs with its signs fixed from `1`, contains `1` and all divided powers
`θ_i^(n)`; the products `b b'` of elements of `B` are combinations of elements of `B` with
coefficients in `ℕ[q, q⁻¹]`, and the images `r (b)` are combinations of the `b' ⊗ b''` with
coefficients in `ℕ[q, q⁻¹]`; in both cases the coefficients are unique.

Catalogue: qt-thm-positivity-of-the-canonical-basis-structure-constants
First proved or stated (we believe): Lusztig (1991), Quivers, perverse sheaves, and quantized enveloping algebras. -/
theorem lusztig_canonical_basis_positivity {I : Type*} [Finite I] (C : CartanDatum I)
    (hC : ∀ i, C.pairing i i = 2) :
    LusztigAlgebraB.IsCanonicalBasisUpToSign C (LusztigAlgebraB.canonicalBasis C) ∧
      ((1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.canonicalBasis C ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ LusztigAlgebraB.canonicalBasis C) ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C, ∀ b' ∈ LusztigAlgebraB.canonicalBasis C,
        ∃ c : LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C,
        ∃ d : LusztigAlgebraB.canonicalBasis C × LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C) (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : LusztigAlgebraB.canonicalBasis C × LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
            LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C) (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) :=
  sorry

end QuantumGroup
