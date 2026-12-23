import Canon.Other.Proofs.QuantumGroup.Cluster.ThetaFunction
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Frame

/-!
# Pointed expansions in the quantum torus of a seed

An element of the skew field is expanded at the exponent `m` in a seed when it is `z^m` times a
Laurent polynomial in the monomials `z^(B n)` with coefficient one at `n = 0`. A theta function is
such an element whose coefficient series is the theta series of `m`.

## Main definitions

* `Canon.QuantumSeed.IsPointedExpansion`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F]

/-- The element `f` is `∑ P n z^m z^(B n)` in the torus of `S`, the sum finite and `P 0 = 1`. -/
def IsPointedExpansion (S : QuantumSeed v F ex) (m : ι → ℤ) (P : (ex →₀ ℕ) → ℤ[T;T⁻¹]) (f : F) :
    Prop :=
  P 0 = 1 ∧ ∃ s : Finset (ex →₀ ℕ), (∀ n, n ∉ s → P n = 0) ∧
    f = ∑ n ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) •
      (S.M m * S.M (seriesExponent S.B n))

/-- The exponent of a degree determines it. -/
lemma seriesExponent_injective (S : QuantumSeed v F ex) :
    Function.Injective (seriesExponent (ι := ι) S.B) := by
  intro n n' h
  ext j
  have key : ∀ n : ex →₀ ℕ, (S.Λ *ᵥ seriesExponent S.B n) j = S.compatDiag j * n j := fun n => by
    rw [seriesExponent, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j (fun i _ hij => ?_) fun h => absurd (Finset.mem_univ _) h,
      compatDiag, S.compatible.choose_spec.2, if_pos rfl]
    rw [S.compatible.choose_spec.2, if_neg fun e => hij (Subtype.ext e.symm), zero_mul]
  have := key n
  rw [h, key n'] at this
  exact_mod_cast (mul_left_cancel₀ (S.compatDiag_pos j).ne' this).symm

/-- The coefficients as a series over `ℚ(v)`. -/
def ratSeries (P : (ex →₀ ℕ) → ℤ[T;T⁻¹]) (n : ex →₀ ℕ) : RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) qUnit (P n)

/-- A pointed expansion whose series is the theta series of its exponent is a theta function. -/
lemma IsPointedExpansion.isThetaFunction {S : QuantumSeed v F ex} {m : ι → ℤ}
    {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F} (h : S.IsPointedExpansion m P f)
    (hP : IsThetaSeries S.B S.Λ m (ratSeries P)) : S.IsThetaFunction m f :=
  let ⟨_, s, hs, hf⟩ := h
  ⟨s, P, hs, hP, hf⟩

end Canon.QuantumSeed
