import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.TraceBridge

/-!
# The coloured trace as a Laurent polynomial

The coloured trace of a word is a Laurent polynomial with integer coefficients in `exp (ℏ / 2L)`,
and its value at a root `s` of any parameter is the coloured number of the braid in the Weyl
modules there.

## Main results

* `Canon.FormalQuantumGroup.exists_laurent_colouredTrace`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

open LusztigSpecialisation

variable {I : Type*} {k : Type} [Field k] [Algebra ℚ k] [CharZero k] {D : CartanDatum I}
  {d : I → kˣ} {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) {g : J → I → ℕ} {tops : ∀ j, Fin (size j)}
  [Fintype I] [DecidableEq I] {w : List I}

attribute [local instance] charZero_laurentSeries

/-- The coloured trace of a word is the series at `exp (ℏ / 2L)` of one Laurent polynomial whose
value at every parameter is the coloured number of the braid in Weyl modules. -/
theorem exists_laurent_colouredTrace
    (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (tops j))
    (h : IsStandardData D d w) {n : ℕ} (u : BraidWord n) (f : Fin n → J)
    (hf : ∀ p, f (BraidGroup.toPerm (BraidGroup.ofWord u) p) = f p) :
    ∃ P : ℤ[T;T⁻¹],
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries k))
          (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * (D.weightDenominator : k)⁻¹)) P =
        colouredTrace Λ h f u ∧
      ∀ {K : Type} [Field K] [CharZero K] (ζ s : Kˣ), s ^ D.weightDenominator = ζ →
        IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) (BraidGroup.ofWord u) f
          (LaurentPolynomial.eval₂ (Int.castRingHom K) s P) := by
  obtain ⟨P, hP⟩ := exists_laurent_isColouredInvariant h.isFiniteType g (BraidGroup.ofWord u) f hf
  refine ⟨P, IsFractionRing.injective (PowerSeries k) (LaurentSeries k) ?_, hP⟩
  rw [(isColouredInvariant_colouredTrace Λ hΛ h u f hf).unique h.isFiniteType
    (hP _ _ (laurentParam_inv_weightDenominator_pow D))]
  clear hP
  induction P using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T m a =>
    simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast,
      map_intCast, laurentParam, ← map_zpow]
    rfl

end Canon.FormalQuantumGroup

end
