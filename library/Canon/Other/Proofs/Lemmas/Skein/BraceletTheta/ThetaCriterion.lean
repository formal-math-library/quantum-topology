import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Chamber
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Embedding
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipChain

/-!
# Theta functions from key inequalities in all triangulations

An element of the quantum upper cluster algebra with a pointed expansion in the seed of a
triangulation is a theta function if in every seed that models a triangulation it satisfies the key
inequalities: chambers of triangulations come near every exponent.

## Main results

* `Canon.MarkedSurface.isThetaFunction_of_keySupports`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

open IdealTriangulation QuantumSeed

variable {S : MarkedSurface} {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}

/-- Seeds along a chain of tropical steps are mutation equivalent. -/
private lemma mutationEquivalent_of_tropicalSteps {ι : Type*} [DecidableEq ι] [Fintype ι]
    {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
    {p q : QuantumSeed v F ex × (ι → ℤ)} (h : Relation.ReflTransGen IsTropicalStep p q) :
    MutationEquivalent p.1 q.1 := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => obtain ⟨i, hi, -⟩ := hs; exact ih.trans _ _ _ (.rel _ _ (Or.inl ⟨i, hi⟩))

/-- A pointed expansion of an element of the upper algebra is that of a theta function if the
element has the key inequalities in every model of a triangulation, with witnesses among its degrees
and those of one further element of the same exponents. -/
theorem isThetaFunction_of_keySupports (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    {T : IdealTriangulation S} {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) {m : Fin T.numEdges → ℤ}
    {P : (T.gluing.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹]} {f : D} (hP : Q.IsPointedExpansion m P f)
    (hf : f ∈ Q.quantumUpperClusterAlgebra)
    (h : ∀ (T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges)
      (Q' : QuantumSeed halfVariable D T.gluing.interiorEdges),
      T'.IsSeedModel ι σ Q' → MutationEquivalent Q Q' →
      ∃ (m' : Fin T.numEdges → ℤ) (P' : (T.gluing.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹]) (f' : D)
        (R R' : (T.gluing.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹]),
        Q'.IsPointedExpansion m' P' f ∧ f' ∈ Q.quantumUpperClusterAlgebra ∧
        Q.IsPointedExpansion m R f' ∧ Q'.IsPointedExpansion m' R' f' ∧
        Q'.IsKeySupport m' P' {κ | P' κ ≠ 0 ∨ R' κ ≠ 0}) :
    Q.IsThetaFunction m f := by
  have hφ : (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit)
      (halfVariable : ℤ[T;T⁻¹]) = (qUnit : RatFunc ℚ) := by
    simp [halfVariable]
  have hseed := exists_isTriangulationSeed hb hι
  refine hP.isThetaFunction_of_tropicalSteps hφ hf fun n _ => ?_
  obtain ⟨K₀, hK₀, hK⟩ := exists_tropicalSteps_smul_add_one_nonneg hb (hasExchangeFlips hb) hseed
    hseed hQ (m + seriesExponent Q.B n)
  set c : ℤ := seriesPairing Q.B Q.Λ n 1
  set K : ℕ := K₀ * (c.toNat + 1)
  obtain ⟨T', σ, Q', x', hm, hsteps, hx'⟩ :=
    hK K (Nat.mul_pos hK₀ (Nat.succ_pos _)) (dvd_mul_right _ _)
  obtain ⟨m', P', f', R, R', h1, h2, h3, h4, h5⟩ :=
    h T' σ Q' hm (mutationEquivalent_of_tropicalSteps hsteps)
  refine ⟨K, 1, Q', x', m', P', f', R, R', fun j => ?_, ?_, ?_, hx', h1, h2, h3, h4, h5⟩
  · rw [seriesPairing_seed, Pi.one_apply, one_mul]
    exact Q.compatDiag_pos j
  · calc c ≤ c.toNat := Int.self_le_toNat _
      _ < (c.toNat + 1 : ℕ) := by push_cast; omega
      _ ≤ K := by exact_mod_cast Nat.le_mul_of_pos_left _ hK₀
  · exact hsteps

end Canon.MarkedSurface
