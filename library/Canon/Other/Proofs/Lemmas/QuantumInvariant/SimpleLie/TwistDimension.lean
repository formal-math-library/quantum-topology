import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistCharacter
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# The quantum dimension as the value of a character at `ρ`

The value at `ρ` of the character of a dominant weight in the root lattice is the quantum
dimension of its Weyl module, at every parameter, also where the Weyl denominator vanishes.

## Main statements

* `Canon.CartanDatum.IsFiniteType.weightValue_rootCharacter_eq_quantumDimension`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The value of a root character commutes with ring maps. -/
lemma IsFiniteType.map_weightValue_rootCharacter (h : D.IsFiniteType) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (q : Rˣ) (x : I → ℤ) {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) :
    φ (D.weightValue q x (D.rootCharacter R l)) =
      D.weightValue (Units.map (φ : R →* S) q) x (D.rootCharacter S l) := by
  classical
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter hl
  rw [h.rootCharacter_eq hχ, h.rootCharacter_eq hχ, ← AddMonoidAlgebra.sum_coeff_single χ]
  simp only [Finsupp.sum, map_sum, AddMonoidAlgebra.mapRingHom_single, weightValue_single,
    map_mul, eq_intCast, map_intCast, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

open LusztigSpecialisation

/-- The quantum dimension of a dominant weight of the root lattice is the value of its character
at `ρ`. -/
theorem IsFiniteType.weightValue_rootCharacter_eq_quantumDimension (h : D.IsFiniteType)
    {k : Type*} [Field k] [CharZero k] (v : kˣ) {l : I →₀ ℤ} {n : I → ℕ}
    (hn : D.weightLattice.rootHom l = fun i ↦ (n i : ℤ)) :
    D.weightValue (v ^ 2) D.weylVector (D.rootCharacter k l) = D.weylQuantumDimension v n := by
  classical
  have hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l) := fun i ↦ by
    rw [hn]; exact Int.natCast_nonneg _
  have := finite_weylLabels h n
  cases nonempty_fintype (weylLabels D n)
  let u : (LaurentPolynomial ℚ)ˣ := lusztigForm.laurentQ
  set A := D.weightValue (u ^ 2) D.weylVector (D.rootCharacter (LaurentPolynomial ℚ) l) with hA
  set B : LaurentPolynomial ℚ := ∑ b : weylLabels D n,
    LaurentPolynomial.T (D.weightPairing (lusztigForm.labelWeight n b.1) D.twoRho)
  have hAB : A = B := by
    refine evalLaurent_qVar_injective ?_
    have hne : D.weylProduct (qVar : (RatFunc ℚ)ˣ) D.weylVector ≠ 0 := by
      rw [h.weylProduct_eq_prod, Finset.prod_ne_zero_iff]
      intro β hβ h0
      obtain ⟨⟨g, -, i, hg⟩, hpos⟩ := h.finite_positiveRoots.mem_toFinset.1 hβ
      have hwp : 0 < D.weightPairing D.weylVector β :=
        weightPairing_pos (fun _ ↦ by simp [weylVector]) hpos fun e ↦ by
          rw [e, LinearEquiv.map_eq_zero_iff, Finsupp.single_eq_zero] at hg
          exact one_ne_zero hg
      have := qVar_zpow_injective (a₁ := D.weightPairing D.weylVector β)
        (a₂ := -D.weightPairing D.weylVector β) (Units.ext (sub_eq_zero.1 h0))
      omega
    refine mul_right_cancel₀ hne ?_
    rw [hA, h.map_weightValue_rootCharacter _ _ _ hl, map_pow,
      lusztigForm.evalLaurent_map_laurentQ,
      h.weightValue_rootCharacter_mul_weylProduct hl, map_sum,
      Finset.sum_congr rfl fun b _ ↦ evalLaurent_T _ _, ← trace_pivotalElement_weylModule,
      trace_pivotalElement_mul_weylProduct _ h, hn]
  have e := congrArg (evalLaurent v) hAB
  rw [hA, h.map_weightValue_rootCharacter _ _ _ hl, map_pow,
    lusztigForm.evalLaurent_map_laurentQ, map_sum,
    Finset.sum_congr rfl fun b _ ↦ evalLaurent_T _ _, ← trace_pivotalElement_weylModule] at e
  exact e

end Canon.CartanDatum

end
