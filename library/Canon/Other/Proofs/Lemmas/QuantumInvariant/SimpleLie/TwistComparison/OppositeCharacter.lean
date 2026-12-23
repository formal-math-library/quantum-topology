import Canon.Other.Proofs.Lemmas.QuantumGroup.CharacterEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.InverseMonodromyTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistDimension

/-!
# Characters of the root lattice at opposite weights

For a dominant weight of the root lattice the weighted sum over the weights of its Weyl module is
the value of its root character. The weight `-w₀ n` has the same twist and quantum dimension as
`n`, and its character takes at every weight the value of that of `n` at the opposite weight.

## Main statements

* `Canon.CartanDatum.IsFiniteType.weightedCharacterSum_weylModule_eq_weightValue`
* `Canon.CartanDatum.IsFiniteType.exists_opposite_rootCharacter`
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type} {D : CartanDatum I}

open LusztigSpecialisation

/-- The weighted sum over a Weyl module of the root lattice is the value of the root character. -/
theorem IsFiniteType.weightedCharacterSum_weylModule_eq_weightValue [Fintype I]
    (h : D.IsFiniteType) {k : Type} [Field k] [CharZero k] {v s : kˣ}
    (hs : s ^ D.weightDenominator = v) {l : I →₀ ℤ} {n : I → ℕ}
    (hn : D.weightLattice.rootHom l = fun i ↦ (n i : ℤ)) (x : I → ℤ) :
    weightedCharacterSum D v (WeylModule D v n) s x =
      D.weightValue (v ^ 2) x (D.rootCharacter k l) := by
  have := finiteDimensional_weylModule (ζ := v) (n := n) h
  have hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l) := fun i ↦ by
    rw [hn]; exact Int.natCast_nonneg _
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter hl
  rw [weightedCharacterSum_eq_characterEval, formalCharacter_weylModule h, ← hn, ← hχ,
    h.rootCharacter_eq hχ]
  clear hχ
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single y c =>
    rw [mapDomain_single, mapRingHom_single, weightValue_single, characterEval_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), eq_intCast]
    simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      h.gcd_mul_weightExponent_rootHom]
    congr 2
    rw [← hs, ← pow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

/-- An alternating sum at the image of a weight under the Weyl group. -/
lemma IsFiniteType.alternatingSum_weylGroup (h : D.IsFiniteType)
    (g : D.weightLattice.weylGroup) (μ : I → ℤ) :
    D.alternatingSum (g.1 μ) = (LinearEquiv.det g.1 : ℤ) • D.alternatingSum μ := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingSum, alternatingSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => ?_
  rw [Equiv.coe_mulRight, AddMonoidAlgebra.smul_single, Subgroup.coe_mul, map_mul,
    LinearEquiv.mul_apply, Units.val_mul, smul_eq_mul, mul_left_comm, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, mul_one]

/-- The weight `-w₀ n` of the root lattice: its twist exponent is that of `n`, and its root
character takes at every weight the value of that of `n` at the opposite weight. -/
theorem IsFiniteType.exists_opposite_rootCharacter (h : D.IsFiniteType) (R : Type*) [CommRing R]
    {l : I →₀ ℤ} (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) :
    ∃ l' : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom l') ∧
      D.twistExponentOfRoot l' = D.twistExponentOfRoot l ∧
      ∀ (q : Rˣ) (x : I → ℤ), D.weightValue q x (D.rootCharacter R l') =
        D.weightValue q (-x) (D.rootCharacter R l) := by
  obtain ⟨word, hword⟩ := h.exists_isLongestWord
  set w₀ := D.weightWord word.reverse with hw₀
  obtain ⟨c, hc, hroot, hpair⟩ := D.exists_pairing_companion
      (D.weightWord_mem_weylGroup word.reverse)
  have hρ : w₀ D.weylVector = -D.weylVector := hword.weightWord_reverse_weylVector h
  have hl' : D.weightLattice.rootHom (-c l) = -w₀ (D.weightLattice.rootHom l) := by
    rw [map_neg, ← hroot]
  have hdom : D.weightLattice.IsDominant (D.weightLattice.rootHom (-c l)) := fun i ↦ by
    classical
    have e : c (D.wordProd word (Finsupp.single i 1)) = Finsupp.single i 1 :=
      h.rootHom_injective <| by
        rw [← hroot, D.rootHom_wordProd]
        simpa using D.weightWord_reverse_apply word.reverse _
    have e' := hpair (D.weightLattice.rootHom l) (D.wordProd word (Finsupp.single i 1))
    rw [e, weightPairing_single, one_mul] at e'
    have hneg : D.weightPairing (D.weightLattice.rootHom l)
        (D.wordProd word (Finsupp.single i 1)) ≤ 0 := by
      simp only [weightPairing, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hword.2 i j)
        (mul_nonneg (Int.natCast_nonneg _) (hl j))
    have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
    show 0 ≤ D.weightLattice.rootHom (-c l) i
    rw [hl']
    simp only [Pi.neg_apply, neg_nonneg]
    exact nonpos_of_mul_nonpos_right (e' ▸ hneg) hd
  refine ⟨-c l, hdom, ?_, fun q x ↦ ?_⟩
  · have e := hpair D.weylVector l
    rw [hρ, show -D.weylVector = (-1 : ℤ) • D.weylVector by module, weightPairing_smul,
      neg_one_mul] at e
    rw [twistExponentOfRoot, twistExponentOfRoot, map_neg, e, ← halfNorm_of_mem_weylGroup hc l]
    congr 1
    simp [halfNorm]
  -- the character of `-w₀ n` is that of `n` at the opposite exponents
  have hneg : ∀ μ, mapDomainRingHom ℤ (-AddMonoidHom.id (I → ℤ)) (D.alternatingSum μ) =
      D.alternatingSum (-μ) := fun μ ↦ by
    have := h.finite_weightLattice_weylGroup
    cases nonempty_fintype D.weightLattice.weylGroup
    simp only [alternatingSum, finsum_eq_sum_of_fintype, map_sum, mapDomainRingHom_apply,
      mapDomain_single, map_neg]
    rfl
  have hchar : D.weylCharacter (D.weightLattice.rootHom (-c l)) =
      mapDomainRingHom ℤ (-AddMonoidHom.id (I → ℤ))
        (D.weylCharacter (D.weightLattice.rootHom l)) := by
    refine (h.weylCharacter_spec hdom).unique ⟨h, hdom, ?_⟩
    have hs : D.alternatingSum (-D.weylVector) =
        (LinearEquiv.det w₀ : ℤ) • D.alternatingSum D.weylVector := by
      rw [← hρ]
      exact h.alternatingSum_weylGroup ⟨w₀, D.weightWord_mem_weylGroup _⟩ _
    have hs' : D.alternatingSum (-(D.weightLattice.rootHom l + D.weylVector)) =
        (LinearEquiv.det w₀ : ℤ) •
          D.alternatingSum (D.weightLattice.rootHom (-c l) + D.weylVector) := by
      rw [show D.weightLattice.rootHom (-c l) + D.weylVector =
          w₀ (-(D.weightLattice.rootHom l + D.weylVector)) by
            rw [map_neg w₀, map_add w₀, hl', hρ]; abel,
        h.alternatingSum_weylGroup ⟨w₀, D.weightWord_mem_weylGroup _⟩, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
    have e := congrArg (mapDomainRingHom ℤ (-AddMonoidHom.id (I → ℤ)))
      (h.weylCharacter_spec hl).2.2
    rw [map_mul, hneg, hneg, hs, hs', mul_smul_comm] at e
    exact smul_right_injective _ (Units.ne_zero _) e
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter hl
  have hχ' : mapDomain D.weightLattice.rootHom
      (mapDomainRingHom ℤ (-AddMonoidHom.id (I →₀ ℤ)) χ) =
      D.weylCharacter (D.weightLattice.rootHom (-c l)) := by
    rw [hchar, ← hχ]
    clear hχ
    induction χ using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
    | single y a => simp
  rw [h.rootCharacter_eq hχ, h.rootCharacter_eq hχ']
  clear hχ hχ'
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y a =>
    simp only [mapDomainRingHom_apply, mapDomain_single, mapRingHom_single, weightValue_single]
    rw [show -x = (-1 : ℤ) • x by module, weightPairing_smul]
    simp

end Canon.CartanDatum

end
