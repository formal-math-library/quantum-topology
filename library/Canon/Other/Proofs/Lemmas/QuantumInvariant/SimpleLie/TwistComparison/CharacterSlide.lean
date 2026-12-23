import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.ClaspValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.HopfSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.OppositeCharacter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour

/-!
# A strong Kirby colour on the characters of the root lattice

Sliding a component with a colour of the root lattice over a curled unknot with a strong Kirby
colour turns into an identity between values of a root character: the twist value times the value
of the curled unknot is the combination of the values at the shifted weights of the colour.

## Main statements

* `Canon.CartanDatum.IsStrongKirbyColour.weightValue_slide`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : Colour I ℂ}

/-- The agreement of a strong Kirby colour with the twist value on the characters of the root
lattice. -/
theorem IsStrongKirbyColour.weightValue_slide (hΩ : D.IsStrongKirbyColour ζ Ω) (ε : ℤˣ) {u : ℂ}
    (hu : D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω) u)
    {l : I →₀ ℤ} (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) :
    u * ((((D.quantumParameter ζ ^ 2) ^ (-(ε : ℤ) * D.twistExponentOfRoot l) : ℂˣ) : ℂ) *
        D.weightValue (D.quantumParameter ζ ^ 2) D.weylVector (D.rootCharacter ℂ l)) =
      ∑ μ ∈ Ω.support, (Ω μ *
          ((D.rMatrixRoot ζ ^ ((ε : ℤ) * weylTwistExponent D μ) : ℂˣ) : ℂ) *
          D.weylQuantumDimension (D.quantumParameter ζ) μ) *
        D.weightValue (D.quantumParameter ζ ^ 2) ((fun i => (μ i : ℤ)) + D.weylVector)
          (D.rootCharacter ℂ l) := by
  have h : D.IsFiniteType := hΩ.1.1.1.1
  set v := D.quantumParameter ζ
  set s := D.rMatrixRoot ζ
  have hs : s ^ D.weightDenominator = v := h.rMatrixRoot_pow ζ
  -- a weight whose clasp reads the character at `μ + ρ`
  obtain ⟨l', hl', htw, hval, hρ⟩ : ∃ l' : I →₀ ℤ,
      D.weightLattice.IsDominant (D.weightLattice.rootHom l') ∧
      D.twistExponentOfRoot l' = D.twistExponentOfRoot l ∧
      (∀ x : I → ℤ, D.weightValue (v ^ 2) ((ε : ℤ) • x) (D.rootCharacter ℂ l') =
        D.weightValue (v ^ 2) x (D.rootCharacter ℂ l)) ∧
      D.weightValue (v ^ 2) D.weylVector (D.rootCharacter ℂ l') =
        D.weightValue (v ^ 2) D.weylVector (D.rootCharacter ℂ l) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨l, hl, rfl, fun x => by simp, rfl⟩
    · obtain ⟨l', hl', htw, hval⟩ := h.exists_opposite_rootCharacter ℂ hl
      refine ⟨l', hl', htw, fun x => by rw [hval]; simp, ?_⟩
      obtain ⟨word, hword⟩ := h.exists_isLongestWord
      lift D.weightLattice.rootHom l to I → ℕ using hl with n hn
      have := finiteDimensional_weylModule (ζ := v) (n := n) h
      rw [hval, ← h.weightedCharacterSum_weylModule_eq_weightValue hs hn.symm,
        ← h.weightedCharacterSum_weylModule_eq_weightValue hs hn.symm,
        ← hword.weightWord_reverse_weylVector h,
        weightedCharacterSum_weylGroup h (D.weightWord_mem_weylGroup _)]
  lift D.weightLattice.rootHom l' to I → ℕ using hl' with κ hκ
  have hex : ∀ μ : I → ℕ, ∃ x, IsColouredInvariant D v s
      (fun j : Fin 2 => WeylModule D v (![κ, μ] j)) (BraidGroup.σ (n := 2) 0 ^ (2 * (ε : ℤ)))
      id x := fun μ => exists_isColouredInvariant_weylModule _ h hs _ id (by
    intro p
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [zpow_neg, sq])
  choose H hH using hex
  have key := hΩ.sum_clasp ⟨l', hκ.symm⟩ ε (fun μ _ => hH μ) hu
  have hHval : ∀ μ, H μ = D.weightValue (v ^ 2) ((fun i => (μ i : ℤ)) + D.weylVector)
      (D.rootCharacter ℂ l) * D.weylQuantumDimension v μ := fun μ => by
    have e := hH μ
    rw [e.eq_weightedCharacterSum_of_clasp h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h.weightedCharacterSum_weylModule_eq_weightValue hs hκ.symm, hval]
  rw [h.weightValue_rootCharacter_eq_quantumDimension v hκ.symm] at hρ
  rw [← hρ]
  have hκtw : (((v ^ 2) ^ (-(ε : ℤ) * D.twistExponentOfRoot l) : ℂˣ) : ℂ) =
      ((s ^ weylTwistExponent D κ : ℂˣ) : ℂ) ^ (-(ε : ℤ)) := by
    rw [← Units.val_zpow_eq_zpow_val, h.weylTwistExponent_of_rootHom hκ.symm, htw, ← hs]
    simp only [← zpow_natCast, ← zpow_mul]
    congr 2
    push_cast
    ring
  rw [hκtw]
  refine key.symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [hHval, mul_comm (ε : ℤ)]
  simp only [Units.val_zpow_eq_zpow_val, zpow_mul, v, s]
  ring

end Canon.CartanDatum

end
