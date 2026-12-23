import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight

/-!
# The twist on a vector of maximal weight

On a vector of maximal weight `μ` only the constant term of the Drinfeld element survives, so the
twist multiplies it by `q ^ (μ | μ + 2ρ)`.

## Main statements

* `Canon.LusztigSpecialisation.IsInverseRibbonAction.apply_of_isMaximalWeight`
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}

omit [CharZero k] in
/-- `q ^ (2ρ | μ)` as a power of the root `s`. -/
lemma CartanDatum.zpow_weightPairing_twoRho (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (μ : I → ℤ) :
    ζ ^ D.weightPairing μ D.twoRho =
      s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent μ ((2 : ℤ) • D.weylVector)) := by
  have hrho : D.weightLattice.rootHom D.twoRho = (2 : ℤ) • D.weylVector := funext fun i => by
    simp [CartanDatum.weightLattice_rootHom_apply, hD.coroot_twoRho, CartanDatum.weylVector]
  rw [← hs, ← zpow_natCast s, ← zpow_mul, ← hrho]
  congr 1
  have e := D.weightExponent_cast μ (D.weightLattice.rootHom D.twoRho)
  rw [hD.weightForm_rootHom] at e
  rcases isEmpty_or_nonempty I with hI | hI
  · have hg : D.symmetriserGcd = 0 := by
      simp [CartanDatum.symmetriserGcd, Finset.univ_eq_empty]
    simp [hg, CartanDatum.weightPairing, Finsupp.linearCombination_apply,
      Subsingleton.elim D.twoRho 0]
  · have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
    have : (((D.symmetriserGcd : ℤ) *
        D.weightExponent μ (D.weightLattice.rootHom D.twoRho) : ℤ) : ℚ) =
        ((D.weightDenominator : ℤ) * D.weightPairing μ D.twoRho : ℤ) := by
      push_cast
      rw [e]
      field_simp
    exact_mod_cast this.symm

namespace LusztigSpecialisation

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The twist is `s ^ (g L (μ | μ + 2ρ))` on the vectors of a maximal weight `μ`. -/
theorem IsInverseRibbonAction.apply_of_isMaximalWeight (hD : D.IsFiniteType) {θ : V →ₗ[k] V}
    (h : IsInverseRibbonAction D ζ s word V θ) {μ : I → ℤ} (hμ : IsMaximalWeight D ζ V μ)
    {v : V} (hv : v ∈ weightSpace D ζ V μ) :
    θ v = ((s ^ ((D.symmetriserGcd : ℤ) *
      D.weightExponent μ (μ + (2 : ℤ) • D.weylVector)) : kˣ) : k) • v := by
  obtain ⟨hs, hw, -, -, hθ⟩ := h
  obtain ⟨hmem, -, hsum⟩ := hθ μ v hv
  have hne : ∀ m, m ≠ 0 → drinfeldTerm D ζ s word V m μ (θ v) = 0 := fun m hm => by
    obtain ⟨δ, -, hδ, hpos, hne⟩ := exists_monomialWeight_eq hD hw.1 m
    have h0 := formMonomialE_smul_mem hD hw.1 m hmem
    rw [hδ, hμ.2 δ hpos (hne hm), Submodule.mem_bot] at h0
    rw [drinfeldTerm, mul_smul (HopfAlgebra.antipode k _), h0, smul_zero, smul_zero]
  rw [finsum_eq_single _ 0 hne, drinfeldTerm, formMonomialE_zero, formMonomialF_zero, map_one,
    HopfAlgebra.antipode_one, one_mul, one_smul, pivotalElement_smul_mem hv,
    CartanDatum.zpow_weightPairing_twoRho hD hs] at hsum
  have h1 : rMatrixCoefficient D ζ word 0 = 1 := by simp [rMatrixCoefficient, qFactorial_zero]
  rw [h1, one_mul, show monomialWeight D word 0 = 0 by simp [monomialWeight], add_zero] at hsum
  have h2 := congrArg (fun x => ((s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent μ μ) : kˣ) : k) •
    x)
    hsum
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul] at h2
  rw [h2, ← mul_add, ← CartanDatum.weightExponent_add_right]

end LusztigSpecialisation

end Canon

end
