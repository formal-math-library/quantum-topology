/-
Proof that the deformed algebras preserve the nonsymmetric module of the empty link for the torus
knots `T(2, 2p + 1)`.
-/
import Canon.Lemmas.FurtherTheorems.BerestSamuelson.Proofs.TorusKnotModule
import Canon.Lemmas.FurtherProofs.BerestSamuelson.StableSubmodule
import Canon.Skein.DAHADeformation.Statements

/-!
# The nonsymmetric module of the empty link for the torus knots `T(2, 2p + 1)`

## Main results

* `Skein.torusKnot_daha_deformation_proved`
-/


noncomputable section

namespace Skein

open DAHA.RankOne

/-- **Deformation of the skein modules of `T(2, 2p + 1)`** (Berest–Samuelson): the proof.

Route: other than the source's, which reads off explicit matrices of the meridian and the longitude,
from Gelca and Sain's computation of the module, that the operator `T₀` preserves the nonsymmetric
module. Here the longitude is computed modulo the meridian on a plat of full twists
(`exists_denominator_of_plat`), which gives the divisibility that `T₀` needs on the whole skein
module. The module is finite over the polynomials in the meridian
(`FurtherTheorems.BerestSamuelson.finite_peripheralAction_torusKnot`), so its quotient by the submodule
of the empty link has no torsion, and the divisibility passes to the submodule
(`exists_cyclic_deformation`).

Of the results that the source uses, the isomorphism of Frohman and Gelca is
`existsUnique_torusIdentification`, the lift to the crossed product that it draws from a Morita
equivalence is `isNonsymmetricModule_inducedModule`, the freeness over the Laurent polynomials is
`isFreeOverX_of_finite`, and in place of its technical lemma on matrices stand
`mem_divisibleVectors_inducedModule` and `exists_smul_eq_of_mem_divisibleVectors`. -/
theorem torusKnot_daha_deformation_proved (A : ℂˣ) (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (p : ℤ) :
    let K := Knot.torusKnot 2 (2 * p + 1)
      (Int.isCoprime_iff_gcd_eq_one.1 (Int.isCoprime_two_left.2 (odd_two_mul_add_one p)))
    let X := ofTorus A (QuantumTorus.e A detForm (1, 0))
    let Y := ofTorus A (QuantumTorus.e A detForm (0, 1))
    let s : CrossedProduct ℂ A := SkewMonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    (∃! ρ, IsKnotPeripheralAction (R := ℂ) K A ρ) ∧
    ∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
    ∃ (N : Submodule ℂ (KnotSkeinModule K ℂ A))
      (σ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N),
      (∀ v, v ∈ N ↔ ∃ w, ρ w (KnotSkeinModule.empty K ℂ A) = v) ∧
      (∀ w v, (σ w v : KnotSkeinModule K ℂ A) = ρ w v) ∧
      IsNonsymmetricModule σ (toInducedModule σ) ∧ IsFreeOverX A (InducedModule σ) ∧
      Function.Injective (β := LocalizedInducedModule σ) (localizationMap A (InducedModule σ)) ∧
      (∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule σ, ∃ y,
        a • localizationMap A (InducedModule σ) x = localizationMap A (InducedModule σ) y) ∧
      ∀ x : InducedModule σ, ∃ y, (1 - s * Y) • x = (1 - (A : ℂ) ^ 2 • X ^ 2) • y :=
  ⟨existsUnique_isKnotPeripheralAction _ ℂ A, fun _ hρ => exists_cyclic_deformation hA
    (FurtherTheorems.BerestSamuelson.finite_peripheralAction_torusKnot hρ)
    (exists_denominator_of_plat hA (Knot.exists_diffeomorph_torusKnot_plat_even p _) hρ) _⟩

end Skein

end
