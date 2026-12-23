/-
The quantum Frobenius homomorphism of GL_N has its laws.
-/
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Lift
import Canon.QuantumGroup.GlDatum

/-!
# The quantum Frobenius homomorphism of `GL_N`

* `QuantumGroup.ReductiveDatum.isSerreFamily_lieAlgebra`: the relations of the Chevalley generators
  of a connected reductive group.
* `QuantumGroup.ReductiveDatum.isLusztigFrobenius_lusztigFrobenius_gl`: at a primitive root of
  odd order `ℓ > 1` the quantum Frobenius homomorphism of `GL_N` has its laws.
-/

noncomputable section

namespace QuantumGroup

open CartanDatum Canon.SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The Chevalley generators of the Lie algebra of `G` are a Serre family. -/
theorem isSerreFamily_lieAlgebra :
    IsSerreFamily G.cartan.cartan (G.lieAlgebra ℂ) (fun i => lieAlgebra.h G ℂ (G.coroot i))
      (lieAlgebra.e G ℂ) (lieAlgebra.f G ℂ) := by
  have key : ∀ (x y : G.lieAlgebra ℂ) (n : ℕ),
      ((fun z => ⁅x, z⁆)^[n]) ⁅x, y⁆ = (LieAlgebra.ad ℂ (G.lieAlgebra ℂ) x ^ (n + 1)) y := by
    intro x y n
    rw [Module.End.pow_apply, Function.iterate_succ_apply, LieAlgebra.ad_apply]
    rfl
  have hsucc : ∀ {i j : I}, i ≠ j → (-G.cartan.cartan i j).toNat + 1 = G.cartan.serreExp i j := by
    intro i j hij
    have := G.cartan.cartan_nonpos i j hij
    rw [CartanDatum.serreExp]
    omega
  refine ⟨fun i j => lieAlgebra.lie_h_h G ℂ _ _, fun i => lieAlgebra.lie_e_f G ℂ i,
    fun i j hij => lieAlgebra.lie_e_f_of_ne G ℂ hij, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [lieAlgebra.lie_h_e, G.coroot_root, Int.cast_smul_eq_zsmul]
  · rw [lieAlgebra.lie_h_f, G.coroot_root, Int.cast_smul_eq_zsmul]
  · rcases eq_or_ne i j with rfl | hij
    · rw [G.cartan.cartan_diag, lie_self]; rfl
    · rw [key, hsucc hij]
      exact lieAlgebra.serre_e G ℂ hij
  · rcases eq_or_ne i j with rfl | hij
    · rw [G.cartan.cartan_diag, lie_self]; rfl
    · rw [key, hsucc hij]
      exact lieAlgebra.serre_f G ℂ hij

variable (N : ℕ) {l : ℕ} (hl : Odd l) (hl1 : 1 < l) {q : ℂˣ} (hq : IsPrimitiveRoot (q : ℂ) l)

include hl hl1 hq

/-- At a primitive root of unity of odd order `ℓ > 1` the quantum Frobenius homomorphism of
`GL_N` has its laws. -/
theorem isLusztigFrobenius_lusztigFrobenius_gl :
    (gl N).IsLusztigFrobenius q ((gl N).lusztigFrobenius q) := by
  obtain rfl : l = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  exact isLusztigFrobenius_of_isFrobeniusOrder ⟨hl1, hl, fun _ => Nat.coprime_one_right _⟩

/-- Its restriction to the restricted quantum group has the two laws that concern it. -/
theorem isQuantumFrobenius_quantumFrobenius_gl :
    (gl N).IsQuantumFrobenius q ((gl N).quantumFrobenius q) :=
  (isLusztigFrobenius_lusztigFrobenius_gl N hl hl1 hq).isQuantumFrobenius

end ReductiveDatum

end QuantumGroup

end
