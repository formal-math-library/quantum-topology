import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter
import Canon.Other.Proofs.Category.QuantumDimension

/-!
# Splittings are dual to the bases under composition
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C}

/-- A splitting followed by a basis vector is the identity or zero. -/
theorem splitting_comp_basis (B : VertexBases k J) (a b c : ι) [HasScalarEnd_o k (J c)]
    (n m : Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    splitting k J B a b c n ≫ B a b c m = (if m = n then (1 : k) else 0) • 𝟙 (J c) := by
  set g := pairingDualBasis (homTracePairing k (J a ⊗ J b) (J c))
    (homTracePairing_flip_bijective k _ _) (B a b c) n with hg
  have h : homTracePairing k (J a ⊗ J b) (J c) (B a b c m) g = if m = n then 1 else 0 :=
    pairing_pairingDualBasis _ _ _ _ _
  have hc : g ≫ B a b c m = endScalar k (g ≫ B a b c m) • 𝟙 (J c) :=
    (endScalar_smul_id _).symm
  change endScalar k (catTrace (B a b c m ≫ g)) = _ at h
  rw [catTrace_comp_comm, hc, catTrace_smul, endScalar_smul, catTrace_id] at h
  rw [← h, splitting, Linear.smul_comp, ← hg, hc, smul_smul, qdim, mul_comm]
  simp

end Canon.StateSum
