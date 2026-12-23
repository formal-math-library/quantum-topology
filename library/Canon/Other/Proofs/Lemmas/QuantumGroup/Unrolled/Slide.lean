import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Fusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour

/-!
# Shifts of the parameters of simple projective modules

A module `V_(a + 2 r t)` is `V_a` times a one-dimensional module of weight in `2 r ℤ`.

## Main results

* `Canon.UnrolledWeightModule.exists_shift_iso`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- A parameter shifted by a multiple of `2 r` is that of a tensor product with a
one-dimensional module on the right. -/
lemma exists_shift_iso {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (t : ℤ) :
    Nonempty (highestWeightModule r (a + 2 * r * t) ≅
      highestWeightModule r a ⊗ lineModule r (2 * t)) := by
  obtain ⟨e⟩ := nonempty_lineModule_tensor_iso (r := r) (.inl ha) (2 * t)
  exact ⟨eqToIso (congrArg _ (by push_cast; ring)) ≪≫ e ≪≫
    β_ (lineModule r (2 * t)) (highestWeightModule r a)⟩

end Canon.UnrolledWeightModule
