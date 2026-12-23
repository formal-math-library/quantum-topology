import Canon.TangleGeneral.FramedFunctions.Proofs.FrameLabels

/-!
# Forgetting changes of frames

The paths of invertible matrices ending at the identity form a contractible space: shrink them to
their end, the constant change.

## Main definitions

* `TangleGeneral.FramedFunctions.FrameChange.refl`: the constant change.
* `TangleGeneral.FramedFunctions.shrinkChange`: the contraction to the constant change.
-/

open HigherBord HigherTangle
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {n : ℕ}

/-- The constant change. -/
def FrameChange.refl (n : ℕ) : FrameChange n :=
  ⟨ContinuousMap.const I fun i ↦ Pi.single i 1, fun _ ↦
    Pi.linearIndependent_single_one (Fin n) ℝ, rfl⟩

/-- The changes shrunk towards their end: the constant one at the time zero, themselves at one. -/
def shrinkChange (n : ℕ) : C(I × FrameChange n, FrameChange n) where
  toFun q := ⟨⟨fun t ↦ q.2.1 (σ (q.1 * σ t)), by fun_prop⟩, fun t ↦ q.2.2.1 _, by simp [q.2.2.2]⟩
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : (I × FrameChange n) × I ↦ p.1.2.1 (σ (p.1.1 * σ p.2))
    fun_prop)).subtype_mk _

/-- At the time zero the change is constant. -/
theorem shrinkChange_zero (M : FrameChange n) : shrinkChange n (0, M) = FrameChange.refl n :=
  Subtype.ext (ContinuousMap.ext fun t ↦ by simp [shrinkChange, FrameChange.refl, M.2.2])

/-- At the time one nothing is changed. -/
theorem shrinkChange_one (M : FrameChange n) : shrinkChange n (1, M) = M :=
  Subtype.ext (ContinuousMap.ext fun t ↦ by simp [shrinkChange])

end TangleGeneral.FramedFunctions
