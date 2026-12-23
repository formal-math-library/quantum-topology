import Canon.Published2.GradedVect.PushforwardBimodule
import Canon.TensorCat.VecG.Sanity

/-!
# Tests for the bimodule category of a homomorphism of finite groups
-/

namespace Published2.GradedVect.PushforwardBimoduleTests

open CategoryTheory MonoidalCategory TensorCat

universe w v

variable (k : Type w) [Field k] {H K : Type v} [Group H] [Finite H] [Group K] [Finite K]

/-- The objects `δ_h` and `δ_l` send `δ_g` to the one-dimensional space in degree `f h * g * l`. -/
theorem actionObj_single (f : H →* K) (h : H) (g l : K) :
    Nonempty ((pushforwardBimodule k f).rightAction.actionObj
      ((pushforwardBimodule k f).leftAction.actionObj (VecG.single k 1 h) (VecG.single k 1 g))
      (VecG.single k 1 l) ≅ VecG.single k 1 (f h * g * l)) := by
  obtain ⟨e⟩ := VecGSanity.single_tensor_single k 1 (f h) g
  obtain ⟨e'⟩ := VecGSanity.single_tensor_single k 1 (f h * g) l
  exact ⟨whiskerRightIso e (VecG.single k 1 l) ≪≫ e'⟩

/-- The object `δ_h` of `Vec_H` sends `δ_g` to itself exactly when `f h = 1`. -/
theorem actionObj_single_iso_iff (f : H →* K) (h : H) (g : K) :
    Nonempty ((pushforwardBimodule k f).leftAction.actionObj (VecG.single k 1 h)
      (VecG.single k 1 g) ≅ VecG.single k 1 g) ↔ f h = 1 := by
  obtain ⟨e⟩ := VecGSanity.single_tensor_single k 1 (f h) g
  refine ⟨fun ⟨e'⟩ => ?_, fun hf => ⟨e ≪≫ eqToIso (by rw [hf, one_mul])⟩⟩
  exact mul_eq_right.1 ((VecGSanity.single_iso_iff k 1 (f h * g) g).1 ⟨e.symm ≪≫ e'⟩)

end Published2.GradedVect.PushforwardBimoduleTests
