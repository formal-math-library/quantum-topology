import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestWeight

/-!
# The two-dimensional module

The module with weights `1` and `-1`: `E` sends the second standard vector to the first and `F`
sends the first to the second.

## Main definitions

* `Canon.UnrolledWeightModule.doublet`
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace UnrolledQuantumGroup

variable (r : ℕ)

/-- The raising operator of the two-dimensional module. -/
def doubletE : Module.End ℂ (Fin 2 → ℂ) :=
  LinearMap.pi ![LinearMap.proj 1, 0]

/-- The lowering operator of the two-dimensional module. -/
def doubletF : Module.End ℂ (Fin 2 → ℂ) :=
  LinearMap.pi ![0, LinearMap.proj 0]

/-- The weights of the two-dimensional module. -/
def doubletWeight : Fin 2 → ℂ := ![1, -1]

variable [r.AtLeastTwo]

/-- The operators of the two-dimensional module satisfy the defining relations. -/
theorem doublet_rel ⦃a b : Module.End ℂ (Fin 2 → ℂ)⦄
    (h : Rel r doubletE doubletF (hwDiag 2 doubletWeight)
      (hwDiag 2 fun i => qPow r (doubletWeight i))
      (hwDiag 2 fun i => qPow r (-doubletWeight i)) a b) : a = b := by
  have hr : 2 ≤ r := Nat.AtLeastTwo.prop
  refine LinearMap.ext fun v => funext fun i => ?_
  cases h
  case E_pow =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    fin_cases i <;> simp [doubletE, pow_add, sq]
  case F_pow =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    fin_cases i <;> simp [doubletF, pow_add, sq]
  case E_F =>
    have h₁ : qPow r 1 - qPow r (-1) ≠ 0 := qBracket_one_ne_zero
    fin_cases i <;>
      (simp [doubletE, doubletF, doubletWeight, qBracket]; field_simp; try ring)
  all_goals
    fin_cases i <;>
      simp [doubletE, doubletF, doubletWeight, ← mul_assoc, ← qPow_add] <;>
      (try norm_num) <;> ring

end UnrolledQuantumGroup

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable (r : ℕ) [r.AtLeastTwo]

/-- The two-dimensional simple module, of highest weight `1`. -/
def doublet : UnrolledWeightModule r :=
  ⟨⟨FGModuleCat.of ℂ (Fin 2 → ℂ),
      lift doubletE doubletF (hwDiag 2 doubletWeight)
        (hwDiag 2 fun i => qPow r (doubletWeight i))
        (hwDiag 2 fun i => qPow r (-doubletWeight i)) (doublet_rel r)⟩,
    isWeightModule_of_span (eq_top_iff.2 fun v _ => by
      have h : v = ∑ i, v i • (Pi.single i 1 : Fin 2 → ℂ) := by ext j; simp [Pi.single_apply]
      rw [h]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
        Submodule.mem_iSup_of_mem (doubletWeight i)
          ⟨Module.End.mem_eigenspace_iff.2 (by simp [hwDiag_single]),
            Module.End.mem_eigenspace_iff.2 (by simp [hwDiag_single])⟩)⟩

end UnrolledWeightModule

end Canon
