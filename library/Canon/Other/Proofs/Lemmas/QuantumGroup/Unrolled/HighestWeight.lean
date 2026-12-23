import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Mathlib.LinearAlgebra.Pi

/-!
# The operators of the modules of highest weight and of the one-dimensional modules

The three operators on `ℂ^r` and the characters satisfy the relations of the unrolled quantum
group, and the modules they give are weight modules.
-/

noncomputable section

open CategoryTheory

namespace Canon.UnrolledQuantumGroup

variable (r : ℕ)

/-- The weight `α + r - 1 - 2 i` of the `i`-th vector. -/
def hwWeight (α : ℂ) (i : ℕ) : ℂ := α + r - 1 - 2 * i

/-- The coefficient `[i] [α + r - i]` of `E` at the `i`-th vector. -/
def hwCoeff (α : ℂ) (i : ℕ) : ℂ :=
  qBracket r i / qBracket r 1 * (qBracket r (α + r - i) / qBracket r 1)

/-- A diagonal operator. -/
def hwDiag (c : Fin r → ℂ) : Module.End ℂ (Fin r → ℂ) :=
  LinearMap.pi fun i => c i • LinearMap.proj i

/-- The lowering operator: the `i`-th vector goes to the next one, the last to zero. -/
def hwF : Module.End ℂ (Fin r → ℂ) :=
  LinearMap.pi fun i =>
    if (i : ℕ) = 0 then 0
    else LinearMap.proj (⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin r)

/-- The raising operator: the `i`-th vector goes to a multiple of the previous one. -/
def hwE (α : ℂ) : Module.End ℂ (Fin r → ℂ) :=
  LinearMap.pi fun i =>
    if h : (i : ℕ) + 1 < r then hwCoeff r α (i + 1) • LinearMap.proj (⟨i + 1, h⟩ : Fin r) else 0

variable {r}

@[simp] lemma hwDiag_apply (c : Fin r → ℂ) (v : Fin r → ℂ) (i : Fin r) :
    hwDiag r c v i = c i * v i := by simp [hwDiag]

lemma hwDiag_single (c : Fin r → ℂ) (i : Fin r) :
    hwDiag r c (Pi.single i 1) = c i • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma hwF_apply_zero (v : Fin r → ℂ) (i : Fin r) (h : (i : ℕ) = 0) : hwF r v i = 0 := by
  simp [hwF, h]

lemma hwF_apply_succ (v : Fin r → ℂ) (i : ℕ) (h : i + 1 < r) :
    hwF r v ⟨i + 1, h⟩ = v ⟨i, by omega⟩ := by simp [hwF]

lemma hwE_apply (α : ℂ) (v : Fin r → ℂ) (i : ℕ) (h : i + 1 < r) :
    hwE r α v ⟨i, by omega⟩ = hwCoeff r α (i + 1) * v ⟨i + 1, h⟩ := by simp [hwE, h]

lemma hwE_apply_last (α : ℂ) (v : Fin r → ℂ) (i : Fin r) (h : r ≤ (i : ℕ) + 1) :
    hwE r α v i = 0 := by simp [hwE, show ¬ (i : ℕ) + 1 < r by omega]

lemma hwE_pow_apply (α : ℂ) : ∀ (n : ℕ) (v : Fin r → ℂ) (i : Fin r), r ≤ (i : ℕ) + n →
    (hwE r α ^ n) v i = 0
  | 0, _, i, h => absurd i.isLt (by omega)
  | n + 1, v, i, h => by
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨i, hi⟩ := i
    by_cases h' : i + 1 < r
    · rw [hwE_apply α _ i h', hwE_pow_apply α n v ⟨i + 1, h'⟩ (by dsimp at h ⊢; omega), mul_zero]
    · exact hwE_apply_last α _ ⟨i, hi⟩ (by dsimp; omega)

lemma hwF_pow_apply : ∀ (n : ℕ) (v : Fin r → ℂ) (i : Fin r), (i : ℕ) < n →
    (hwF r ^ n) v i = 0
  | n + 1, v, i, h => by
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨_ | i, hi⟩ := i
    · exact hwF_apply_zero _ ⟨0, hi⟩ rfl
    · rw [hwF_apply_succ _ i hi]
      exact hwF_pow_apply n v ⟨i, by omega⟩ (by dsimp at h ⊢; omega)

lemma qBracket_natCast_self [r.AtLeastTwo] : qBracket r (r : ℂ) = 0 :=
  (qBracket_eq_zero_iff (NeZero.ne r)).2 ⟨1, by simp⟩

lemma hwCoeff_self [r.AtLeastTwo] (α : ℂ) : hwCoeff r α r = 0 := by
  simp [hwCoeff, qBracket_natCast_self]

lemma hwCoeff_zero (α : ℂ) : hwCoeff r α 0 = 0 := by simp [hwCoeff]

lemma hwCoeff_succ_sub [r.AtLeastTwo] (α : ℂ) (i : ℕ) :
    hwCoeff r α (i + 1) - hwCoeff r α i =
      (qBracket r 1)⁻¹ * qBracket r (hwWeight r α i) := by
  have h₁ : qBracket r 1 ≠ 0 := qBracket_one_ne_zero
  have key : qBracket r ((i + 1 : ℕ) : ℂ) * qBracket r (α + r - (i + 1 : ℕ)) -
      qBracket r i * qBracket r (α + r - i) = qBracket r 1 * qBracket r (hwWeight r α i) := by
    simp only [qBracket, hwWeight, mul_sub, sub_mul, ← qPow_add]
    push_cast
    ring_nf
  rw [hwCoeff, hwCoeff]
  field_simp
  linear_combination key

variable (r) [r.AtLeastTwo]

/-- The operators satisfy the defining relations. -/
theorem hw_rel (α : ℂ) ⦃a b : Module.End ℂ (Fin r → ℂ)⦄
    (h : Rel r (hwE r α) (hwF r) (hwDiag r fun i => hwWeight r α i)
      (hwDiag r fun i => qPow r (hwWeight r α i))
      (hwDiag r fun i => qPow r (-hwWeight r α i)) a b) : a = b := by
  refine LinearMap.ext fun v => funext fun i => ?_
  obtain ⟨i, hi⟩ := i
  cases h
  case K_mul_Kinv => simp [← mul_assoc, qPow_mul_neg]
  case Kinv_mul_K => simp [← mul_assoc, ← qPow_add]
  case H_mul_K => simp [mul_left_comm]
  case H_mul_Kinv => simp [mul_left_comm]
  case H_E =>
    simp only [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, hwDiag_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h' : i + 1 < r
    · simp only [hwE_apply α _ i h', hwDiag_apply, hwWeight]; push_cast; ring
    · simp [hwE_apply_last α _ ⟨i, hi⟩ (by dsimp; omega)]
  case H_F =>
    simp only [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, hwDiag_apply,
      LinearMap.neg_apply, Pi.neg_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    cases i with
    | zero => simp only [hwF_apply_zero _ (⟨0, hi⟩ : Fin r) rfl]; ring
    | succ i => simp only [hwF_apply_succ _ i hi, hwDiag_apply, hwWeight]; push_cast; ring
  case K_E =>
    simp only [Module.End.mul_apply, hwDiag_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases h' : i + 1 < r
    · simp only [hwE_apply α _ i h', hwDiag_apply]
      have e : qPow r (hwWeight r α i) * qPow r (-hwWeight r α (i + 1)) = qPow r 2 := by
        rw [← qPow_add, hwWeight, hwWeight]; congr 1; push_cast; ring
      linear_combination (hwCoeff r α (i + 1) * v ⟨i + 1, h'⟩) * e
    · simp [hwE_apply_last α _ ⟨i, hi⟩ (by dsimp; omega)]
  case K_F =>
    simp only [Module.End.mul_apply, hwDiag_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    cases i with
    | zero => simp only [hwF_apply_zero _ (⟨0, hi⟩ : Fin r) rfl]; ring
    | succ i =>
      simp only [hwF_apply_succ _ i hi, hwDiag_apply]
      rw [← mul_assoc, ← qPow_add, hwWeight, hwWeight]
      congr 2; push_cast; ring
  case E_F =>
    simp only [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, hwDiag_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    have hFE : hwF r (hwE r α v) ⟨i, hi⟩ = hwCoeff r α i * v ⟨i, hi⟩ := by
      cases i with
      | zero => rw [hwCoeff_zero, zero_mul]; exact hwF_apply_zero _ _ rfl
      | succ i => rw [hwF_apply_succ _ i hi, hwE_apply α v i hi]
    have hEF : hwE r α (hwF r v) ⟨i, hi⟩ = hwCoeff r α (i + 1) * v ⟨i, hi⟩ := by
      by_cases h' : i + 1 < r
      · rw [hwE_apply α _ i h', hwF_apply_succ _ i h']
      · rw [hwE_apply_last α _ ⟨i, hi⟩ (by dsimp; omega), show i + 1 = r by omega,
          hwCoeff_self, zero_mul]
    rw [hEF, hFE, ← sub_mul, hwCoeff_succ_sub]
    simp only [qBracket]
    ring
  case E_pow => simpa using hwE_pow_apply α r v ⟨i, hi⟩ (by omega)
  case F_pow => simpa using hwF_pow_apply r v ⟨i, hi⟩ hi

variable {r}

/-- A module on `ℂ^r` with the standard vectors as weight vectors is a weight module. -/
lemma isWeightModule_of_single {act : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ (Fin r → ℂ)}
    (w : Fin r → ℂ) (hH : ∀ i, act H (Pi.single i 1) = w i • Pi.single i 1)
    (hK : ∀ i, act K (Pi.single i 1) = qPow r (w i) • Pi.single i 1) :
    isWeightModule r ⟨FGModuleCat.of ℂ (Fin r → ℂ), act⟩ := by
  refine isWeightModule_of_span (eq_top_iff.2 fun v _ => ?_)
  have h : v = ∑ i, v i • (Pi.single i 1 : Fin r → ℂ) := by ext j; simp [Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <| Submodule.mem_iSup_of_mem (w i)
    ⟨Module.End.mem_eigenspace_iff.2 (hH i), Module.End.mem_eigenspace_iff.2 (hK i)⟩

variable (r)

/-- The character with weight `k r`. -/
def lineCharacter (k : ℤ) : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] ℂ :=
  lift 0 0 (k * r : ℂ) (qPow r (k * r)) (qPow r (-(k * r))) fun a b h => by
    have e : qPow r (k * r) = qPow r (-(k * r)) := by
      rw [← sub_eq_zero, ← qBracket, qBracket_eq_zero_iff (NeZero.ne r)]
      exact ⟨k, mul_comm _ _⟩
    have hr : r ≠ 0 := NeZero.ne r
    cases h
    case K_mul_Kinv => exact qPow_mul_neg r _
    case Kinv_mul_K => rw [mul_comm]; exact qPow_mul_neg r _
    case H_mul_K => ring
    case H_mul_Kinv => ring
    case E_F => rw [e]; simp
    all_goals simp [zero_pow hr]

variable {r}

lemma isWeightModule_line (k : ℤ) : isWeightModule r
    ⟨FGModuleCat.of ℂ ℂ, (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lineCharacter r k)⟩ := by
  refine isWeightModule_of_span (eq_top_iff.2 fun x _ =>
    Submodule.mem_iSup_of_mem (k * r : ℂ) ⟨?_, ?_⟩)
  · exact Module.End.mem_eigenspace_iff.2 (by simp [lineCharacter, mul_assoc])
  · exact Module.End.mem_eigenspace_iff.2 (by simp [lineCharacter])

end Canon.UnrolledQuantumGroup
