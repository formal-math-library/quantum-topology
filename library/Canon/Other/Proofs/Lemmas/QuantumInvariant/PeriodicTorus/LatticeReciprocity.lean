import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Reciprocity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ResidueSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Reciprocity on the weight lattice of `SU(n)`

The roots of `SU(n)` are the vectors `vectorOfSum 0 x`, on whose coordinates `x` the form is the
matrix `1 + J`, `J` all ones: even, positive definite, of determinant `n`. So reciprocity of lattice
Gauss sums turns a sum over weights modulo `n N` into one over roots modulo `P`.

## Main results

* `Canon.sum_tracelessForm_reciprocity`
-/

noncomputable section

open Finset Matrix Complex

namespace Canon

variable {m : ℕ}

/-- The matrix of the form on roots, in their first coordinates. -/
def rootGram (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := 1 + Matrix.of fun _ _ => 1

/-- The differences from the last coordinate. -/
def lastDiff (a : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => a i.castSucc - a (Fin.last m)

theorem isEven_rootGram : IntegralForm.IsEven (rootGram m) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ?_⟩
  · simp [rootGram, Matrix.one_apply, eq_comm]
  · simp [rootGram]

theorem det_rootGram : (rootGram m).det = m + 1 := by
  have e : (Matrix.of fun _ _ => 1 : Matrix (Fin m) (Fin m) ℤ) =
      replicateCol Unit (fun _ => (1 : ℤ)) * replicateRow Unit fun _ => (1 : ℤ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [rootGram, e, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

theorem signature_rootGram : IntegralForm.signature (rootGram m) = m := by
  have hpos : (IntegralForm.realForm (rootGram m)).PosDef := fun x hx => by
    have e : IntegralForm.realForm (rootGram m) x = ∑ i, x i ^ 2 + (∑ i, x i) ^ 2 := by
      simp only [IntegralForm.realForm, Matrix.toQuadraticForm',
        LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
      simp [rootGram, dotProduct, mulVec, Matrix.one_apply, add_mul, Finset.sum_add_distrib,
        mul_add, sq, Finset.sum_mul]
    rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have : 0 < x i ^ 2 := sq_pos_of_ne_zero hi
    nlinarith [single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i),
      sq_nonneg (∑ i, x i)]
  have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (Fin m → ℝ)) ≤
      sigPos (IntegralForm.realForm (rootGram m)) :=
    le_sigPos_of_posDef _ fun x hx => hpos x.1 fun h => hx (Subtype.ext h)
  have h2 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := IntegralForm.realForm (rootGram m))
  rw [finrank_top, Module.finrank_fin_fun] at h1
  rw [Module.finrank_fin_fun] at h2
  rw [IntegralForm.signature]
  omega

theorem rootGram_mulVec (x : Fin m → ℤ) :
    rootGram m *ᵥ x = lastDiff (vectorOfSum 0 x) := by
  funext i
  simp [rootGram, lastDiff, vectorOfSum, mulVec, dotProduct, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib]

theorem tracelessForm_vectorOfSum_zero (a : Fin (m + 1) → ℤ) (x : Fin m → ℤ) :
    tracelessForm a (vectorOfSum 0 x) = ((lastDiff a ⬝ᵥ x : ℤ) : ℚ) := by
  rw [tracelessForm_of_sum_eq_zero a (sum_vectorOfSum 0 x), Fin.sum_univ_castSucc]
  simp [vectorOfSum, lastDiff, dotProduct, sub_eq_add_neg, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The form is the dual of the form on roots. -/
theorem dualPairing_lastDiff (a b : Fin (m + 1) → ℤ) :
    dualPairing (rootGram m) (lastDiff a) (lastDiff b) = tracelessForm a b := by
  set z : Fin m → ℤ := fun i => (m + 1 : ℕ) * b i.castSucc - ∑ k, b k with hz
  have hz' : vectorOfSum 0 z = ((m + 1 : ℕ) : ℤ) • b + fun _ => -∑ k, b k := by
    funext i
    induction i using Fin.lastCases with
    | cast k => simp [vectorOfSum, z, sub_eq_add_neg]
    | last =>
      simp [vectorOfSum, z, Fin.sum_univ_castSucc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
  have hC : rootGram m *ᵥ z = ((m + 1 : ℕ) : ℤ) • lastDiff b := by
    rw [rootGram_mulVec, hz']
    funext i
    simp [lastDiff]
    ring
  have h := dualPairing_mulVec_right (A := rootGram m)
    (by rw [det_rootGram]; positivity) (lastDiff a) z
  rw [hC, dualPairing_smul_right, ← tracelessForm_vectorOfSum_zero, hz', tracelessForm_add_right,
    tracelessForm_smul_right, tracelessForm_comm a (fun _ => -∑ k, b k), tracelessForm_const,
    add_zero] at h
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 (by positivity)) h

/-- **Reciprocity on the weight lattice of `SU(m + 1)`.** -/
theorem sum_tracelessForm_reciprocity {P : ℤ} (hP : P ≠ 0) {N : ℕ} (hN : 0 < N)
    (η : Fin (m + 1) → ℤ) :
    ∑ l : Fin (m + 1) → Fin ((m + 1) * N), expPiI (((P : ℚ) * tracelessForm (fun i => (l i : ℤ))
        (fun i => (l i : ℤ)) - 2 * tracelessForm (fun i => (l i : ℤ)) η) / N) =
      ((m + 1 : ℕ) : ℂ) ^ m * (Real.sqrt (m + 1 : ℕ) : ℂ) / (Real.sqrt P.natAbs : ℂ) ^ m *
        cexp (Real.pi * I / 4 * (P.sign * m : ℤ)) * (Real.sqrt N : ℂ) ^ (m + 2) *
        ∑ x : Fin m → Fin P.natAbs,
          expPiI (-(tracelessForm (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
            (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) / ((P : ℚ) * N))) := by
  classical
  have hC := isEven_rootGram (m := m)
  have hdet : (rootGram m).det ≠ 0 := by rw [det_rootGram]; positivity
  have hδ : (rootGram m).det.natAbs = m + 1 := by rw [det_rootGram]; rfl
  have : NeZero ((m + 1) * N) := ⟨mul_ne_zero m.succ_ne_zero hN.ne'⟩
  have key := sum_expPiI_reciprocity hC hdet hP hN.ne' (lastDiff (-η))
  rw [hδ, signature_rootGram, Fintype.card_fin] at key
  -- the left side
  set g : (Fin m → ℤ) → ℂ := fun y => expPiI (((P : ℚ) * dualPairing (rootGram m) y y +
    2 * dualPairing (rootGram m) (lastDiff (-η)) y) / N) with hg
  have hper : ∀ y z : Fin m → ℤ, g (y + (((m + 1) * N : ℕ) : ℤ) • z) = g y := fun y z => by
    obtain ⟨u, hu⟩ := exists_mulVec_eq_natAbs_det_smul (rootGram m) z
    rw [show (((m + 1) * N : ℕ) : ℤ) • z = (N : ℤ) • (rootGram m *ᵥ u) by
      rw [hu, smul_smul, hδ]; push_cast; ring_nf]
    exact expPiI_gaussSum_periodic hC hdet P hN.ne' _ y u
  let π : (Fin (m + 1) → ZMod ((m + 1) * N)) →+ (Fin m → ZMod ((m + 1) * N)) :=
    AddMonoidHom.mk' (fun l i => l i.castSucc - l (Fin.last m)) fun l l' => funext fun i => by
      simp only [Pi.add_apply]; ring
  have hπ : Function.Surjective π := fun y => ⟨Fin.snoc y 0, funext fun i => by simp [π]⟩
  have hterm : ∀ l : Fin (m + 1) → ZMod ((m + 1) * N),
      g (fun i => ((π l i).val : ℤ)) = g (lastDiff fun i => ((l i).val : ℤ)) := fun l => by
    refine ((hper _ fun i => (lastDiff (fun i => ((l i).val : ℤ)) i) / (((m + 1) * N : ℕ) : ℤ))
      ).symm.trans (congrArg g (funext fun i => ?_))
    have e : ((π l i).val : ℤ) =
        lastDiff (fun i => ((l i).val : ℤ)) i % (((m + 1) * N : ℕ) : ℤ) := by
      rw [← ZMod.val_intCast]
      simp [π, lastDiff]
    rw [Pi.add_apply, Pi.smul_apply, e, smul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  have hcount := card_mul_sum_comp π hπ fun y => g fun i => ((y i).val : ℤ)
  simp only [hterm, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin] at hcount
  rw [sum_zmod_val (fun l : Fin (m + 1) → ℤ => g (lastDiff l)), sum_zmod_val g] at hcount
  have hne : (((m + 1) * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hleft : ∀ l : Fin (m + 1) → ℤ, g (lastDiff l) = expPiI (((P : ℚ) * tracelessForm l l -
      2 * tracelessForm l η) / N) := fun l => by
    simp only [hg, dualPairing_lastDiff, tracelessForm_neg_left, tracelessForm_comm η]
    ring_nf
  simp only [hleft] at hcount
  -- the right side
  have hright : ∀ x : Fin m → ℤ, expPiI (-dualPairing (rootGram m)
      (lastDiff (-η) + (N : ℤ) • (rootGram m *ᵥ x))
      (lastDiff (-η) + (N : ℤ) • (rootGram m *ᵥ x)) / ((P : ℚ) * N)) =
      expPiI (-(tracelessForm (η + (N : ℤ) • -vectorOfSum 0 x)
        (η + (N : ℤ) • -vectorOfSum 0 x) / ((P : ℚ) * N))) := fun x => by
    rw [rootGram_mulVec, show lastDiff (-η) + (N : ℤ) • lastDiff (vectorOfSum 0 x) =
      lastDiff (-(η + (N : ℤ) • -vectorOfSum 0 x)) from funext fun i => by simp [lastDiff]; ring,
      dualPairing_lastDiff, tracelessForm_neg_left, tracelessForm_comm, tracelessForm_neg_left,
      neg_neg, neg_div]
  have hneg : ∑ x : Fin m → Fin P.natAbs,
      expPiI (-(tracelessForm (η + (N : ℤ) • -vectorOfSum 0 fun i => (x i : ℤ))
        (η + (N : ℤ) • -vectorOfSum 0 fun i => (x i : ℤ)) / ((P : ℚ) * N))) =
      ∑ x : Fin m → Fin P.natAbs,
        expPiI (-(tracelessForm (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
          (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) / ((P : ℚ) * N))) := by
    refine sum_vectorOfSum_map (Int.natAbs_pos.2 hP) Neg.neg Neg.neg
      (fun v h => by simp [h]) (fun v h => by simp [h]) neg_neg neg_neg
      (fun v b hb => ⟨-b, by simp [hb], by simp; abel⟩)
      (fun v b hb => ⟨-b, by simp [hb], by simp; abel⟩)
      (f := fun v => expPiI (-(tracelessForm (η + (N : ℤ) • v) (η + (N : ℤ) • v) /
        ((P : ℚ) * N)))) fun v b hb => ?_
    obtain ⟨k, hk⟩ := exists_tracelessForm_self_eq_two_mul hb
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (P.natAbs : ℤ) = P * s :=
      ⟨P.sign, by rw [mul_comm, Int.sign_mul_self]⟩
    have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hP' : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP
    set u := η + (N : ℤ) • v with hu
    rw [show η + (N : ℤ) • (v + (P.natAbs : ℤ) • b) = u + ((N : ℤ) * (P * s)) • b by
      rw [hu, hs, smul_add, smul_smul, add_assoc]]
    clear_value u
    rw [show -(tracelessForm (u + ((N : ℤ) * (P * s)) • b) (u + ((N : ℤ) * (P * s)) • b) /
          ((P : ℚ) * N)) = -(tracelessForm u u / ((P : ℚ) * N)) +
          2 * ((-(s * ∑ i, u i * b i) - N * P * s * s * k : ℤ) : ℚ) by
      simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
        tracelessForm_smul_right, tracelessForm_comm b u, hk, tracelessForm_of_sum_eq_zero u hb]
      push_cast
      field_simp
      ring, AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]
  simp only [hright] at key
  rw [hneg] at key
  -- the constants
  have hsN : (Real.sqrt N : ℂ) * Real.sqrt N = (N : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  have hsP : (Real.sqrt P.natAbs : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast Int.natAbs_pos.2 hP)).ne'
  rw [Real.sqrt_div (Nat.cast_nonneg _), ofReal_div, div_pow] at key
  refine mul_left_cancel₀ (pow_ne_zero m hne) ?_
  simp only [Nat.cast_pow] at hcount
  rw [hcount, pow_succ]
  simp only [hg] at key ⊢
  rw [show (((m + 1) * N : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * N by push_cast; ring] at *
  rw [mul_pow]
  linear_combination ((m + 1 : ℕ) : ℂ) ^ m * (N : ℂ) ^ m * N * key -
    ((m + 1 : ℕ) : ℂ) ^ m * (N : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) ^ m * (Real.sqrt (m + 1 : ℕ) : ℂ) /
      (Real.sqrt P.natAbs : ℂ) ^ m * cexp (Real.pi * I / 4 * (P.sign * m : ℤ)) *
      (Real.sqrt N : ℂ) ^ m * ∑ x : Fin m → Fin P.natAbs,
        expPiI (-(tracelessForm (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
          (η + (N : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) / ((P : ℚ) * N)))) * hsN

end Canon

end
