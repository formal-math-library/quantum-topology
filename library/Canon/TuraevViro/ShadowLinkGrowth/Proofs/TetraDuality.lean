/-
The duality of the square of the tetrahedral coefficient.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# The duality of the squared tetrahedral coefficient

The finite Fourier transform in all six edges by the S-matrix takes the square of the tetrahedral
coefficient to `K³` times itself at the opposite edges.  At one vertex the transform is the
eigenfunction of the loops, which is symmetric in its two arguments, and orthogonality of the
S-matrix undoes the rest.

## Main results

* `TuraevViro.ShadowLink.sum_prod_sMat_mul_tetraSquare_of_stage`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- Six colours as those of the edges at a vertex, `z 5, z 0, z 1`, and of the opposite face. -/
def starFaceEquiv : (Fin 3 → Colour r) × (Fin 3 → Colour r) ≃ (Fin 6 → Colour r) where
  toFun p := ![p.1 1, p.1 2, p.2 0, p.2 1, p.2 2, p.1 0]
  invFun z := (![z 5, z 0, z 1], ![z 2, z 3, z 4])
  left_inv p := by ext1 <;> funext n <;> fin_cases n <;> rfl
  right_inv z := by funext k; fin_cases k <;> rfl

/-- Orthogonality of the S-matrix in several places. -/
theorem sum_prod_sMat_mul_prod_sMat
    (hS : ∀ a b : Colour r, ∑ x, sMat q a x * sMat q x b = if a = b then vertexFactor q r else 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Colour r) :
    ∑ x : ι → Colour r, (∏ n, sMat q (a n) (x n)) * (∏ n, sMat q (x n) (b n)) =
      if a = b then vertexFactor q r ^ Fintype.card ι else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun n c => sMat q (a n) c * sMat q c (b n)]
  simp only [hS]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨n, hn⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ n) (if_neg hn)

/-- **The duality**, from the transform at one vertex and its symmetry. -/
theorem sum_prod_sMat_mul_tetraSquare_of_stage
    (hS : ∀ a b : Colour r, ∑ x, sMat q a x * sMat q x b = if a = b then vertexFactor q r else 0)
    (hstage : ∀ i x : Fin 3 → Colour r, triInv q x * loopVec q i x = ∑ l : Fin 3 → Colour r,
      (∏ n, sMat q (i n) (l n)) * tetraSquare q ![l 1, l 2, x 0, x 1, x 2, l 0])
    (hsymm : ∀ i x : Fin 3 → Colour r, triInv q x * loopVec q i x = triInv q i * loopVec q x i)
    (i : Fin 6 → Colour r) :
    ∑ z : Fin 6 → Colour r, (∏ k, sMat q (i k) (z k)) * tetraSquare q z =
      vertexFactor q r ^ 3 * tetraSquare q fun k => i (k + 3) := by
  let a : Fin 3 → Colour r := ![i 5, i 0, i 1]
  let b : Fin 3 → Colour r := ![i 2, i 3, i 4]
  calc ∑ z : Fin 6 → Colour r, (∏ k, sMat q (i k) (z k)) * tetraSquare q z
      = ∑ x : Fin 3 → Colour r, ∑ l : Fin 3 → Colour r, (∏ n, sMat q (b n) (x n)) *
          ((∏ n, sMat q (a n) (l n)) * tetraSquare q (starFaceEquiv (l, x))) := by
        rw [← starFaceEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
        simp only [starFaceEquiv, Equiv.coe_fn_mk, Fin.prod_univ_six, Fin.prod_univ_three, a, b,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = ∑ x : Fin 3 → Colour r, ∑ l : Fin 3 → Colour r, (∏ n, sMat q (b n) (x n)) *
          ((∏ n, sMat q (x n) (l n)) * tetraSquare q (starFaceEquiv (l, a))) := by
        simp only [starFaceEquiv, Equiv.coe_fn_mk, ← mul_sum]
        exact sum_congr rfl fun x _ => congrArg _
          ((hstage a x).symm.trans ((hsymm a x).trans (hstage x a)))
    _ = vertexFactor q r ^ 3 * tetraSquare q fun k => i (k + 3) := by
        rw [sum_comm]
        simp only [← mul_assoc, ← sum_mul]
        simp only [sum_prod_sMat_mul_prod_sMat hS, Fintype.card_fin, ite_mul, zero_mul,
          sum_ite_eq, mem_univ, if_true]
        refine congrArg (_ * tetraSquare q ·) (funext fun k => ?_)
        fin_cases k <;> rfl

end TuraevViro.ShadowLink

end
