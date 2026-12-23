/-
The weight of a block in the eigenfunctions of the loops.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.OctahedralValue
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.TetraDuality

/-!
# The weight of a block

A loop about a puncture slides along its strand through the block, so only the products of
eigenfunctions with one colour for each strand occur in the weight of a block.  Pairing with one
loop on each strand and inverting the S-matrix by the duality of the squared tetrahedral
coefficient gives the coefficient `K⁹` times that square over the weights of the strands.

## Main results

* `TuraevViro.ShadowLink.blockWeight_eq_of_slide`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- The edges of a block from those at its four corners. -/
def ofCorners (T : Fin 4 → Fin 3 → Colour r) : Fin 4 → Fin 4 → Colour r :=
  fun i => Fin.insertNth i zeroColour (T i)

theorem cornerColours_ofCorners (T : Fin 4 → Fin 3 → Colour r) (i : Fin 4) :
    cornerColours (ofCorners T) i = T i :=
  funext fun _ => Fin.insertNth_apply_succAbove (α := fun _ => Colour r) _ _ _ _

/-- The weight of a block sees the colours at the corners only. -/
theorem blockWeight_eq_ofCorners (x : Fin 4 → Fin 4 → Colour r) :
    blockWeight q x = blockWeight q (ofCorners (cornerColours x)) := by
  have h : ∀ i k, i ≠ k → ofCorners (cornerColours x) i k = x i k := fun i k hik => by
    obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    exact congrFun (cornerColours_ofCorners (cornerColours x) i) n
  have h1 : ∀ i n, ofCorners (cornerColours x) i (i.succAbove n) = x i (i.succAbove n) :=
    fun i n => h _ _ (Fin.succAbove_ne i n).symm
  have h2 : ∀ k n, ofCorners (cornerColours x) (Fin.succAbove k n) k = x (Fin.succAbove k n) k :=
    fun k n => h _ _ (Fin.succAbove_ne k n)
  simp only [blockWeight, cubeSum, triInv, faceColours, h1, h2]
  congr 3

/-- The weight of a block vanishes unless the colours at every corner are admissible. -/
theorem blockWeight_eq_zero {x : Fin 4 → Fin 4 → Colour r} {i : Fin 4}
    (h : ¬IsAdmTriple (cornerColours x i)) : blockWeight q x = 0 := by
  have ht : ∀ d e f : ℕ, tetrahedronTerm r q (x i (i.succAbove 2)).1 (x i (i.succAbove 1)).1
      (x i (i.succAbove 0)).1 d e f = 0 := fun d e f => if_neg fun h' => h <| by
    simp only [IsAdmTriple, cornerColours]
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h' ⊢
    omega
  have hc : cubeSum q x = 0 := mul_eq_zero_of_right _ <| sum_eq_zero fun s _ =>
    mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ht _ _ _))) _
  simp [blockWeight, hc]

/-- The triple of zeros has weight one. -/
theorem tripleWeight_zeroColour : tripleWeight q (fun _ => (zeroColour : Colour r)) = 1 := by
  simp [tripleWeight, triInv, zeroColour, colorWeight, triangleInv, IsAdmissibleTriple,
    thetaCoefficient, Canon.qFactorial, Canon.qInt, Canon.qNat]

/-- **The weight of a block**, from the sliding of loops and the collapse of the cube. -/
theorem blockWeight_eq_of_slide
    (hK : vertexFactor q r ≠ 0) (hw : ∀ c : Colour r, colorWeight q c.1 ≠ 0)
    (hS : ∀ a b : Colour r, ∑ x, sMat q a x * sMat q x b = if a = b then vertexFactor q r else 0)
    (hdual : ∀ i : Fin 6 → Colour r,
      ∑ z : Fin 6 → Colour r, (∏ k, sMat q (i k) (z k)) * tetraSquare q z =
        vertexFactor q r ^ 3 * tetraSquare q fun k => i (k + 3))
    (hadj : ∀ (j : Fin 3) (p : Colour r) (f g : (Fin 3 → Colour r) → ℂ),
      ∑ x, tripleWeight q x * g x * loopOp q j p f x =
        ∑ x, tripleWeight q x * loopOp q j p g x * f x)
    (heigen : ∀ (a : Fin 3 → Colour r) (j : Fin 3) (p : Colour r) (x : Fin 3 → Colour r),
      loopOp q j p (loopVec q a) x = sMat q (a j) p / colorWeight q (a j).1 * loopVec q a x)
    (horigin : ∀ a : Fin 3 → Colour r,
      IsAdmTriple a → loopVec q a (fun _ => zeroColour) = vertexFactor q r)
    (hvanish : ∀ a : Fin 3 → Colour r, ¬IsAdmTriple a → loopVec q a = 0)
    (hexp : ∀ f : (Fin 3 → Colour r) → ℂ, (∀ x, ¬IsAdmTriple x → f x = 0) → ∀ x, f x =
      ∑ a, (∑ y, tripleWeight q y * (f y * loopVec q a y)) *
        (loopVec q a x * ((∏ n, colorWeight q (a n).1) / vertexFactor q r ^ 4)))
    (hslide : ∀ (x : Fin 4 → Fin 4 → Colour r) (i k : Fin 4) (j j' : Fin 3),
      i.succAbove j = k → k.succAbove j' = i → ∀ p,
        loopOp q j p (fun y => blockWeight q (Function.update x i (i.insertNth (x i i) y)))
            (cornerColours x i) =
          loopOp q j' p (fun y => blockWeight q (Function.update x k (k.insertNth (x k k) y)))
            (cornerColours x k))
    (hcube : ∀ p : Fin 6 → Colour r, ∑ T : Fin 4 → Fin 3 → Colour r,
      (∏ i, tripleWeight q (T i) * (![loopOp q 0 (p 0) (loopOp q 1 (p 1) (unitVec)),
        loopOp q 1 (p 5) (loopOp q 2 (p 4) (unitVec)), loopOp q 2 (p 3) (unitVec),
        loopOp q 0 (p 2) (unitVec)] i) (T i)) * blockWeight q (ofCorners T) =
      tetraSquare q fun m => p (m + 3))
    (x : Fin 4 → Fin 4 → Colour r) :
    blockWeight q x = ∑ z : Fin 6 → Colour r,
      vertexFactor q r ^ 9 * tetraSquare q z / (∏ k, colorWeight q (z k).1) *
        ∏ i, (loopVec q (cornerStrandColours z i) (cornerColours x i) *
          ((∏ n, colorWeight q (cornerStrandColours z i n).1) / vertexFactor q r ^ 4)) := by
  classical
  set K := vertexFactor q r
  let ω : (Fin 3 → Colour r) → ℂ := fun a => (∏ n, colorWeight q (a n).1) / K ^ 4
  let F : (Fin 4 → Fin 3 → Colour r) → ℂ := fun T => blockWeight q (ofCorners T)
  let c : (Fin 4 → Fin 3 → Colour r) → ℂ := fun A =>
    ∑ T, (∏ i, tripleWeight q (T i) * loopVec q (A i) (T i)) * F T
  -- the expansion in products of eigenfunctions
  have hker : ∀ y, IsAdmTriple y → ∀ X, ∑ a, tripleWeight q y * loopVec q a y *
      (loopVec q a X * ω a) = if y = X then 1 else 0 := fun y hy X => by
    have h := hexp (fun t => if y = t then 1 else 0)
      (fun t ht => if_neg fun e : y = t => ht (e ▸ hy)) X
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true] at h
    exact h.symm
  have hF : ∀ X, F X = ∑ A, c A * ∏ i, loopVec q (A i) (X i) * ω (A i) := fun X => by
    have h1 : ∀ T, (∑ A : Fin 4 → Fin 3 → Colour r, (∏ i, tripleWeight q (T i) *
        loopVec q (A i) (T i)) * F T * ∏ i, loopVec q (A i) (X i) * ω (A i)) =
        if T = X then F T else 0 := fun T => by
      by_cases hT : ∀ i, IsAdmTriple (T i)
      · simp only [mul_right_comm _ (F T), ← sum_mul, ← prod_mul_distrib]
        rw [← Fintype.prod_sum fun i a =>
          tripleWeight q (T i) * loopVec q a (T i) * (loopVec q a (X i) * ω a)]
        simp only [hker _ (hT _)]
        by_cases hTX : T = X
        · simp [hTX]
        · obtain ⟨i, hi⟩ := Function.ne_iff.1 hTX
          rw [if_neg hTX, prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]
      · push Not at hT
        obtain ⟨i, hi⟩ := hT
        have : F T = 0 := blockWeight_eq_zero (i := i) (by rwa [cornerColours_ofCorners])
        simp [this]
    simp only [c, sum_mul]
    rw [sum_comm]
    simp only [h1, sum_ite_eq', mem_univ, if_true]
  -- a loop at a corner multiplies the coefficient by its eigenvalue
  have hmove : ∀ A (i : Fin 4) (j : Fin 3) (p : Colour r),
      c A * (sMat q (A i j) p / colorWeight q (A i j).1) =
        ∑ T, (∏ m, tripleWeight q (T m) * loopVec q (A m) (T m)) *
          loopOp q j p (fun y => F (Function.update T i y)) (T i) := fun A i j p => by
    simp only [c, sum_mul]
    rw [← (Fin.insertNthEquiv (fun _ => Fin 3 → Colour r) i).sum_comp,
      ← (Fin.insertNthEquiv (fun _ => Fin 3 → Colour r) i).sum_comp]
    simp only [Fintype.sum_prod_type_right, Fin.insertNthEquiv_apply]
    refine sum_congr rfl fun R _ => ?_
    simp only [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    set P := ∏ m, tripleWeight q (R m) * loopVec q (A (i.succAbove m)) (R m)
    calc ∑ y, tripleWeight q y * loopVec q (A i) y * P * F (i.insertNth y R) *
          (sMat q (A i j) p / colorWeight q (A i j).1)
        = P * ∑ y, tripleWeight q y * loopOp q j p (loopVec q (A i)) y *
            F (i.insertNth y R) := by
          simp only [heigen, mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [← hadj, mul_sum]
          exact sum_congr rfl fun y _ => by
            simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.update_insertNth]
            ring
  have hupd : ∀ T i y, ofCorners (Function.update T i y) =
      Function.update (ofCorners (r := r) T) i (i.insertNth (ofCorners T i i) y) := fun T i y => by
    rw [show ofCorners T i i = zeroColour from Fin.insertNth_apply_same _ _ _]
    exact funext fun m => Function.apply_update (α := fun _ => Fin 3 → Colour r)
      (β := fun _ => Fin 4 → Colour r)
      (fun (m : Fin 4) (t : Fin 3 → Colour r) => (Fin.insertNth m zeroColour t : Fin 4 → Colour r))
      T i y m
  -- so a strand has one colour
  have heq : ∀ a b : Colour r, (∀ p, sMat q a p / colorWeight q a.1 =
      sMat q b p / colorWeight q b.1) → a = b := fun a b h => by
    have h' : ∑ p, sMat q a p / colorWeight q a.1 * sMat q p a =
        ∑ p, sMat q b p / colorWeight q b.1 * sMat q p a := by simp only [h]
    simp only [div_mul_eq_mul_div, ← sum_div, hS, if_true] at h'
    by_contra hab
    rw [if_neg (Ne.symm hab), zero_div] at h'
    exact div_ne_zero hK (hw a) h'
  have hsupp : ∀ A, c A ≠ 0 → ∀ i k j j', i.succAbove j = k → k.succAbove j' = i →
      A i j = A k j' := fun A hA i k j j' h h' => heq _ _ fun p => mul_left_cancel₀ hA <| by
    rw [hmove, hmove]
    refine sum_congr rfl fun T _ => congrArg _ ?_
    simp only [F, hupd]
    have := hslide (ofCorners T) i k j j' h h' p
    rwa [cornerColours_ofCorners, cornerColours_ofCorners] at this
  -- the colours of the strands
  let R : (Fin 4 → Fin 3 → Colour r) → Fin 6 → Colour r := fun A =>
    ![A 0 0, A 0 1, A 0 2, A 2 2, A 1 2, A 1 1]
  have hR : ∀ z, R (cornerStrandColours z) = z := fun z => by
    funext m; fin_cases m <;> rfl
  have hA : ∀ A, c A ≠ 0 → cornerStrandColours (R A) = A := fun A h => by
    have hs := hsupp A h
    funext i n
    fin_cases i <;> fin_cases n <;> first
      | rfl
      | exact hs 0 1 0 0 rfl rfl
      | exact hs 0 2 1 0 rfl rfl
      | exact hs 0 3 2 0 rfl rfl
      | exact hs 1 2 1 1 rfl rfl
      | exact hs 1 3 2 1 rfl rfl
      | exact hs 2 3 2 2 rfl rfl
  have hF' : ∀ X, F X = ∑ z, c (cornerStrandColours z) *
      ∏ i, loopVec q (cornerStrandColours z i) (X i) * ω (cornerStrandColours z i) := fun X => by
    rw [hF]
    exact (Fintype.sum_of_injective _ (Function.LeftInverse.injective hR) _ _
      (fun A hA' => mul_eq_zero_of_left (by_contra fun h => hA' ⟨R A, hA A h⟩) _)
      fun z => rfl).symm
  -- the pairing with one loop on each strand
  have hbase : ∀ a : Fin 3 → Colour r, IsAdmTriple a →
      ∑ t, tripleWeight q t * loopVec q a t * unitVec t = K := fun a ha => by
    rw [sum_eq_single (fun _ => zeroColour) (fun t _ ht => by simp [unitVec, ht]) (by simp)]
    simp [unitVec, tripleWeight_zeroColour, horigin a ha, K]
  have hv : ∀ a j p f, ∑ t, tripleWeight q t * loopVec q a t * loopOp q j p f t =
      sMat q (a j) p / colorWeight q (a j).1 * ∑ t, tripleWeight q t * loopVec q a t * f t :=
    fun a j p f => by
      rw [hadj, mul_sum]
      exact sum_congr rfl fun t _ => by rw [heigen]; ring
  have hpair : ∀ p : Fin 6 → Colour r, tetraSquare q (fun m => p (m + 3)) =
      ∑ z, c (cornerStrandColours z) *
        ((∏ k, colorWeight q (z k).1) * (∏ k, sMat q (z k) (p k)) / K ^ 12) := fun p => by
    rw [← hcube]
    change ∑ T, _ * F T = _
    simp only [hF', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp only [mul_left_comm _ (c (cornerStrandColours z)), ← mul_sum, ← prod_mul_distrib]
    by_cases hc : c (cornerStrandColours z) = 0
    · rw [hc, zero_mul, zero_mul]
    have hadm : ∀ i, IsAdmTriple (cornerStrandColours z i) := fun i => by
      by_contra h
      refine hc (sum_eq_zero fun T _ => mul_eq_zero_of_left (prod_eq_zero (mem_univ i) ?_) _)
      rw [hvanish _ h, Pi.zero_apply, mul_zero]
    refine congrArg _ ?_
    rw [← Fintype.prod_sum fun i t => tripleWeight q t * (![loopOp q 0 (p 0) (loopOp q 1 (p 1)
      unitVec), loopOp q 1 (p 5) (loopOp q 2 (p 4) unitVec), loopOp q 2 (p 3) unitVec,
      loopOp q 0 (p 2) unitVec] i) t *
        (loopVec q (cornerStrandColours z i) t * ω (cornerStrandColours z i))]
    have hre : ∀ i (f : (Fin 3 → Colour r) → ℂ), ∑ t, tripleWeight q t * f t *
        (loopVec q (cornerStrandColours z i) t * ω (cornerStrandColours z i)) =
        ω (cornerStrandColours z i) *
          ∑ t, tripleWeight q t * loopVec q (cornerStrandColours z i) t * f t := fun i f => by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hre 0, hre 1, hre 2, hre 3]
    simp only [hv, hbase _ (hadm _), ω, Fin.prod_univ_three, Fin.prod_univ_six]
    have hz : ∀ k, colorWeight q (z k).1 ≠ 0 := fun k => hw _
    simp [cornerStrandColours, FundamentalShadowLink.strandBetween, Fin.succAbove]
    field_simp [hz 0, hz 1, hz 2, hz 3, hz 4, hz 5]
  -- inversion by the duality
  have hcoef : ∀ z, c (cornerStrandColours z) =
      K ^ 9 * tetraSquare q z / ∏ k, colorWeight q (z k).1 := fun z => by
    have hsymm : ∀ a b : Colour r, sMat q a b = sMat q b a := fun a b =>
      congrArg (qNat q) (Nat.mul_comm _ _)
    have hshift : ∀ y : Fin 6 → Colour r, (fun k => y (k + 3 + 3)) = y := fun y =>
      funext fun k => congrArg y (by revert k; decide)
    have h1 : ∑ p : Fin 6 → Colour r, (∏ k, sMat q (z k) (p k)) * tetraSquare q
        (fun m => p (m + 3)) = K ^ 3 * tetraSquare q z := by
      rw [← ((Equiv.addRight (3 : Fin 6)).arrowCongr (Equiv.refl (Colour r))).sum_comp]
      refine Eq.trans ?_ ((hdual fun k => z (k + 3)).trans (by rw [hshift]))
      refine sum_congr rfl fun p _ => congrArg₂ (· * ·) ?_ (congrArg _ ?_)
      · rw [← Equiv.prod_comp (Equiv.addRight (3 : Fin 6))]
        exact prod_congr rfl fun k _ => by simp
      · funext m
        simp
    simp only [hpair, mul_sum] at h1
    rw [sum_comm] at h1
    have h2 : ∀ y, ∑ p : Fin 6 → Colour r, (∏ k, sMat q (z k) (p k)) * (c (cornerStrandColours y) *
        ((∏ k, colorWeight q (y k).1) * (∏ k, sMat q (y k) (p k)) / K ^ 12)) =
        if z = y then c (cornerStrandColours y) * (∏ k, colorWeight q (y k).1) / K ^ 12 * K ^ 6
          else 0 := fun y => by
      have hs : ∑ p : Fin 6 → Colour r, (∏ k, sMat q (z k) (p k)) * (∏ k, sMat q (y k) (p k)) =
          if z = y then K ^ 6 else 0 := by
        have := sum_prod_sMat_mul_prod_sMat hS z y
        rw [Fintype.card_fin] at this
        rw [← this]
        exact sum_congr rfl fun p _ => congrArg _ (prod_congr rfl fun k _ => hsymm _ _)
      rw [show (if z = y then c (cornerStrandColours y) * (∏ k, colorWeight q (y k).1) / K ^ 12 *
          K ^ 6 else 0) = c (cornerStrandColours y) * (∏ k, colorWeight q (y k).1) / K ^ 12 *
            if z = y then K ^ 6 else 0 by rw [mul_ite, mul_zero], ← hs, mul_sum]
      exact sum_congr rfl fun p _ => by ring
    simp only [h2, sum_ite_eq, mem_univ, if_true] at h1
    rw [eq_div_iff (prod_ne_zero_iff.2 fun k _ => hw _)]
    field_simp at h1
    linear_combination h1
  rw [blockWeight_eq_ofCorners]
  change F (cornerColours x) = _
  simp only [hF', hcoef, ω, K]

end TuraevViro.ShadowLink

end
