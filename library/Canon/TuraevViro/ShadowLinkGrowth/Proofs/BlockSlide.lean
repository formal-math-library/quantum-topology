/-
Loops through a block: sliding and the collapse of the cube.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.BlockExpansion
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.BlockSymmetry
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopAlgebra

/-!
# Loops through a block

A loop at one corner of a block about the puncture of a strand is the loop at the other end of that
strand.  When one loop on each strand is put next to the unit, two edges of each octahedron get the
colour `0`, and the octahedron collapses to one tetrahedron.

## Main results

* `TuraevViro.ShadowLink.loopOp_blockWeight_slide`
* `TuraevViro.ShadowLink.sum_loops_mul_blockWeight`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- A loop at the corner `0` of a block about the strand to the corner `1`. -/
private def standardLoop (q : ℂˣ) (p : Colour r) (x : Fin 4 → Fin 4 → Colour r) : ℂ :=
  ∑ b : Colour r, ∑ c : Colour r,
    colorWeight q b.1 * colorWeight q c.1 * triangleInv r q (x 0 1).1 b.1 c.1 ^ 2 *
      triangleInv r q (x 0 2).1 b.1 p.1 * triangleInv r q (x 0 3).1 c.1 p.1 *
      tetrahedronTerm r q (x 0 1).1 (x 0 2).1 (x 0 3).1 p.1 c.1 b.1 ^ 2 *
      blockWeight q (Function.update x 0 ![x 0 0, x 0 1, b, c])

/-- A loop at any corner in the standard position. -/
private theorem loopOp_eq_standardLoop (x : Fin 4 → Fin 4 → Colour r) {i : Fin 4} (j : Fin 3)
    (p : Colour r) (π : Equiv.Perm (Fin 4)) (h0 : π 0 = i) (h1 : π 1 = i.succAbove j)
    (h2 : π 2 = i.succAbove (j + 1)) (h3 : π 3 = i.succAbove (j + 2)) :
    loopOp q j p (fun y => blockWeight q (Function.update x i (i.insertNth (x i i) y)))
        (cornerColours x i) = standardLoop q p fun a b => x (π a) (π b) := by
  simp only [loopOp, standardLoop, cornerColours, h0, h1, h2, h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg _ ?_
  rw [← blockWeight_comp_perm _ π]
  refine congrArg _ (funext fun a => funext fun n => ?_)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [h0, Function.update_self, Function.update_self]
    fin_cases n
    · simp [h0]
    · simp [h1, cornerColours]
    · simp [h2]
    · simp [h3]
  · rw [Function.update_of_ne ha,
      Function.update_of_ne fun e => ha (π.injective (e.trans h0.symm))]

/-- The standard loop does not depend on the names of the other two corners. -/
private theorem standardLoop_swap23 (p : Colour r) (x : Fin 4 → Fin 4 → Colour r) :
    standardLoop q p (fun a b => x (Equiv.swap 2 3 a) (Equiv.swap 2 3 b)) = standardLoop q p x := by
  rw [standardLoop, standardLoop, sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 2 by decide) (show (0 : Fin 4) ≠ 3 by decide),
    Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [tetrahedronTerm_swap01 (x 0 1).1 (x 0 3).1,
      triangleInv_rotate (x 0 1).1 b.1 c.1, triangleInv_swap b.1 c.1,
      ← triangleInv_rotate (x 0 1).1 c.1 b.1]
    ring
  · rw [← blockWeight_comp_perm _ (Equiv.swap (2 : Fin 4) 3)]
    refine congrArg _ (funext fun a => funext fun n => ?_)
    fin_cases a <;> fin_cases n <;> rfl

/-- The standard loop at the other end of its strand. -/
private theorem standardLoop_swap01 (H : HasMoveIdentities r q (vertexFactor q r))
    (hK : vertexFactor q r ≠ 0) (p : Colour r) (x : Fin 4 → Fin 4 → Colour r) :
    standardLoop q p (fun a b => x (Equiv.swap 0 1 a) (Equiv.swap 0 1 b)) = standardLoop q p x := by
  have hu : ∀ b c : Colour r, blockWeight q
      (Function.update (fun a n => x (Equiv.swap 0 1 a) (Equiv.swap 0 1 n)) 0
        ![x 1 1, x 1 0, b, c]) = blockWeight q (Function.update x 1 ![x 1 0, x 1 1, b, c]) :=
    fun b c => by
      rw [← blockWeight_comp_perm _ (Equiv.swap (0 : Fin 4) 1)]
      refine congrArg _ (funext fun a => funext fun n => ?_)
      fin_cases a <;> fin_cases n <;> rfl
  have hc := H.ringOctahedron_slide p ![x 0 3, x 0 2, x 1 2, x 1 3]
    ![x 2 1, x 3 1, x 3 0, x 2 0] ![x 0 1, x 3 2, x 1 0, x 2 3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  let F : ℂ := triangleInv r q (x 1 0).1 (x 2 0).1 (x 3 0).1 *
    triangleInv r q (x 0 1).1 (x 2 1).1 (x 3 1).1
  simp only [standardLoop, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 4) ≠ 0 by decide) (show (2 : Fin 4) ≠ 1 by decide),
    Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 1 by decide),
    hu, blockWeight_eq_ring H hK, colourRing, Function.update_self,
    Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
    Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide),
    Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc _ = (_ : ℂ) * F := by
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun c _ => ?_
        simp only [F]
        ring
    _ = (_ : ℂ) * F := congrArg (· * F) hc.symm
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun c _ => ?_
        simp only [F]
        ring

/-- **A loop slides along a strand of a block.** -/
theorem loopOp_blockWeight_slide (H : HasMoveIdentities r q (vertexFactor q r))
    (hK : vertexFactor q r ≠ 0) (x : Fin 4 → Fin 4 → Colour r) (i k : Fin 4) (j j' : Fin 3)
    (hj : i.succAbove j = k) (hj' : k.succAbove j' = i) (p : Colour r) :
    loopOp q j p (fun y => blockWeight q (Function.update x i (i.insertNth (x i i) y)))
        (cornerColours x i) =
      loopOp q j' p (fun y => blockWeight q (Function.update x k (k.insertNth (x k k) y)))
        (cornerColours x k) := by
  have hinj : ∀ (i : Fin 4) (j : Fin 3), Function.Injective
      ![i, i.succAbove j, i.succAbove (j + 1), i.succAbove (j + 2)] := by decide
  let π (i : Fin 4) (j : Fin 3) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective _ (hinj i j).bijective_of_finite
  have hend : ∀ (i : Fin 4) (j j' : Fin 3), (i.succAbove j).succAbove j' = i →
      (∀ a : Fin 4, ![i.succAbove j, (i.succAbove j).succAbove j',
          (i.succAbove j).succAbove (j' + 1), (i.succAbove j).succAbove (j' + 2)] a =
        ![i, i.succAbove j, i.succAbove (j + 1), i.succAbove (j + 2)] (Equiv.swap 0 1 a)) ∨
      ∀ a : Fin 4, ![i.succAbove j, (i.succAbove j).succAbove j',
          (i.succAbove j).succAbove (j' + 1), (i.succAbove j).succAbove (j' + 2)] a =
        ![i, i.succAbove j, i.succAbove (j + 1), i.succAbove (j + 2)]
          (Equiv.swap 0 1 (Equiv.swap 2 3 a)) := by
    decide
  rw [loopOp_eq_standardLoop (i := i) x j p (π i j) rfl rfl rfl rfl,
    loopOp_eq_standardLoop (i := k) x j' p (π k j') rfl rfl rfl rfl]
  subst hj
  rcases hend i j j' hj' with e | e
  · rw [← standardLoop_swap01 H hK p fun a b => x (π i j a) (π i j b)]
    exact congrArg _ (funext fun a => funext fun b => by
      simp only [π, Equiv.ofBijective_apply, e])
  · rw [← standardLoop_swap01 H hK p fun a b => x (π i j a) (π i j b),
      ← standardLoop_swap23 p fun a b =>
        x (π i j (Equiv.swap 0 1 a)) (π i j (Equiv.swap 0 1 b))]
    exact congrArg _ (funext fun a => funext fun b => by
      simp only [π, Equiv.ofBijective_apply, e])

/-- Two loops about neighbouring punctures next to the unit, with the weight of the triple. -/
private theorem tripleWeight_mul_loopOp_loopOp (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0) (j : Fin 3) (a c : Colour r)
    (y : Fin 3 → Colour r) :
    tripleWeight q y * loopOp q j a (loopOp q (j + 1) c (unitVec)) y =
      if y j = c ∧ y (j + 1) = a then
        colorWeight q (y (j + 2)).1 * triangleInv r q a.1 c.1 (y (j + 2)).1 else 0 := by
  have h12 : j + 1 ≠ j + 2 := by omega
  have h01 : j ≠ j + 1 := by omega
  have h02 : j ≠ j + 2 := by omega
  have hiff : ∀ b b' : Colour r,
      Function.update (Function.update y (j + 1) b) (j + 2) b' =
          Function.update (fun _ => c) (j + 1) zeroColour ↔
        y j = c ∧ b = zeroColour ∧ b' = c := by
    intro b b'
    obtain ⟨e0, e1, e2⟩ := update_update_apply y j b b'
    refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨g0, g1, g2⟩ => funext fun n => ?_⟩
    · have := congrFun h j; rw [e0] at this; simpa [h01] using this
    · have := congrFun h (j + 1); rw [e1] at this; simpa using this
    · have := congrFun h (j + 2); rw [e2] at this; simpa [h12.symm] using this
    · rcases (by omega : n = j ∨ n = j + 1 ∨ n = j + 2) with rfl | rfl | rfl
      · rw [e0, g0, Function.update_of_ne h01]
      · rw [e1, g1, Function.update_self]
      · rw [e2, g2, Function.update_of_ne h12.symm]
  have hzero : ∀ u v : Colour r, triangleInv r q u.1 0 v.1 =
      if u = v then (colorWeight q v.1)⁻¹ else 0 := fun u v => by
    rw [triangleInv_swap, triangleInv_zero hr hz]
    split_ifs with h
    · rw [h]
    · rfl
  rw [loopOp_unitVec hr hz]
  simp only [loopOp, Pi.single_apply, hiff, mul_ite, mul_one, mul_zero]
  by_cases hc : y j = c
  swap
  · simp [hc]
  simp only [hc, true_and, ite_and]
  rw [sum_eq_single zeroColour (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true, sum_ite_eq', mem_univ, zeroColour_val, hzero]
  by_cases ha : y (j + 1) = a
  swap
  · simp [ha]
  rw [tripleWeight_eq y j, hc, ha]
  simp only [if_true]
  have e : tetrahedronTerm r q c.1 a.1 (y (j + 2)).1 a.1 c.1 0 =
      tetrahedronTerm r q 0 a.1 a.1 (y (j + 2)).1 c.1 c.1 :=
    (tetrahedronTerm_swap12 ..).trans
      ((tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..))
  rw [e, show colorWeight q 0 = 1 by
    simp [colorWeight, Canon.qInt, Canon.qNat], triangleInv_swap c.1 a.1 (y (j + 2)).1,
    triangleInv_rotate (y (j + 2)).1 c.1 a.1, triangleInv_swap c.1 a.1 (y (j + 2)).1]
  have ht := triangleInv_mul_tetrahedronTerm_zero hr hz a c (y (j + 2))
  have hwa := colorWeight_ne_zero hr hz a
  have hwc := colorWeight_ne_zero hr hz c
  by_cases hh : triangleInv r q a.1 c.1 (y (j + 2)).1 = 0
  · simp [hh]
  rw [if_pos hh] at ht
  field_simp
  linear_combination colorWeight q (y (j + 2)).1 *
    (triangleInv r q a.1 c.1 (y (j + 2)).1 *
      tetrahedronTerm r q 0 a.1 a.1 (y (j + 2)).1 c.1 c.1 + 1) * ht

/-- One loop next to the unit, with the weight of the triple. -/
private theorem tripleWeight_mul_loopOp_unitVec (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0) (j : Fin 3) (p : Colour r)
    (y : Fin 3 → Colour r) :
    tripleWeight q y * loopOp q j p (unitVec) y =
      if y = Function.update (fun _ => p) j zeroColour then 1 else 0 := by
  rw [loopOp_unitVec hr hz, Pi.single_apply]
  split_ifs with h
  · subst h
    have h1 : j + 1 ≠ j := by omega
    have h2 : j + 2 ≠ j := by omega
    rw [tripleWeight_eq _ j, Function.update_self, Function.update_of_ne h1,
      Function.update_of_ne h2, zeroColour_val, triangleInv_zero hr hz, if_pos rfl,
      show colorWeight q 0 = 1 by simp [colorWeight, Canon.qInt, Canon.qNat]]
    have := colorWeight_ne_zero hr hz p
    field_simp
  · exact mul_zero _

/-- The collapsed cube. -/
private theorem colourRing_collapse (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0) (z : Fin 6 → Colour r)
    (h₁ : triangleInv r q (z 3).1 (z 2).1 (z 1).1 ≠ 0)
    (h₂ : triangleInv r q (z 3).1 (z 5).1 (z 4).1 ≠ 0) :
    colourRing q ![z 5, z 1, z 3, zeroColour] ![z 4, z 2, zeroColour, z 3]
        ![z 0, z 2, z 3, z 5] =
      tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 := by
  have hzero : ∀ u v : Colour r, triangleInv r q u.1 0 v.1 =
      if u = v then (colorWeight q v.1)⁻¹ else 0 := fun u v => by
    rw [triangleInv_swap, triangleInv_zero hr hz]
    split_ifs with h
    · rw [h]
    · rfl
  have hzero' : ∀ u v : Colour r, triangleInv r q u.1 v.1 0 =
      if u = v then (colorWeight q v.1)⁻¹ else 0 := fun u v => by
    rw [triangleInv_rotate u.1, triangleInv_rotate v.1, triangleInv_swap, hzero]
  rw [colourRing, IsMoveSystem.ringOctahedron, sum_eq_single (z 3)
    (fun d _ hd => by
      simp [Fin.prod_univ_four, hzero, hzero', hd])
    (by simp)]
  simp only [Fin.prod_univ_four, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zeroColour_val, hzero, hzero', if_true]
  have e0 : tetrahedronTerm r q (z 3).1 (z 5).1 (z 4).1 (z 0).1 (z 2).1 (z 1).1 =
      tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 :=
    tetrahedronTerm_swap01 ..
  have e1 : tetrahedronTerm r q (z 3).1 (z 1).1 (z 2).1 (z 2).1 0 (z 3).1 =
      tetrahedronTerm r q 0 (z 3).1 (z 3).1 (z 1).1 (z 2).1 (z 2).1 :=
    (tetrahedronTerm_swap01 ..).trans
      ((tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..))
  have e2 : tetrahedronTerm r q (z 3).1 (z 3).1 0 (z 3).1 (z 3).1 0 =
      tetrahedronTerm r q 0 (z 3).1 (z 3).1 0 (z 3).1 (z 3).1 :=
    (tetrahedronTerm_swap01 ..).trans (tetrahedronTerm_swap12 ..)
  have e3 : tetrahedronTerm r q (z 3).1 0 (z 3).1 (z 5).1 (z 4).1 (z 5).1 =
      tetrahedronTerm r q 0 (z 3).1 (z 3).1 (z 4).1 (z 5).1 (z 5).1 := tetrahedronTerm_swap12 ..
  rw [e0, e1, e2, e3]
  have t1 := triangleInv_mul_tetrahedronTerm_zero hr hz (z 3) (z 2) (z 1)
  have t2 := triangleInv_mul_tetrahedronTerm_zero hr hz (z 3) (z 3) zeroColour
  have t3 := triangleInv_mul_tetrahedronTerm_zero hr hz (z 3) (z 5) (z 4)
  have hw := colorWeight_ne_zero hr hz (z 3)
  simp only [zeroColour_val, hzero', if_true, ne_eq, inv_eq_zero, hw, not_false_eq_true] at t2
  rw [if_pos h₁] at t1
  rw [if_pos h₂] at t3
  rw [show triangleInv r q (z 3).1 (z 1).1 (z 2).1 = triangleInv r q (z 3).1 (z 2).1 (z 1).1 by
    rw [triangleInv_rotate (z 3).1, triangleInv_swap (z 1).1, ← triangleInv_rotate (z 3).1]]
  field_simp at t2 ⊢
  linear_combination (tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 *
      tetrahedronTerm r q 0 (z 3).1 (z 3).1 0 (z 3).1 (z 3).1 *
      (triangleInv r q (z 3).1 (z 2).1 (z 1).1 *
        tetrahedronTerm r q 0 (z 3).1 (z 3).1 (z 1).1 (z 2).1 (z 2).1)) * t3 +
    (tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 *
      tetrahedronTerm r q 0 (z 3).1 (z 3).1 0 (z 3).1 (z 3).1) * t1 +
    tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 * t2

/-- **The cube collapses** when one loop on each strand is put next to the unit. -/
theorem sum_loops_mul_blockWeight (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q (vertexFactor q r)) (hK : vertexFactor q r ≠ 0)
    (z : Fin 6 → Colour r) :
    ∑ T : Fin 4 → Fin 3 → Colour r,
      (∏ i, tripleWeight q (T i) * (![loopOp q 0 (z 0) (loopOp q 1 (z 1) (unitVec)),
        loopOp q 1 (z 5) (loopOp q 2 (z 4) (unitVec)), loopOp q 2 (z 3) (unitVec),
        loopOp q 0 (z 2) (unitVec)] i) (T i)) * blockWeight q (ofCorners T) =
      tetraSquare q fun m => z (m + 3) := by
  classical
  let e : Colour r × Colour r → Fin 4 → Fin 3 → Colour r := fun uv =>
    ![![z 1, z 0, uv.1], ![uv.2, z 4, z 5], ![z 3, z 3, zeroColour], ![zeroColour, z 2, z 2]]
  have he : Function.Injective e := fun a b h =>
    Prod.ext (congrFun (congrFun h 0) 2) (congrFun (congrFun h 1) 0)
  have h0 := tripleWeight_mul_loopOp_loopOp (q := q) hr hz 0 (z 0) (z 1)
  have h1 := tripleWeight_mul_loopOp_loopOp (q := q) hr hz 1 (z 5) (z 4)
  simp only [Fin.reduceAdd] at h0 h1
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0,
    h1, tripleWeight_mul_loopOp_unitVec hr hz]
  rw [← Fintype.sum_of_injective e he (fun uv =>
      colorWeight q uv.1.1 * triangleInv r q (z 0).1 (z 1).1 uv.1.1 *
        (colorWeight q uv.2.1 * triangleInv r q (z 5).1 (z 4).1 uv.2.1) *
        blockWeight q (ofCorners (e uv))) _ (fun T hT => ?_) (fun uv => ?_)]
  swap
  · by_cases c : (T 0 0 = z 1 ∧ T 0 1 = z 0) ∧ (T 1 1 = z 4 ∧ T 1 2 = z 5) ∧
        T 2 = Function.update (fun _ => z 3) 2 zeroColour ∧
        T 3 = Function.update (fun _ => z 2) 0 zeroColour
    · obtain ⟨⟨a0, a1⟩, ⟨b1, b2⟩, c2, c3⟩ := c
      refine absurd ⟨(T 0 2, T 1 0), funext fun i => funext fun n => ?_⟩ hT
      fin_cases i <;> fin_cases n <;>
        simp [e, a0, a1, b1, b2, c2, c3]
    · simp only [not_and_or] at c
      rcases c with (c | c) | (c | c) | c | c <;> simp [c]
  swap
  · have g2 : e uv 2 = Function.update (fun _ => z 3) 2 zeroColour := by
      funext n; fin_cases n <;> simp [e]
    have g3 : e uv 3 = Function.update (fun _ => z 2) 0 zeroColour := by
      funext n; fin_cases n <;> simp [e]
    rw [g2, g3]
    simp [e]
  -- the block with its corners named so that the diagonal runs from the strand `02` to `13`
  have hB : ∀ u v : Colour r, blockWeight q (ofCorners (e (u, v))) =
      colourRing q ![u, z 1, z 3, zeroColour] ![z 4, z 2, zeroColour, v]
          ![z 0, z 2, z 3, z 5] ^ 2 *
        (triangleInv r q (z 3).1 v.1 0 * triangleInv r q (z 0).1 (z 4).1 (z 2).1 *
          triangleInv r q (z 1).1 (z 3).1 (z 2).1 * triangleInv r q u.1 0 (z 5).1) := fun u v => by
    rw [← blockWeight_comp_perm _ (Equiv.swap (1 : Fin 4) 2), blockWeight_eq_ring H hK]
    rfl
  have hzero : ∀ u v : Colour r, triangleInv r q u.1 0 v.1 =
      if u = v then (colorWeight q v.1)⁻¹ else 0 := fun u v => by
    rw [triangleInv_swap, triangleInv_zero hr hz]
    split_ifs with h
    · rw [h]
    · rfl
  have hzero' : ∀ u v : Colour r, triangleInv r q u.1 v.1 0 =
      if v = u then (colorWeight q u.1)⁻¹ else 0 := fun u v => by
    rw [← triangleInv_rotate 0 u.1 v.1, triangleInv_zero hr hz]
    exact if_congr eq_comm rfl rfl
  simp only [hB, Fintype.sum_prod_type]
  rw [sum_eq_single (z 5) (fun u _ hu => sum_eq_zero fun v _ => by simp [hzero, hu]) (by simp),
    sum_eq_single (z 3) (fun v _ hv => by simp [hzero', hv]) (by simp)]
  simp only [hzero, hzero', if_true]
  rw [show tetraSquare q (fun m => z (m + 3)) =
      triangleInv r q (z 3).1 (z 4).1 (z 5).1 * triangleInv r q (z 2).1 (z 4).1 (z 0).1 *
        triangleInv r q (z 1).1 (z 5).1 (z 0).1 * triangleInv r q (z 3).1 (z 2).1 (z 1).1 *
        tetrahedronTerm r q (z 3).1 (z 4).1 (z 5).1 (z 0).1 (z 1).1 (z 2).1 ^ 2 from rfl]
  rw [triangleInv_swap (z 2).1 (z 4).1 (z 0).1, triangleInv_rotate (z 4).1 (z 2).1,
    triangleInv_rotate (z 1).1 (z 5).1, triangleInv_rotate (z 5).1 (z 0).1]
  by_cases g₁ : triangleInv r q (z 3).1 (z 2).1 (z 1).1 = 0
  · rw [show triangleInv r q (z 1).1 (z 3).1 (z 2).1 = 0 by rwa [triangleInv_rotate]]
    simp [g₁]
  by_cases g₂ : triangleInv r q (z 3).1 (z 5).1 (z 4).1 = 0
  · rw [show triangleInv r q (z 5).1 (z 4).1 (z 3).1 = 0 by rwa [← triangleInv_rotate],
      show triangleInv r q (z 3).1 (z 4).1 (z 5).1 = 0 by
        rwa [triangleInv_rotate, triangleInv_swap, ← triangleInv_rotate]]
    simp
  rw [colourRing_collapse hr hz z g₁ g₂]
  have w3 := colorWeight_ne_zero hr hz (z 3)
  have w5 := colorWeight_ne_zero hr hz (z 5)
  rw [triangleInv_rotate (z 2).1 (z 0).1 (z 4).1,
    triangleInv_rotate (z 1).1 (z 3).1 (z 2).1,
    show triangleInv r q (z 5).1 (z 4).1 (z 3).1 = triangleInv r q (z 3).1 (z 4).1 (z 5).1 by
      rw [triangleInv_rotate, triangleInv_swap, ← triangleInv_rotate, triangleInv_swap,
        triangleInv_rotate]]
  field_simp

end TuraevViro.ShadowLink

end
