/-
The swap against the elements fixing two curves.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Edge
import Canon.Surface.Wajnryb.Proofs.Push.CutFamily
import Canon.Surface.Wajnryb.Proofs.Push.PairSet
import Canon.Surface.Wajnryb.Proofs.Push.Swap

/-!
# The elements fixing the first and the third curve

Besides the twists of `Surface.Wajnryb.Relations.twistSet_subset` the following lie in the group of
the pair: the turn `x₄ x₃² x₄` of the third curve, the product down and up the chain, and the
images of the two auxiliary circles under the shift by two along the chain.

## Main statements

* `Surface.Wajnryb.Relations.pairGroup_le_swapGroup`, `Surface.Wajnryb.Relations.swapWord_conj_mem`
* `Surface.Wajnryb.Relations.turnThird_mem_swapGroup`
* `Surface.Wajnryb.Relations.downWord_mul_upWord_mem_swapGroup`
* `Surface.Wajnryb.Relations.otherShift_mem_swapGroup`,
  `Surface.Wajnryb.Relations.lanternShift_mem_swapGroup`
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}

private theorem braid_turnThird :
    let S : Fin 4 → BraidGroup 5 := fun i => BraidGroup.σ i
    let q := S 0 * S 1 * S 2 * S 0 * S 1 * S 0
    S 3 * S 2 * S 2 * S 3 * q =
      q * (S 3 * S 2 * (S 1 * S 0 * S 0 * S 1) * (S 2)⁻¹ * (S 3)⁻¹) := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

namespace Relations

variable (R : Relations g x)
include R

/-- The turn of the third curve lies in the group of the pair. -/
theorem turnThird_mem_swapGroup : x 4 * x 3 * x 3 * x 4 ∈ swapGroup g x := by
  have := R.three_le
  have h3 : x 3 ∈ curveGroup g x := keepGroup_le_curveGroup (mem_keepGroup le_rfl (by omega))
  have h4 : x 4 ∈ curveGroup g x := keepGroup_le_curveGroup (mem_keepGroup (by omega) (by omega))
  set φ := R.chainHom 0 4 (by omega)
  have hφ : ∀ i : Fin 4, φ (BraidGroup.σ i) = x (i.val + 1) := fun i =>
    (R.chainHom_σ 0 4 (by omega) i).trans (by rw [Nat.zero_add, add_comm])
  have e := congrArg φ braid_turnThird
  simp only [map_mul, map_inv, hφ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Nat.reduceAdd] at e
  refine mem_swapGroup.2 ⟨mul_mem (mul_mem (mul_mem h4 h3) h3) h4, ?_⟩
  rw [mul_assoc, swapWord, e, inv_mul_cancel_left]
  exact mul_mem (mul_mem (mul_mem (mul_mem h4 h3) flipWord_mem_curveGroup) (inv_mem h3))
    (inv_mem h4)

omit R in
/-- An element of the pair conjugated by an element of the pair is one. -/
theorem conj_mem_swapGroup {a b : G} (ha : a ∈ swapGroup g x) (hb : b ∈ swapGroup g x) :
    a * b * a⁻¹ ∈ swapGroup g x :=
  mul_mem (mul_mem ha hb) (inv_mem ha)

/-- The product down and up the chain lies in the group of the pair. -/
theorem downWord_mul_upWord_mem_swapGroup :
    downWord g x * upWord g x ∈ swapGroup g x := by
  have := R.three_le
  have hmem : downWord g x * upWord g x ∈ curveGroup g x :=
    pairGroup_le_curveGroup R.three_le (Subgroup.subset_closure (by simp [pairSet]))
  have hc : ∀ i, 1 ≤ i → i ≤ 3 → Commute (downWord g x * upWord g x) (x i) := fun i hi hi' =>
    R.commute_downWord_mul_upWord hi (by omega)
  have hq : Commute (downWord g x * upWord g x) (swapWord x) :=
    (((((hc 1 le_rfl (by omega)).mul_right (hc 2 (by omega) (by omega))).mul_right
      (hc 3 (by omega) le_rfl)).mul_right (hc 1 le_rfl (by omega))).mul_right
      (hc 2 (by omega) (by omega))).mul_right (hc 1 le_rfl (by omega))
  refine mem_swapGroup.2 ⟨hmem, ?_⟩
  rw [mul_assoc, hq.eq, inv_mul_cancel_left]
  exact hmem

/-- The image of the other circle under the shift lies in the group of the pair. -/
theorem otherShift_mem_swapGroup :
    x 6 * x 5 * x 4 * x 3 * x 3 * x 4 * x 5 * x 6 * lanternWord x 0 *
        (x 6 * x 5 * x 4 * x 3 * x 3 * x 4 * x 5 * x 6)⁻¹ ∈ swapGroup g x := by
  have := R.three_le
  have h5 : x 5 ∈ swapGroup g x :=
    R.twistSet_subset (Or.inr ⟨5, ⟨le_rfl, by omega⟩, rfl⟩)
  have h6 : x 6 ∈ swapGroup g x :=
    R.twistSet_subset (Or.inr ⟨6, ⟨by omega, by omega⟩, rfl⟩)
  have he : lanternWord x 0 ∈ swapGroup g x := R.twistSet_subset (by simp)
  have hJ : x 6 * x 5 * x 4 * x 3 * x 3 * x 4 * x 5 * x 6 ∈ swapGroup g x := by
    rw [show x 6 * x 5 * x 4 * x 3 * x 3 * x 4 * x 5 * x 6 =
      x 6 * x 5 * (x 4 * x 3 * x 3 * x 4) * x 5 * x 6 by simp only [mul_assoc]]
    exact mul_mem (mul_mem (mul_mem (mul_mem h6 h5) R.turnThird_mem_swapGroup) h5) h6
  exact conj_mem_swapGroup hJ he

/-- The image of the twist round `c 3`, `c 5` under the shift lies in the group of the pair. -/
theorem lanternShift_mem_swapGroup (hg : 4 ≤ g) :
    x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6) * lanternWord x 0 *
        (x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6))⁻¹ ∈ swapGroup g x := by
  set U := upWord g x with hUdef
  set E := x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6) * lanternWord x 0 *
    (x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6))⁻¹ with hEdef
  have hk : ∀ i, 3 ≤ i → i ≤ 7 → x i ∈ curveGroup g x := fun i hi hi' =>
    keepGroup_le_curveGroup (mem_keepGroup hi (by omega))
  have hmem : E ∈ curveGroup g x := by
    have hv : x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6) ∈ curveGroup g x :=
      mul_mem (mul_mem (mul_mem (mul_mem (hk 4 (by omega) (by omega)) (hk 5 (by omega) (by omega)))
        (hk 3 le_rfl (by omega))) (hk 4 (by omega) (by omega)))
        (mul_mem (mul_mem (mul_mem (hk 6 (by omega) (by omega)) (hk 7 (by omega) le_rfl))
          (hk 5 (by omega) (by omega))) (hk 6 (by omega) (by omega)))
    exact mul_mem (mul_mem hv (keepGroup_le_curveGroup lanternWord_zero_mem_keepGroup))
      (inv_mem hv)
  have hU : ∀ i, 1 ≤ i → i + 2 ≤ 2 * g → U * U * x i * (U * U)⁻¹ = x (i + 2) := fun i hi hi' => by
    rw [show U * U * x i * (U * U)⁻¹ = U * (U * x i * U⁻¹) * U⁻¹ by group,
      R.upWord_conj hi (by omega), R.upWord_conj (by omega) hi']
  have hlast : U * U * x (2 * g) * (U * U)⁻¹ = x 1 := by
    rw [hUdef, upWord, R.prod_range_sq_mul (by omega) le_rfl, mul_inv_cancel_right]
  have hE : E = U * U * (U * U) * x 0 * (U * U * (U * U))⁻¹ := by
    have h : U * U * shiftMover x * (U * U)⁻¹ =
        x 4 * x 5 * x 3 * x 4 * (x 6 * x 7 * x 5 * x 6) := by
      calc _ = U * U * x 2 * (U * U)⁻¹ * (U * U * x 3 * (U * U)⁻¹) * (U * U * x 1 * (U * U)⁻¹) *
            (U * U * x 2 * (U * U)⁻¹) * (U * U * x 4 * (U * U)⁻¹ * (U * U * x 5 * (U * U)⁻¹) *
            (U * U * x 3 * (U * U)⁻¹) * (U * U * x 4 * (U * U)⁻¹)) := by
            simp only [shiftMover, skipMover]; group
        _ = _ := by
          rw [hU 1 le_rfl (by omega), hU 2 (by omega) (by omega), hU 3 (by omega) (by omega),
            hU 4 (by omega) (by omega), hU 5 (by omega) (by omega)]
    have h0 : U * U * x 0 * (U * U)⁻¹ = lanternWord x 0 := by
      simpa [shiftHom, cutFamily, hUdef, mul_assoc] using R.shiftHom_apply (i := 0) (Nat.zero_le _)
    rw [hEdef, ← h, ← h0]
    rw [show lanternWord x 0 = shiftMover x * x 0 * (shiftMover x)⁻¹ from rfl] at *
    calc _ = U * U * (shiftMover x * x 0 * (shiftMover x)⁻¹) * (U * U)⁻¹ := by
          rw [show U * U * shiftMover x * (U * U)⁻¹ * (U * U * x 0 * (U * U)⁻¹) *
            (U * U * shiftMover x * (U * U)⁻¹)⁻¹ = U * U * (shiftMover x * x 0 *
              (shiftMover x)⁻¹) * (U * U)⁻¹ by group]
      _ = U * U * (U * U * x 0 * (U * U)⁻¹) * (U * U)⁻¹ := by
        rw [h0]
      _ = _ := by group
  have hc : ∀ i, i = 2 * g ∨ i = 2 * g - 2 ∨ i = 2 * g - 1 →
      Commute (U * U * (U * U) * x i * (U * U * (U * U))⁻¹) E := fun i hi => by
    rw [hE]
    exact (Commute.conj_iff _).2 (R.comm_zero i (by omega) (by omega) (by omega)).symm
  have h1 : Commute (x 1) E := by
    have h := hc (2 * g - 2) (by omega)
    rwa [show U * U * (U * U) * x (2 * g - 2) * (U * U * (U * U))⁻¹ =
      U * U * (U * U * x (2 * g - 2) * (U * U)⁻¹) * (U * U)⁻¹ by group,
      hU (2 * g - 2) (by omega) (by omega), show 2 * g - 2 + 2 = 2 * g by omega, hlast] at h
  have h3 : Commute (x 3) E := by
    have h := hc (2 * g) (by omega)
    rwa [show U * U * (U * U) * x (2 * g) * (U * U * (U * U))⁻¹ =
      U * U * (U * U * x (2 * g) * (U * U)⁻¹) * (U * U)⁻¹ by group, hlast,
      hU 1 le_rfl (by omega)] at h
  have h2 : Commute (x 2) E := by
    have h := hc (2 * g - 1) (by omega)
    rwa [show U * U * (U * U) * x (2 * g - 1) * (U * U * (U * U))⁻¹ =
      U * (U * U * (U * x (2 * g - 1) * U⁻¹) * (U * U)⁻¹) * U⁻¹ by group,
      R.upWord_conj (i := 2 * g - 1) (by omega) (by omega),
      show 2 * g - 1 + 1 = 2 * g by omega, hlast, R.upWord_conj le_rfl (by omega)] at h
  have hq : Commute (swapWord x) E :=
    ((((h1.mul_left h2).mul_left h3).mul_left h1).mul_left h2).mul_left h1
  refine mem_swapGroup.2 ⟨hmem, ?_⟩
  rw [mul_assoc, ← hq.eq, inv_mul_cancel_left]
  exact hmem

/-- The words fixing the first and the third curve stay in the group of the first pulled back by
the swap. -/
theorem pairGroup_le_swapGroup : pairGroup g x ≤ swapGroup g x := by
  have hsub := fun u h => R.twistSet_subset (u := u) h
  rw [pairGroup, Subgroup.closure_le]
  rintro z ((hz | ⟨i, hi, rfl⟩) | ⟨h4, rfl⟩)
  · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · simpa [otherWord, otherMover, cutFamily] using R.otherShift_mem_swapGroup
    · simpa [flipWord, cutFamily] using R.turnThird_mem_swapGroup
    · exact R.downWord_mul_upWord_mem_swapGroup
  · exact hsub _ (Or.inr ⟨i, hi, rfl⟩)
  · simpa [lanternWord, shiftMover, skipMover, cutFamily, mul_assoc] using
      R.lanternShift_mem_swapGroup h4

/-- Pulled back by the swap, an element fixing the first and the third curve fixes the first. -/
theorem swapWord_conj_mem {u : G} (hu : u ∈ pairGroup g x) :
    (swapWord x)⁻¹ * u * swapWord x ∈ curveGroup g x :=
  (mem_swapGroup.1 (R.pairGroup_le_swapGroup hu)).2

end Relations

end Surface.Wajnryb
