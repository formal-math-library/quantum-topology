/-
The pushes and the turn among the words that fix the first and the third curve.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Lantern
import Canon.Surface.Wajnryb.Proofs.Push.PairSet
import Canon.Surface.Wajnryb.Proofs.Push.PushWord

/-!
# The pushes of the pair

All pushes along the chain except the second lie among the words fixing the first and the third
curve, and so does the conjugate of the first by the second. So does a conjugate of the turn of
the first curve by a word that keeps it.

## Main definitions

* `Surface.Wajnryb.tailWord`: the product down the chain from the third curve.

## Main statements

* `Surface.Wajnryb.Relations.pushWord_mem_pairGroup`,
  `Surface.Wajnryb.Relations.pushWord_conj_mem_pairGroup`
* `Surface.Wajnryb.tailWord_conj_flipWord_mem_pairGroup`
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}

private theorem braid_push :
    let a : BraidGroup 4 := BraidGroup.σ 0
    let b : BraidGroup 4 := BraidGroup.σ 1
    let c : BraidGroup 4 := BraidGroup.σ 2
    a * b * (a * c⁻¹) * (a * b)⁻¹ * (a * c⁻¹) * (a * b * (a * c⁻¹) * (a * b)⁻¹)⁻¹ =
      b * a * a * b * (a * c⁻¹)⁻¹ * (b * a * a * b)⁻¹ := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

variable (g x) in
/-- The product down the chain from the third curve. -/
def tailWord : G := ((List.range' 3 (2 * g - 2)).map x).reverse.prod

/-- The product down the tail keeps the first curve. -/
theorem tailWord_mem_keepGroup : tailWord g x ∈ keepGroup g x :=
  _root_.list_prod_mem fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    exact mem_keepGroup h1 (by omega)

/-- The turn carried along the tail fixes both curves. -/
theorem tailWord_conj_flipWord_mem_pairGroup (hg : 3 ≤ g) :
    tailWord g x * flipWord x * (tailWord g x)⁻¹ ∈ pairGroup g x := by
  set Q := (List.range' 5 (2 * g - 4)).map x with hQ
  have hP : (List.range' 3 (2 * g - 2)).map x = x 3 :: x 4 :: Q := by
    rw [show 2 * g - 2 = 2 * g - 4 + 1 + 1 by omega, List.range'_succ, List.range'_succ]
    rfl
  have hJ := downWord_mul_upWord_eq (x := x) (show 2 ≤ g by omega)
  have hmem : ∀ z ∈ Q, z ∈ pairGroup g x := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    exact Subgroup.subset_closure (.inl (.inr ⟨i, ⟨h1, by omega⟩, rfl⟩))
  have e : tailWord g x * flipWord x * (tailWord g x)⁻¹ = downWord g x * upWord g x *
      (Q.reverse.prod * flipWord (cutFamily x) * Q.prod)⁻¹ := by
    rw [hJ, tailWord, hP]
    simp [flipWord, cutFamily, mul_assoc]
  rw [e]
  refine mul_mem (Subgroup.subset_closure (by simp [pairSet])) (inv_mem ?_)
  exact mul_mem (mul_mem (_root_.list_prod_mem fun z hz => hmem z (List.mem_reverse.1 hz))
    (Subgroup.subset_closure (by simp [pairSet]))) (_root_.list_prod_mem hmem)

namespace Relations

variable (R : Relations g x)
include R

/-- The third push, along `c 5`, is a quotient of twists about curves missing the pair. -/
theorem pushWord_two : pushWord x 2 = x 5 * (lanternWord x 1)⁻¹ := by
  obtain ⟨-, h5, -⟩ := R.skipMover_moves
  have h3 : skipMover x * x 3 * (skipMover x)⁻¹ = x 5 := by rw [← h5]; group
  calc pushWord x 2 = skipMover x * x 3 * (skipMover x)⁻¹ *
        (skipMover x * x 0 * (skipMover x)⁻¹)⁻¹ := by
        simp only [pushWord, skipMover]; group
    _ = _ := by rw [h3]; rfl

/-- The pushes other than the second fix both curves. -/
theorem pushWord_mem_pairGroup {k : ℕ} (hk : k ≠ 1) (hkg : k + 2 ≤ 2 * g - 1) :
    pushWord x k ∈ pairGroup g x := by
  have := R.three_le
  have hs : ∀ {z : G}, z ∈ pairSet g x → z ∈ pairGroup g x := fun h => Subgroup.subset_closure h
  induction k with
  | zero => exact mul_mem (hs (by simp [pairSet])) (inv_mem (hs (by simp [pairSet])))
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      rw [R.pushWord_two]
      exact mul_mem (hs (.inl (.inr ⟨5, ⟨le_rfl, by omega⟩, rfl⟩)))
        (inv_mem (hs (by simp [pairSet])))
    · have h1 : x (k + 3) * x (k + 4) ∈ pairGroup g x :=
        mul_mem (hs (.inl (.inr ⟨_, ⟨by omega, by omega⟩, rfl⟩)))
          (hs (.inl (.inr ⟨_, ⟨by omega, by omega⟩, rfl⟩)))
      exact mul_mem (mul_mem h1 (ih (by omega) (by omega))) (inv_mem h1)

/-- The first push conjugated by the second fixes both curves. -/
theorem pushWord_conj_mem_pairGroup :
    pushWord x 1 * pushWord x 0 * (pushWord x 1)⁻¹ ∈ pairGroup g x := by
  have := R.three_le
  have h0 : Commute (x 3) (x 0) := (R.comm_zero 3 (by omega) (by omega) (by omega)).symm
  let f := BraidGroup.lift (n := 4) (fun i : Fin 3 => ![x 3, x 4, x 0] i)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢; exact h0.eq)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢
      · exact R.braid 3 (by omega) (by omega)
      · exact R.braid_zero.symm)
  have hf : ∀ i : Fin 3, f (BraidGroup.σ i) = ![x 3, x 4, x 0] i := fun i =>
    BraidGroup.lift_σ (n := 4) _ _ _ i
  have e := congrArg f braid_push
  simp only [map_mul, map_inv, hf] at e
  have hF : flipWord (cutFamily x) ∈ pairGroup g x := Subgroup.subset_closure (by simp [pairSet])
  have h : pushWord x 1 * pushWord x 0 * (pushWord x 1)⁻¹ =
      flipWord (cutFamily x) * (pushWord x 0)⁻¹ * (flipWord (cutFamily x))⁻¹ := by
    simpa [pushWord, flipWord, cutFamily] using e
  rw [h]
  exact mul_mem (mul_mem hF (inv_mem (R.pushWord_mem_pairGroup (by omega) (by omega))))
    (inv_mem hF)

end Relations

end Surface.Wajnryb
