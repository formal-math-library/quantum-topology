/-
Braids of the chain and the circles round the first three curves, in a group with Wajnryb's
relations.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Braids of the chain and the two circles

A stretch of the chain gives a homomorphism of a braid group, which turns every identity of
braids into one of the twists. The first use is to the two boundary circles of the first three
curves: their product is the full twist of three members, so they commute, the other circle
commutes with the members that the extra generator commutes with, and the mover exchanges them.

## Main definitions

* `Surface.Wajnryb.Relations.chainHom`: the braid homomorphism of a stretch of the chain.

## Main statements

* `Surface.Wajnryb.Relations.commute_otherWord`
* `Surface.Wajnryb.Relations.otherMover_conj_otherWord`
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

/-- Commutation with a conjugate, read before conjugating. -/
theorem commute_conj_of {a b y : G} (h : Commute (b⁻¹ * a * b) y) :
    Commute a (b * y * b⁻¹) := by
  have := h.map (MulAut.conj b).toMonoidHom
  simpa [mul_assoc] using this

private theorem braid_chain_comm :
    let W := ((BraidGroup.σ 0 : BraidGroup 5) * BraidGroup.σ 1 * BraidGroup.σ 2) ^ 4
    let J := (BraidGroup.σ 3 : BraidGroup 5) * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 *
      BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 3
    W * BraidGroup.σ 0 = BraidGroup.σ 0 * W ∧ W * BraidGroup.σ 1 = BraidGroup.σ 1 * W ∧
      W * BraidGroup.σ 2 = BraidGroup.σ 2 * W ∧ W * J = J * W := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

namespace Relations

variable {g : ℕ} (R : Relations g x)
include R

/-- The braid homomorphism of the members `m + 1, …, m + n` of the chain. -/
def chainHom (m n : ℕ) (h : m + n ≤ 2 * g) : BraidGroup (n + 1) →* G :=
  BraidGroup.lift (fun i => x (m + 1 + i.val))
    (fun i j hij => (R.comm _ _ (by omega) (by omega) (by have := j.isLt; omega)).eq)
    (fun i j hij => by
      show x (m + 1 + i.val) * x (m + 1 + j.val) * x (m + 1 + i.val) = _
      rw [← hij]
      exact R.braid (m + 1 + i.val) (by omega) (by have := j.isLt; omega))

/-- The braid homomorphism sends the generators to the members. -/
theorem chainHom_σ (m n : ℕ) (h : m + n ≤ 2 * g) (i : Fin (n + 1 - 1)) :
    R.chainHom m n h (BraidGroup.σ i) = x (m + 1 + i.val) :=
  BraidGroup.lift_σ (n := n + 1) _ _ _ i

/-- The full twist of the first three members commutes with them and with the other mover. -/
theorem commute_chain :
    (∀ i, 1 ≤ i → i ≤ 3 → Commute ((x 1 * x 2 * x 3) ^ 4) (x i)) ∧
      Commute ((x 1 * x 2 * x 3) ^ 4) (otherMover x) := by
  have := R.three_le
  obtain ⟨h0, h1, h2, h3⟩ := braid_chain_comm
  set f := R.chainHom 0 4 (by omega) with hf
  have e0 := congrArg f h0
  have e1 := congrArg f h1
  have e2 := congrArg f h2
  have e3 := congrArg f h3
  simp [hf, map_mul, map_pow, chainHom_σ] at e0 e1 e2 e3
  refine ⟨fun i hi hi' => ?_, by simpa [otherMover, Commute, SemiconjBy] using e3⟩
  interval_cases i
  exacts [by simpa [Commute, SemiconjBy] using e0, by simpa [Commute, SemiconjBy] using e1,
    by simpa [Commute, SemiconjBy] using e2]

/-- The other circle as a quotient of the full twist of three members. -/
theorem otherWord_eq : otherWord x = (x 0)⁻¹ * (x 1 * x 2 * x 3) ^ 4 := by
  rw [R.chain, inv_mul_cancel_left]

/-- The circle `c 0` commutes with the full twist of the first three members. -/
theorem commute_zero_chain : Commute (x 0) ((x 1 * x 2 * x 3) ^ 4) := by
  have := R.three_le
  exact (((R.comm_zero 1 le_rfl (by omega) (by omega)).mul_right
    (R.comm_zero 2 (by omega) (by omega) (by omega))).mul_right
    (R.comm_zero 3 (by omega) (by omega) (by omega))).pow_right 4

/-- The two circles commute. -/
theorem commute_zero_otherWord : Commute (x 0) (otherWord x) := by
  rw [R.otherWord_eq]
  exact ((Commute.refl _).inv_right).mul_right R.commute_zero_chain

/-- The other circle commutes with the members of the chain other than the fourth. -/
theorem commute_otherWord {i : ℕ} (hi : 1 ≤ i) (hi4 : i ≠ 4) (hig : i ≤ 2 * g) :
    Commute (otherWord x) (x i) := by
  rw [R.otherWord_eq]
  refine (R.comm_zero i hi hi4 hig).inv_left.mul_left ?_
  rcases Nat.lt_or_ge i 4 with h | h
  · exact R.commute_chain.1 i hi (by omega)
  · exact (((R.comm 1 i le_rfl (by omega) hig).mul_left
      (R.comm 2 i (by omega) (by omega) hig)).mul_left
      (R.comm 3 i (by omega) (by omega) hig)).pow_left 4

/-- The mover exchanges the two circles. -/
theorem otherMover_conj_otherWord :
    otherMover x * otherWord x * (otherMover x)⁻¹ = x 0 := by
  have h : otherMover x * (x 1 * x 2 * x 3) ^ 4 * (otherMover x)⁻¹ =
      (x 1 * x 2 * x 3) ^ 4 := by
    rw [← R.commute_chain.2.eq, mul_inv_cancel_right]
  have h' : otherMover x * (x 0)⁻¹ * (otherMover x)⁻¹ = (otherWord x)⁻¹ := by
    rw [otherWord]; group
  calc otherMover x * otherWord x * (otherMover x)⁻¹
      = otherMover x * (x 0)⁻¹ * (otherMover x)⁻¹ *
          (otherMover x * (x 1 * x 2 * x 3) ^ 4 * (otherMover x)⁻¹) := by
        rw [R.otherWord_eq]; group
    _ = (otherWord x)⁻¹ * (x 0 * otherWord x) := by rw [h, h', R.chain]
    _ = x 0 := by rw [R.commute_zero_otherWord.eq, inv_mul_cancel_left]

end Relations

end Surface.Wajnryb
