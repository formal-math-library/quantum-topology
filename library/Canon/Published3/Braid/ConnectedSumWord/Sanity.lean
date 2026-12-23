import Canon.Lemmas.Braid.ClosedBraid.BlockCrossingSum
import Canon.Published3.Braid.ConnectedSumWord
import Canon.Published3.Braid.Shift

/-!
# Tests of the braid word of a connected sum

* The closure is a connected sum of the closures of the two words, when these are knots.
* The braid of the word is the product of the two braids, side by side, and of one crossing.
* The letter of the joining crossing stands at one place only; a word in which it stands at two
  places is not of this form.
* The granny knot and the square knot, from two trefoils.
-/

namespace Published3

namespace ConnectedSumWordSanity

open _root_.Braid
open scoped Manifold

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Property. If the closures are knots, that of the word is a connected sum of the closures of the
two given words. -/
theorem isConnectedSum_of_isClosure (w₁ : Braid.Word m) (w₂ : Braid.Word n) (b : Bool)
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsClosure (BraidGroup.mk m (FreeGroup.mk w₁)) K₁)
    (h₂ : IsClosure (BraidGroup.mk n (FreeGroup.mk w₂)) K₂)
    (h : IsClosure (BraidGroup.mk (m + n) (FreeGroup.mk (connectedSumWord w₁ w₂ b))) K) :
    Knot.IsConnectedSum K₁ K₂ K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact isConnectedSum_of_isClosure_blockCrossing w₁ w₂ b h₁ h₂ h

/-- Property. The braid is the product of the first braid on the first strands, of the second braid
on the last strands and of one crossing or its inverse. -/
theorem mk_connectedSumWord (w₁ : Braid.Word m) (w₂ : Braid.Word n) (b : Bool) :
    BraidGroup.mk (m + n) (FreeGroup.mk (connectedSumWord w₁ w₂ b)) =
      Braid.shift 0 (by omega) (BraidGroup.mk m (FreeGroup.mk w₁)) *
        Braid.shift m le_rfl (BraidGroup.mk n (FreeGroup.mk w₂)) *
        BraidGroup.σ ⟨m - 1, by have := NeZero.ne m; have := NeZero.ne n; omega⟩ ^
          (if b then 1 else -1 : ℤ) := by
  have hs {p q k : ℕ} (h : k + p ≤ q) (w : Braid.Word p) :
      BraidGroup.mk q (FreeGroup.mk (shiftWord k h w)) =
        Braid.shift k h (BraidGroup.mk p (FreeGroup.mk w)) := by
    rw [Braid.shift, BraidGroup.shiftHom, BraidGroup.lift_mk, FreeGroup.lift_mk,
      BraidGroup.mk_eq_lift, FreeGroup.lift_mk, shiftWord, List.map_map]
    rfl
  rw [connectedSumWord, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hs, hs]
  congr 1
  rw [BraidGroup.mk_eq_lift, FreeGroup.lift_mk]
  cases b <;> simp

/-- Property. The joining crossing is the only one between the two groups of strands. -/
theorem countP_connectedSumWord (w₁ : Braid.Word m) (w₂ : Braid.Word n) (b : Bool) :
    (connectedSumWord w₁ w₂ b).countP (fun a => a.1.val = m - 1) = 1 := by
  have hm := NeZero.ne m
  have h₁ : (shiftWord (n := m + n) 0 (by omega) w₁).countP (fun a => a.1.val = m - 1) = 0 := by
    simp only [shiftWord, List.countP_map, List.countP_eq_zero, Function.comp_apply,
      decide_eq_true_eq]
    intro a _
    omega
  have h₂ : (shiftWord (n := m + n) m le_rfl w₂).countP (fun a => a.1.val = m - 1) = 0 := by
    simp only [shiftWord, List.countP_map, List.countP_eq_zero, Function.comp_apply,
      decide_eq_true_eq]
    intro a _
    omega
  simp [connectedSumWord, h₁, h₂]

/-- Value. Two trefoils with the same sign give the granny knot. -/
theorem connectedSumWord_granny :
    connectedSumWord (m := 2) (n := 2) (List.replicate 3 (0, true)) (List.replicate 3 (0, true)) true =
      [(0, true), (0, true), (0, true), (2, true), (2, true), (2, true), (1, true)] :=
  rfl

/-- Value. Two trefoils with opposite signs give the square knot, here with a negative crossing
between them. -/
theorem connectedSumWord_square :
    connectedSumWord (m := 2) (n := 2) (List.replicate 3 (0, true)) (List.replicate 3 (0, false))
        false =
      [(0, true), (0, true), (0, true), (2, false), (2, false), (2, false), (1, false)] :=
  rfl

/-- Non-example. The word `σ₁ σ₁` of the Hopf link does not join two groups of strands by one
crossing. -/
theorem connectedSumWord_ne (w₁ : Braid.Word 1) (w₂ : Braid.Word 1) (b : Bool) :
    connectedSumWord w₁ w₂ b ≠ [(0, true), (0, true)] := fun h => by
  have := countP_connectedSumWord w₁ w₂ b
  rw [h] at this
  exact absurd this (by decide)

end ConnectedSumWordSanity

end Published3
