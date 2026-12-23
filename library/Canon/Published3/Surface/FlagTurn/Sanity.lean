import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.Surface.FlagSurface
import Canon.Published3.Surface.FlagTurn

/-!
# Tests of the rotation about the vertices
-/

namespace Published3.FlagSurface

open Equiv.Perm

variable {Φ : Type*} (S : FlagSurface Φ)

/-- The rotation keeps the vertex. -/
theorem cellOf_turn (x : Φ) : S.cellOf 0 (S.turn x) = S.cellOf 0 x :=
  (cellOf_switch (by decide) _).trans (cellOf_switch (by decide) _)

/-- Seen from the other edge of the same corner the rotation runs backwards. -/
theorem turn_switch_turn (x : Φ) : S.turn (S.switch 1 (S.turn x)) = S.switch 1 x := by
  simp [turn, S.switch_switch]

/-- On the surface of a combinatorial map, whose flags are its darts seen from the left or from the
right, the rotation is that of the map. -/
theorem turn_eq_rot {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    {S : FlagSurface (D × Bool)} (h1 : ∀ d, S.switch 1 (d, true) = (M.rot d, false))
    (h2 : ∀ d, S.switch 2 (d, true) = (d, false)) (d : D) : S.turn (d, true) = (M.rot d, true) := by
  rw [turn, mul_apply, h1, ← h2, S.switch_switch]

/-- The flags at a vertex are those into which the rotation takes one of them and the other flag at
the same corner. -/
theorem cellOf_zero_eq_iff (x y : Φ) : S.cellOf 0 x = S.cellOf 0 y ↔
    S.turn.SameCycle x y ∨ S.turn.SameCycle x (S.switch 1 y) := by
  have hs : ∀ {x y}, S.turn.SameCycle x y → S.turn.SameCycle (S.switch 1 x) (S.switch 1 y) := by
    have key : S.turn⁻¹ = S.switch 1 * S.turn * (S.switch 1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul]
      ext x
      simp [turn, S.switch_switch]
    intro x y h
    rw [← sameCycle_inv, key, sameCycle_conj]
    simpa using h
  constructor
  · intro h
    replace h := cellOf_eq_iff.1 h
    induction h with
    | rel a b h =>
      obtain ⟨j, hj, rfl⟩ := h
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · exact .inr (by rw [S.switch_switch])
      · refine .inr (SameCycle.symm ⟨1, ?_⟩)
        simp [turn, S.switch_switch]
    | refl a => exact .inl (.refl _ _)
    | symm a b _ ih =>
      refine ih.imp SameCycle.symm fun h => ?_
      simpa [S.switch_switch] using (hs h).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with h | h <;> rcases ih' with h' | h'
      · exact .inl (h.trans h')
      · exact .inr (h.trans h')
      · exact .inr (h.trans (hs h'))
      · refine .inl (h.trans ?_)
        simpa [S.switch_switch] using hs h'
  · have key : ∀ {x y}, S.turn.SameCycle x y → S.cellOf 0 x = S.cellOf 0 y := by
      rintro x _ ⟨i, rfl⟩
      induction i with
      | zero => rfl
      | succ i ih => rw [add_comm, zpow_add, mul_apply, zpow_one, cellOf_turn, ← ih]
      | pred i ih =>
        rw [ih, ← cellOf_turn S ((S.turn ^ (-(i : ℤ) - 1)) x), ← mul_apply, ← zpow_one_add]
        congr 2
        simp
    rintro (h | h)
    · exact key h
    · exact (key h).trans (cellOf_switch (by decide) y)

end Published3.FlagSurface
