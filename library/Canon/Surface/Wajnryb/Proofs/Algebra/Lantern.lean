/-
The twists of the lantern among the twists along the chain.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.HoleMoves

/-!
# The curves of the lantern

In a group with Wajnryb's relations the words of the twists round the holes `c 1, c 5`, round
`c 3, c 5` and round all three commute and braid with the members of the chain as their curves
meet them. All but two facts follow from braid relations; that the twist round three holes
commutes with `x 1`, `x 3` and `x 5` is the lantern relation.

## Main statements

* `Surface.Wajnryb.Relations.commute_skip`, `Surface.Wajnryb.Relations.braid_skip`: round
  `c 1, c 5`.
* `Surface.Wajnryb.Relations.commute_shift`, `Surface.Wajnryb.Relations.braid_shift`: round
  `c 3, c 5`.
* `Surface.Wajnryb.Relations.commute_widen`: round `c 1, c 3, c 5`.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

/-- A braiding with a conjugate, read before conjugating. -/
theorem braid_conj_of {a b y : G}
    (h : b⁻¹ * a * b * y * (b⁻¹ * a * b) = y * (b⁻¹ * a * b) * y) :
    a * (b * y * b⁻¹) * a = b * y * b⁻¹ * a * (b * y * b⁻¹) := by
  have h' := braid_conj h b
  rwa [show b * (b⁻¹ * a * b) * b⁻¹ = a by group] at h'

/-- An element braiding with `y` still does so conjugated by what commutes with `y`. -/
theorem braid_conj_left {a c y : G} (hc : Commute c y) (h : a * y * a = y * a * y) :
    c * a * c⁻¹ * y * (c * a * c⁻¹) = y * (c * a * c⁻¹) * y := by
  have h' := braid_conj h c
  rwa [show c * y * c⁻¹ = y by rw [hc.eq, mul_inv_cancel_right]] at h'

private theorem braid_skip_moves :
    let S : Fin 6 → BraidGroup 7 := fun i => BraidGroup.σ i
    let u := S 3 * S 4 * S 2 * S 3
    S 2 * u = u * S 4 ∧ S 4 * u = u * S 2 ∧ S 0 * u = u * S 0 ∧
      S 1 * u = u * (S 1 * S 2 * S 3 * (S 1 * S 2)⁻¹) ∧
      S 3 * u = u * (S 2 * S 4 * S 3 * (S 2 * S 4)⁻¹) ∧
      S 5 * u = u * (S 5 * S 4 * S 3 * (S 5 * S 4)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

private theorem braid_shift_moves :
    let S : Fin 6 → BraidGroup 7 := fun i => BraidGroup.σ i
    let m := S 1 * S 2 * S 0 * S 1
    S 0 * m = m * S 2 ∧ S 2 * m = m * S 0 ∧ S 4 * m = m * S 4 ∧ S 5 * m = m * S 5 ∧
      S 1 * m = m * (S 0 * S 2 * S 1 * (S 0 * S 2)⁻¹) ∧
      S 3 * (m * (S 3 * S 4 * S 2 * S 3)) = m * (S 3 * S 4 * S 2 * S 3) * S 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

private theorem braid_widen_moves :
    let S : Fin 6 → BraidGroup 7 := fun i => BraidGroup.σ i
    let T := S 4 * S 3 * S 5 * S 4
    let P := S 0 * S 1 * S 2 * S 3
    T * S 3 = S 5 * T ∧ S 5 * P = P * S 5 ∧ T * (S 2 * S 3) * S 4 = S 2 * (T * (S 2 * S 3)) ∧
      S 2 * P = P * S 1 ∧ S 1 * P = P * S 0 ∧ S 1 * S 2 * S 1 = S 2 * (S 1 * S 2) ∧
      S 2 * S 3 * S 2 = S 3 * (S 2 * S 3) ∧ S 2 * S 3 * (S 1 * S 2) * S 3 =
        S 1 * (S 2 * S 3 * (S 1 * S 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;>
    decide +kernel

namespace Relations

variable {g : ℕ} (R : Relations g x)
include R

/-- The braid homomorphism of the first six members of the chain. -/
def sixHom : BraidGroup 7 →* G := R.chainHom 0 6 (by have := R.three_le; omega)

/-- The braid homomorphism of six members sends the generators to the members. -/
theorem sixHom_σ (i : Fin 6) : R.sixHom (BraidGroup.σ i) = x (i.val + 1) := by
  rw [sixHom]
  exact (R.chainHom_σ 0 6 (by have := R.three_le; omega) i).trans (by rw [Nat.zero_add, add_comm])

/-! ### Round the holes `c 1`, `c 5` -/

/-- The mover of the skip twist pulls back the members it moves. -/
theorem skipMover_moves :
    (skipMover x)⁻¹ * x 3 * skipMover x = x 5 ∧ (skipMover x)⁻¹ * x 5 * skipMover x = x 3 ∧
      (skipMover x)⁻¹ * x 1 * skipMover x = x 1 ∧
      (skipMover x)⁻¹ * x 2 * skipMover x = x 2 * x 3 * x 4 * (x 2 * x 3)⁻¹ ∧
      (skipMover x)⁻¹ * x 4 * skipMover x = x 3 * x 5 * x 4 * (x 3 * x 5)⁻¹ ∧
      (skipMover x)⁻¹ * x 6 * skipMover x = x 6 * x 5 * x 4 * (x 6 * x 5)⁻¹ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := braid_skip_moves
  have e1 := congrArg R.sixHom h1
  have e2 := congrArg R.sixHom h2
  have e3 := congrArg R.sixHom h3
  have e4 := congrArg R.sixHom h4
  have e5 := congrArg R.sixHom h5
  have e6 := congrArg R.sixHom h6
  simp only [map_mul, map_inv, sixHom_σ] at e1 e2 e3 e4 e5 e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [mul_assoc, inv_mul_eq_iff_eq_mul] <;>
    assumption

/-- The twist round `c 1`, `c 5` commutes with the twists about curves it misses. -/
theorem commute_skip {i : ℕ} (hi : i = 1 ∨ i = 3 ∨ i = 5 ∨ 7 ≤ i) (hig : i ≤ 2 * g) :
    Commute (x i) (lanternWord x 1) := by
  have := R.three_le
  obtain ⟨h3, h5, h1, -, -, -⟩ := R.skipMover_moves
  show Commute (x i) (skipMover x * x 0 * (skipMover x)⁻¹)
  refine commute_conj_of ?_
  rcases hi with rfl | rfl | rfl | hi
  · rw [h1]; exact (R.comm_zero 1 le_rfl (by omega) hig).symm
  · rw [h3]; exact (R.comm_zero 5 (by omega) (by omega) (by omega)).symm
  · rw [h5]; exact (R.comm_zero 3 (by omega) (by omega) (by omega)).symm
  · have h : ∀ j, 3 ≤ j → j ≤ 5 → Commute (x i) (x j) := fun j hj hj' =>
      R.commute (by omega) hig (by omega) (by omega) (by omega) (by omega)
    have hu : Commute (x i) (skipMover x) :=
      (((h 4 (by omega) (by omega)).mul_right (h 5 (by omega) le_rfl)).mul_right
        (h 3 le_rfl (by omega))).mul_right (h 4 (by omega) (by omega))
    rw [mul_assoc, hu.eq, inv_mul_cancel_left]
    exact (R.comm_zero i (by omega) (by omega) hig).symm

/-- The twist round `c 1`, `c 5` braids with the twists about curves crossing it once. -/
theorem braid_skip {i : ℕ} (hi : i = 2 ∨ i = 4 ∨ i = 6) :
    x i * lanternWord x 1 * x i = lanternWord x 1 * x i * lanternWord x 1 := by
  have := R.three_le
  obtain ⟨-, -, -, h2, h4, h6⟩ := R.skipMover_moves
  show x i * (skipMover x * x 0 * (skipMover x)⁻¹) * x i = _
  refine braid_conj_of ?_
  have hc : ∀ j, 1 ≤ j → j ≠ 4 → j ≤ 6 → Commute (x j) (x 0) := fun j hj hj4 hj6 =>
    (R.comm_zero j hj hj4 (by omega)).symm
  rcases hi with rfl | rfl | rfl
  · rw [h2]
    exact braid_conj_left ((hc 2 (by omega) (by omega) (by omega)).mul_left
      (hc 3 (by omega) (by omega) (by omega))) R.braid_zero.symm
  · rw [h4]
    exact braid_conj_left ((hc 3 (by omega) (by omega) (by omega)).mul_left
      (hc 5 (by omega) (by omega) (by omega))) R.braid_zero.symm
  · rw [h6]
    exact braid_conj_left ((hc 6 (by omega) (by omega) le_rfl).mul_left
      (hc 5 (by omega) (by omega) (by omega))) R.braid_zero.symm

/-! ### Round the holes `c 3`, `c 5` -/

omit R in
/-- The twist round `c 3`, `c 5` as a conjugate of that round `c 1`, `c 5`. -/
theorem shift_eq_conj_skip :
    lanternWord x 0 = x 2 * x 3 * x 1 * x 2 * lanternWord x 1 * (x 2 * x 3 * x 1 * x 2)⁻¹ := by
  simp [lanternWord, shiftMover, mul_assoc]

/-- The element carrying `c 1` to `c 3` pulls back the members it moves. -/
theorem shift_moves :
    (x 2 * x 3 * x 1 * x 2)⁻¹ * x 1 * (x 2 * x 3 * x 1 * x 2) = x 3 ∧
      (x 2 * x 3 * x 1 * x 2)⁻¹ * x 3 * (x 2 * x 3 * x 1 * x 2) = x 1 ∧
      (x 2 * x 3 * x 1 * x 2)⁻¹ * x 5 * (x 2 * x 3 * x 1 * x 2) = x 5 ∧
      (x 2 * x 3 * x 1 * x 2)⁻¹ * x 6 * (x 2 * x 3 * x 1 * x 2) = x 6 ∧
      (x 2 * x 3 * x 1 * x 2)⁻¹ * x 2 * (x 2 * x 3 * x 1 * x 2) =
        x 1 * x 3 * x 2 * (x 1 * x 3)⁻¹ ∧
      (shiftMover x)⁻¹ * x 4 * shiftMover x = x 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := braid_shift_moves
  have e1 := congrArg R.sixHom h1
  have e2 := congrArg R.sixHom h2
  have e3 := congrArg R.sixHom h3
  have e4 := congrArg R.sixHom h4
  have e5 := congrArg R.sixHom h5
  have e6 := congrArg R.sixHom h6
  simp only [map_mul, map_inv, sixHom_σ] at e1 e2 e3 e4 e5 e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [mul_assoc, inv_mul_eq_iff_eq_mul] <;>
    assumption

/-- The twist round `c 3`, `c 5` commutes with the twists about curves it misses. -/
theorem commute_shift {i : ℕ} (hi : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 7 ≤ i) (hig : i ≤ 2 * g) :
    Commute (x i) (lanternWord x 0) := by
  have := R.three_le
  obtain ⟨h1, h3, h5, -, -, h4⟩ := R.shift_moves
  rcases eq_or_ne i 4 with rfl | hi4
  · show Commute (x 4) (shiftMover x * x 0 * (shiftMover x)⁻¹)
    refine commute_conj_of ?_
    rw [h4]
    exact (R.comm_zero 2 (by omega) (by omega) (by omega)).symm
  rw [shift_eq_conj_skip]
  refine commute_conj_of ?_
  rcases hi with rfl | rfl | rfl | rfl | hi
  · rw [h1]; exact R.commute_skip (by omega) (by omega)
  · rw [h3]; exact R.commute_skip (by omega) (by omega)
  · exact absurd rfl hi4
  · rw [h5]; exact R.commute_skip (by omega) (by omega)
  · have h : ∀ j, 1 ≤ j → j ≤ 3 → Commute (x i) (x j) := fun j hj hj' =>
      R.commute (by omega) hig hj (by omega) (by omega) (by omega)
    rw [mul_assoc, ((((h 2 (by omega) (by omega)).mul_right (h 3 (by omega) le_rfl)).mul_right
      (h 1 le_rfl (by omega))).mul_right (h 2 (by omega) (by omega))).eq, inv_mul_cancel_left]
    exact R.commute_skip (by omega) hig

/-- The twist round `c 3`, `c 5` braids with the twists about curves crossing it once. -/
theorem braid_shift {i : ℕ} (hi : i = 2 ∨ i = 6) :
    x i * lanternWord x 0 * x i = lanternWord x 0 * x i * lanternWord x 0 := by
  have := R.three_le
  obtain ⟨-, -, -, h6, h2, -⟩ := R.shift_moves
  rw [shift_eq_conj_skip]
  refine braid_conj_of ?_
  rcases hi with rfl | rfl
  · rw [h2]
    exact braid_conj_left ((R.commute_skip (by omega) (by omega)).mul_left
      (R.commute_skip (by omega) (by omega))) (R.braid_skip (by omega))
  · rw [h6]; exact R.braid_skip (by omega)

/-! ### Round the three holes -/

/-- The twist round three holes as a quotient in the lantern relation. -/
theorem widen_eq :
    lanternWord x 2 = (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) := by
  rw [R.lantern, inv_mul_cancel_left]

/-- The mover of the wide twist pulls back `x 0`, `x 2` and `x 4`. -/
theorem widenMover_moves :
    (widenMover x)⁻¹ * x 0 * widenMover x = x 1 ∧
      (widenMover x)⁻¹ * x 2 * widenMover x = x 6 ∧
      (widenMover x)⁻¹ * x 4 * widenMover x = x 2 := by
  have := R.three_le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := braid_widen_moves
  have e1 := congrArg R.sixHom h1
  have e2 := congrArg R.sixHom h2
  have e3 := congrArg R.sixHom h3
  have e4 := congrArg R.sixHom h4
  have e5 := congrArg R.sixHom h5
  have e6 := congrArg R.sixHom h6
  have e7 := congrArg R.sixHom h7
  have e8 := congrArg R.sixHom h8
  simp only [map_mul, sixHom_σ, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8
  have c0 : ∀ j, 1 ≤ j → j ≠ 4 → j ≤ 6 → x j * x 0 * (x j)⁻¹ = x 0 := fun j hj hj4 hj6 => by
    rw [← (R.comm_zero j hj hj4 (by omega)).eq, mul_inv_cancel_right]
  have c : ∀ j k, 1 ≤ j → j ≤ 6 → 1 ≤ k → k ≤ 6 → j + 1 ≠ k → k + 1 ≠ j →
      x j * x k * (x j)⁻¹ = x k := fun j k hj hj6 hk hk6 h h' => by
    rw [(R.commute hj (by omega) hk (by omega) h h').eq, mul_inv_cancel_right]
  set T := x 5 * x 4 * x 6 * x 5 with hT
  set P := x 1 * x 2 * x 3 * x 4 with hP
  have hw : widenMover x = (T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * x 4 * x 5 * x 6))⁻¹ * P := by
    simp only [widenMover, hT, hP]; group
  have pull : ∀ {a b d : G}, (T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * x 4 * x 5 * x 6)) * a *
        (T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * x 4 * x 5 * x 6))⁻¹ = b → P⁻¹ * b * P = d →
      (widenMover x)⁻¹ * a * widenMover x = d := fun h h' => by
    rw [hw, ← h', ← h]; group
  refine ⟨pull (b := x 2) ?_ ?_, pull (b := x 6) ?_ ?_, pull (b := x 3) ?_ ?_⟩
  · calc _ = T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * x 4 * (x 5 * (x 6 * x 0 * (x 6)⁻¹) *
          (x 5)⁻¹) * (x 0 * x 4)⁻¹) * (T * (x 3 * x 4) * (x 2 * x 3))⁻¹ := by group
      _ = T * (x 3 * x 4 * (x 2 * x 3) * x 4 * (x 3 * x 4 * (x 2 * x 3))⁻¹) * T⁻¹ := by
        rw [c0 6 (by omega) (by omega) le_rfl, c0 5 (by omega) (by omega) (by omega),
          conj_mul_of_braid R.braid_zero]
        group
      _ = x 5 * (x 4 * (x 6 * (x 5 * x 2 * (x 5)⁻¹) * (x 6)⁻¹) * (x 4)⁻¹) * (x 5)⁻¹ := by
        rw [e8, mul_inv_cancel_right, hT]; group
      _ = x 2 := by
        rw [c 5 2, c 6 2, c 4 2, c 5 2] <;> omega
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul, hP]; exact e5
  · calc _ = T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * (x 4 * (x 5 * (x 6 * x 2 * (x 6)⁻¹) *
          (x 5)⁻¹) * (x 4)⁻¹) * (x 0)⁻¹) * (T * (x 3 * x 4) * (x 2 * x 3))⁻¹ := by group
      _ = T * (x 3 * x 4) * (x 2 * x 3 * x 2 * (x 2 * x 3)⁻¹) * (T * (x 3 * x 4))⁻¹ := by
        rw [c 6 2, c 5 2, c 4 2,
          (R.comm_zero 2 (by omega) (by omega) (by omega)).eq, mul_inv_cancel_right] <;>
          first | omega | group
      _ = T * (x 3 * x 4 * x 3 * (x 3 * x 4)⁻¹) * T⁻¹ := by
        rw [e6, mul_inv_cancel_right]; group
      _ = T * x 4 * T⁻¹ := by rw [e7, mul_inv_cancel_right]
      _ = x 6 := by rw [e1, mul_inv_cancel_right]
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul, hP]; exact e2
  · calc _ = T * (x 3 * x 4) * (x 2 * x 3) * (x 0 * (x 4 * (x 5 * (x 6 * x 4 * (x 6)⁻¹) *
          (x 5)⁻¹) * (x 4)⁻¹) * (x 0)⁻¹) * (T * (x 3 * x 4) * (x 2 * x 3))⁻¹ := by group
      _ = T * (x 3 * x 4) * (x 2 * (x 3 * x 5 * (x 3)⁻¹) * (x 2)⁻¹) * (T * (x 3 * x 4))⁻¹ := by
        rw [c 6 4 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega),
          show x 4 * (x 5 * x 4 * (x 5)⁻¹) * (x 4)⁻¹ = x 4 * x 5 * x 4 * (x 4 * x 5)⁻¹ by group,
          conj_mul_of_braid (R.braid 4 (by omega) (by omega)),
          (R.comm_zero 5 (by omega) (by omega) (by omega)).eq, mul_inv_cancel_right]
        group
      _ = T * (x 3 * x 4) * x 5 * (T * (x 3 * x 4))⁻¹ := by
        rw [c 3 5, c 2 5] <;> omega
      _ = x 3 := by rw [e3, mul_inv_cancel_right]
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul, hP]; exact e4

/-- The twist round three holes commutes with the twists about curves it misses. -/
theorem commute_widen {i : ℕ} (hi : i ≤ 5 ∨ 8 ≤ i) (hig : i ≤ 2 * g) :
    Commute (x i) (lanternWord x 2) := by
  have := R.three_le
  obtain ⟨m0, m2, m4⟩ := R.widenMover_moves
  by_cases h : i = 0 ∨ i = 2 ∨ i = 4
  · show Commute (x i) (widenMover x * x 0 * (widenMover x)⁻¹)
    refine commute_conj_of ?_
    rcases h with rfl | rfl | rfl
    · rw [m0]; exact (R.comm_zero 1 le_rfl (by omega) (by omega)).symm
    · rw [m2]; exact (R.comm_zero 6 (by omega) (by omega) (by omega)).symm
    · rw [m4]; exact (R.comm_zero 2 (by omega) (by omega) (by omega)).symm
  · rw [R.widen_eq]
    have hc : ∀ j, j = 1 ∨ j = 3 ∨ j = 5 → Commute (x i) (x j) := fun j hj =>
      R.commute (by omega) hig (by omega) (by omega) (by omega) (by omega)
    refine (((hc 1 (by omega)).mul_right (hc 3 (by omega))).mul_right
      (hc 5 (by omega))).inv_right.mul_right ?_
    exact ((R.comm_zero i (by omega) (by omega) hig).symm.mul_right
      (R.commute_skip (by omega) hig)).mul_right (R.commute_shift (by omega) hig)

end Relations

end Surface.Wajnryb
