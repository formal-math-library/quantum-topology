/-
The twists round the first holes among the twists along the chain.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Shift
import Canon.Surface.Wajnryb.Proofs.Push.Normalise

/-!
# The curves round the first holes

Let `O` be the arc `pushArc x (g - 1) 0` of pushes and `U` the product up the chain.  Conjugation
by `O⁻¹ U²` moves the chain two steps on from its second member, carries `x 1` to `x 0` and `x 0`
to the twist round three holes, hence the twist round `j` holes to that round `j + 1`.  So the
relations of the twist round three holes with the chain are those of all of them; only that the
twist round four holes commutes with `x 3` needs the lantern once more.

## Main statements

* `Surface.Wajnryb.Relations.commute_holesWord`: the twist round `j` holes commutes with the
  members of the chain before `2 * j`.
* `Surface.Wajnryb.Relations.braid_holesWord`: it braids with the member `2 * j`.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

private theorem braid_pair_shift :
    let S : Fin 4 → BraidGroup 5 := fun i => BraidGroup.σ i
    let u := S 1 * S 2 * S 0 * S 1
    S 0 * u = u * S 2 := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

/-- The element that moves the configuration one hole on. -/
private def holeShift (g : ℕ) (x : ℕ → G) : G :=
  (pushArc x (g - 1) 0)⁻¹ * (upWord g x * upWord g x)

namespace Relations

variable {g : ℕ} (R : Relations g x)
include R

/-- A twist about a member of the chain passes the pushes along the even curves, but for those
next to it. -/
private theorem chain_conj_pushArc {i : ℕ} (hi : 3 ≤ i) (hig : i ≤ 2 * g) :
    ∀ n j, j + n = g - 1 → x i * pushArc x (g - 1) j * (x i)⁻¹ =
      if i = 2 * j + 3 then pushArc x (g - 1) j * (pushWord x (2 * j))⁻¹
      else pushArc x (g - 1) j
  | 0, j, hj => by
    rw [pushArc_of_le x (by omega), mul_one, mul_inv_cancel, if_neg (by omega)]
  | n + 1, j, hj => by
    have ih := chain_conj_pushArc hi hig n (j + 1) (by omega)
    rw [pushArc_eq x (show j < g - 1 by omega)]
    set A := pushArc x (g - 1) (j + 1)
    set p := pushWord x (2 * j + 1)
    have hsplit : x i * (A * p) * (x i)⁻¹ = x i * A * (x i)⁻¹ * (x i * p * (x i)⁻¹) := by group
    rw [hsplit, ih]
    by_cases h1 : i = 2 * j + 3
    · subst h1
      rw [if_neg (by omega), if_pos rfl,
        (R.pushWord_moves (k := 2 * j) (by omega)).2.2.1, mul_assoc]
    · rw [if_neg h1]
      by_cases h2 : i = 2 * (j + 1) + 3
      · subst h2
        rw [if_pos rfl, (show 2 * (j + 1) + 3 = 2 * j + 1 + 4 by omega),
          (R.pushWord_moves (k := 2 * j + 1) (by omega)).1,
          show 2 * (j + 1) = 2 * j + 1 + 1 by omega, mul_assoc, inv_mul_cancel_left]
      · rw [if_neg h2, (R.commute_pushWord (show 2 * j + 1 < 2 * (g - 1) by omega) hi hig
          (by omega) (by omega)).eq, mul_inv_cancel_right]

/-- The arc commutes with the chain from the fourth member on. -/
private theorem commute_arc {i : ℕ} (hi : 4 ≤ i) (hig : i ≤ 2 * g) :
    Commute (x i) (pushArc x (g - 1) 0) := by
  have h := R.chain_conj_pushArc (i := i) (by omega) hig (g - 1) 0 (by omega)
  rw [if_neg (by omega)] at h
  exact mul_inv_eq_iff_eq_mul.1 h

/-- The arc carries the third twist to the circle. -/
private theorem arc_conj_three :
    (pushArc x (g - 1) 0)⁻¹ * x 3 * pushArc x (g - 1) 0 = x 0 := by
  have := R.three_le
  have h := R.chain_conj_pushArc (i := 3) le_rfl (by omega) (g - 1) 0 (by omega)
  rw [if_pos rfl] at h
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul.1 h]
  simp [pushWord, mul_assoc]

/-- The twist round `c 3, c 5` passes the pushes from the fifth on. -/
private theorem commute_shift_pushWord :
    ∀ {k : ℕ}, 4 ≤ k → k < 2 * (g - 1) → Commute (lanternWord x 0) (pushWord x k)
  | k + 1, hk, hkg => by
    set E := lanternWord x 0
    have hE : ∀ i, i = 5 ∨ 7 ≤ i → i ≤ 2 * g → Commute E (x i) := fun i hi hig =>
      (R.commute_shift (by omega) hig).symm
    rcases Nat.lt_or_ge k 4 with h | h
    · obtain rfl : k = 3 := by omega
      set a := lanternWord x 2 * E⁻¹
      have h3 : E * pushWord x 3 * E⁻¹ = pushWord x 3 * a := by
        simp only [a, ← R.pushWord_three_conj]; group; rfl
      have hW : Commute (x 7) (lanternWord x 2) := by
        have c : ∀ j, j = 1 ∨ j = 3 ∨ j = 5 → Commute (x 7) (x j) := fun j hj =>
          R.commute (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [R.widen_eq]
        exact (((c 1 (by omega)).mul_right (c 3 (by omega))).mul_right
          (c 5 (by omega))).inv_right.mul_right
          (((R.comm_zero 7 (by omega) (by omega) (by omega)).symm.mul_right
            (R.commute_skip (by omega) (by omega))).mul_right (hE 7 (by omega) (by omega)).symm)
      have ha : Commute (x 7) a := hW.mul_right (hE 7 (by omega) (by omega)).symm.inv_right
      have hp : pushWord x 4 = x 7 * pushWord x 3 * (x 7)⁻¹ * (pushWord x 3)⁻¹ := by
        rw [(R.pushWord_moves (k := 3) (by omega)).1, mul_inv_cancel_right]
      refine mul_inv_eq_iff_eq_mul.1 (show E * pushWord x 4 * E⁻¹ = pushWord x 4 from ?_)
      calc E * pushWord x 4 * E⁻¹ = (E * x 7 * E⁻¹) * (E * pushWord x 3 * E⁻¹) *
            (E * x 7 * E⁻¹)⁻¹ * (E * pushWord x 3 * E⁻¹)⁻¹ := by rw [hp]; group
        _ = x 7 * pushWord x 3 * (a * (x 7)⁻¹) * a⁻¹ * (pushWord x 3)⁻¹ := by
            rw [h3, (hE 7 (by omega) (by omega)).eq, mul_inv_cancel_right]; group
        _ = _ := by rw [← ha.inv_left.eq, hp]; group
    · show Commute E (x (k + 3) * x (k + 4) * pushWord x k * (x (k + 3) * x (k + 4))⁻¹)
      have h2 := (hE (k + 3) (by omega) (by omega)).mul_right (hE (k + 4) (by omega) (by omega))
      exact (h2.mul_right (commute_shift_pushWord h (by omega))).mul_right h2.inv_right

/-- The arc carries the twist round `c 3, c 5` to that round three holes. -/
private theorem arc_conj_shift :
    (pushArc x (g - 1) 0)⁻¹ * lanternWord x 0 * pushArc x (g - 1) 0 = lanternWord x 2 := by
  have hg := R.three_le
  set E := lanternWord x 0
  set W := lanternWord x 2
  have hA : Commute E (pushArc x (g - 1) 2) :=
    Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hl
      exact R.commute_shift_pushWord (by omega) (by omega)
  have hc : ∀ i, i ≤ 4 → Commute W (x i) := fun i hi =>
    (R.commute_widen (.inl (by omega)) (by omega)).symm
  have hW : Commute W (pushWord x 1) := by
    show Commute W (x 3 * x 4 * (x 3 * (x 0)⁻¹) * (x 3 * x 4)⁻¹)
    have h34 := (hc 3 (by omega)).mul_right (hc 4 le_rfl)
    exact (h34.mul_right ((hc 3 (by omega)).mul_right (hc 0 (by omega)).inv_right)).mul_right
      h34.inv_right
  rw [pushArc_eq x (show 0 < g - 1 by omega), pushArc_eq x (show 1 < g - 1 by omega)]
  set A := pushArc x (g - 1) (1 + 1) with hA'
  calc _ = (pushWord x 1)⁻¹ * ((pushWord x 3)⁻¹ * (A⁻¹ * E * A) * pushWord x 3) *
        pushWord x 1 := by simp only [mul_zero, zero_add, Nat.reduceMul, Nat.reduceAdd]; group
    _ = (pushWord x 1)⁻¹ * W * pushWord x 1 := by
      rw [mul_assoc A⁻¹, show E * A = A * E from hA.eq, inv_mul_cancel_left, R.pushWord_three_conj]
    _ = W := by rw [mul_assoc, hW.eq, inv_mul_cancel_left]

/-- The shift moves the chain two steps on from its second member. -/
private theorem holeShift_conj {i : ℕ} (hi : 2 ≤ i) (hig : i + 2 ≤ 2 * g) :
    MulAut.conj (holeShift g x) (x i) = x (i + 2) := by
  rw [MulAut.conj_apply, holeShift]
  set U := upWord g x
  set O := pushArc x (g - 1) 0
  calc O⁻¹ * (U * U) * x i * (O⁻¹ * (U * U))⁻¹ = O⁻¹ * (U * (U * x i * U⁻¹) * U⁻¹) * O := by group
    _ = O⁻¹ * x (i + 2) * O := by
      rw [R.upWord_conj (by omega) (by omega), R.upWord_conj (by omega) (by omega)]
    _ = x (i + 2) := by
      rw [mul_assoc, (R.commute_arc (by omega) hig).eq, inv_mul_cancel_left]

/-- The shift carries the first twist to the circle. -/
private theorem holeShift_conj_one : MulAut.conj (holeShift g x) (x 1) = x 0 := by
  have := R.three_le
  rw [MulAut.conj_apply, holeShift]
  set U := upWord g x
  set O := pushArc x (g - 1) 0
  calc O⁻¹ * (U * U) * x 1 * (O⁻¹ * (U * U))⁻¹ = O⁻¹ * (U * (U * x 1 * U⁻¹) * U⁻¹) * O := by group
    _ = x 0 := by
      rw [R.upWord_conj le_rfl (by omega), R.upWord_conj (by omega) (by omega), R.arc_conj_three]

/-- The square of the product up the chain carries the circle to the twist round `c 3, c 5`. -/
private theorem upWord_sq_conj_zero_eq :
    upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹ = lanternWord x 0 := by
  have := R.three_le
  rw [R.upWord_sq_conj_zero]
  have h13 : Commute (x 1) (x 3) := R.comm 1 3 le_rfl le_rfl (by omega)
  have h35 : Commute (x 3) (x 5) := R.comm 3 5 (by omega) le_rfl (by omega)
  simp only [lanternWord, shiftMover, skipMover, Matrix.cons_val_zero, mul_assoc,
    h13.left_comm, h35.left_comm, mul_inv_rev]

/-- The shift carries the circle to the twist round three holes. -/
private theorem holeShift_conj_zero : MulAut.conj (holeShift g x) (x 0) = lanternWord x 2 := by
  rw [MulAut.conj_apply, holeShift]
  set U := upWord g x
  set O := pushArc x (g - 1) 0
  calc O⁻¹ * (U * U) * x 0 * (O⁻¹ * (U * U))⁻¹ = O⁻¹ * (U * U * x 0 * (U * U)⁻¹) * O := by group
    _ = lanternWord x 2 := by rw [R.upWord_sq_conj_zero_eq, R.arc_conj_shift]

/-- **The shift carries the twist round `j` holes to that round `j + 1`.** -/
private theorem holeShift_conj_holesWord :
    ∀ {j : ℕ}, 1 ≤ j → j + 1 ≤ g →
      MulAut.conj (holeShift g x) (holesWord x j) = holesWord x (j + 1)
  | 1, _, _ => R.holeShift_conj_one
  | 2, _, _ => by
    show MulAut.conj (holeShift g x) (x 0) = holesWord x 3
    rw [holesWord_three, R.holeShift_conj_zero]
  | j + 3, _, hj => by
    have h1 := holeShift_conj_holesWord (j := j + 2) (by omega) (by omega)
    have h2 := holeShift_conj_holesWord (j := j + 1) (by omega) (by omega)
    have hs : ∀ a, 2 ≤ a → a ≤ 6 →
        MulAut.conj (holeShift g x) (x (2 * j + a)) = x (2 * (j + 1) + a) := fun a ha ha' => by
      rw [R.holeShift_conj (by omega) (by omega)]; congr 1; omega
    simp only [holesWord, widenMover, one_ne_zero, if_true, if_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, map_mul, map_inv, h1, h2, hs 2, hs 3, hs 4, hs 5, hs 6, le_refl,
      Nat.reduceLeDiff]

/-- The twist round four holes commutes with the third twist, by the lantern one hole on. -/
private theorem commute_three_holesWord_four (hg : 4 ≤ g) :
    Commute (x 3) (holesWord x 4) := by
  have := R.three_le
  set Ψ := MulAut.conj (holeShift g x) with hΨ
  set O := pushArc x (g - 1) 0 with hO
  set U := upWord g x with hU
  set W := lanternWord x 2
  set E := lanternWord x 0
  set k := x 4 * x 5 * x 3 * x 4 with hk
  set m := x 6 * x 7 * x 5 * x 6 with hm
  have hc : ∀ i j, 3 ≤ i → i + 2 ≤ j → j ≤ 8 → Commute (x i) (x j) := fun i j hi hij hj =>
    R.comm i j (by omega) hij (by omega)
  have hWc : ∀ i, i ≤ 5 → Commute (x i) W := fun i hi => R.commute_widen (.inl hi) (by omega)
  -- the shifted words
  have e0 : Ψ (x 0) = W := R.holeShift_conj_zero
  have e1 : Ψ (lanternWord x 1) = m * W * m⁻¹ := by
    show Ψ (x 4 * x 5 * x 3 * x 4 * x 0 * (x 4 * x 5 * x 3 * x 4)⁻¹) = _
    simp only [map_mul, map_inv, hΨ, R.holeShift_conj, R.holeShift_conj_zero, Nat.reduceLeDiff,
      show 4 + 2 ≤ 2 * g by omega, show 5 + 2 ≤ 2 * g by omega,
      show 3 + 2 ≤ 2 * g by omega, hm, W]
  -- `x 3` misses the shifted twist round `c 3, c 5`
  have hE : Commute (x 3) (Ψ E) := by
    set q := (pushWord x 0)⁻¹ * pushWord x 1 with hq
    set A := pushWord x 2 * pushWord x 0 with hA
    have hp := fun l (hl : l < 2 * (g - 1)) i (hi : 3 ≤ i) (hig : i ≤ 2 * g) (a : i + 1 ≠ l + 3)
      (b : i ≠ l + 4) => R.commute_pushWord hl hi hig a b
    have hkm : ∀ i, 2 ≤ i → i + 2 ≤ 2 * g → U * U * x i * (U * U)⁻¹ = x (i + 2) := fun i hi hi' => by
      calc U * U * x i * (U * U)⁻¹ = U * (U * x i * U⁻¹) * U⁻¹ := by group
        _ = _ := by rw [R.upWord_conj (by omega) (by omega), R.upWord_conj (by omega) (by omega)]
    have hU2 : U * U * E * (U * U)⁻¹ = k * m * E * (k * m)⁻¹ := by
      set C := MulAut.conj (U * U)
      have c1 : C (x 1) = x 3 := by
        show U * U * x 1 * (U * U)⁻¹ = x 3
        calc U * U * x 1 * (U * U)⁻¹ = U * (U * x 1 * U⁻¹) * U⁻¹ := by group
          _ = _ := by rw [R.upWord_conj le_rfl (by omega), R.upWord_conj (by omega) (by omega)]
      have c : ∀ i, 2 ≤ i → i ≤ 6 → C (x i) = x (i + 2) := fun i hi hi' => hkm i hi (by omega)
      have c0 : C (x 0) = E := R.upWord_sq_conj_zero_eq
      show C (x 2 * x 3 * x 1 * x 2 * (x 4 * x 5 * x 3 * x 4) * x 0 *
        (x 2 * x 3 * x 1 * x 2 * (x 4 * x 5 * x 3 * x 4))⁻¹) = _
      simp only [map_mul, map_inv, c1, c0, c, le_refl, Nat.reduceLeDiff, hk, hm]
    have hOk : O⁻¹ * k * O = x 4 * x 5 * x 0 * x 4 := by
      have h4 := R.commute_arc (i := 4) le_rfl (by omega)
      have h5 := R.commute_arc (i := 5) (by omega) (by omega)
      calc O⁻¹ * k * O = (O⁻¹ * x 4 * O) * (O⁻¹ * x 5 * O) * (O⁻¹ * x 3 * O) *
            (O⁻¹ * x 4 * O) := by rw [hk]; group
        _ = _ := by
          rw [R.arc_conj_three, mul_assoc O⁻¹ (x 4), h4.eq, inv_mul_cancel_left,
            mul_assoc O⁻¹ (x 5), h5.eq, inv_mul_cancel_left]
    have hOm : O⁻¹ * m * O = m := by
      have h := (((R.commute_arc (i := 6) (by omega) (by omega)).mul_left
        (R.commute_arc (i := 7) (by omega) (by omega))).mul_left
        (R.commute_arc (i := 5) (by omega) (by omega))).mul_left
        (R.commute_arc (i := 6) (by omega) (by omega))
      rw [mul_assoc, show m * O = O * m from h.eq, inv_mul_cancel_left]
    have hkq : k⁻¹ * (x 4 * x 5 * x 0 * x 4) = q := by
      have hb := (R.pushWord_moves (k := 0) (by omega)).2.1
      calc k⁻¹ * (x 4 * x 5 * x 0 * x 4) = (x 4)⁻¹ * ((x 3)⁻¹ * x 0) * x 4 := by rw [hk]; group
        _ = ((x 4)⁻¹ * pushWord x 0 * x 4)⁻¹ := by
          rw [show pushWord x 0 = x 3 * (x 0)⁻¹ from rfl, mul_inv_rev, mul_inv_rev, inv_inv,
            ← (R.comm_zero 3 (by omega) (by omega) (by omega)).inv_right.eq]
          group
        _ = _ := by rw [hb, hq]; group
    have hmq : m⁻¹ * q * m = A⁻¹ * (pushWord x 3 * pushWord x 1) := by
      have h0 : Commute m (pushWord x 0) :=
        (((hp 0 (by omega) 6 (by omega) (by omega) (by omega) (by omega)).mul_left
          (hp 0 (by omega) 7 (by omega) (by omega) (by omega) (by omega))).mul_left
          (hp 0 (by omega) 5 (by omega) (by omega) (by omega) (by omega))).mul_left
          (hp 0 (by omega) 6 (by omega) (by omega) (by omega) (by omega))
      have h61 := hp 1 (by omega) 6 (by omega) (by omega) (by omega) (by omega)
      have h71 := hp 1 (by omega) 7 (by omega) (by omega) (by omega) (by omega)
      have m1 := (R.pushWord_moves (k := 1) (by omega)).2.1
      have m2 := (R.pushWord_moves (k := 2) (by omega)).2.1
      have h1 : m⁻¹ * pushWord x 1 * m =
          (pushWord x 2)⁻¹ * pushWord x 3 * pushWord x 1 := by
        have f6 : (x 6)⁻¹ * pushWord x 1 * x 6 = pushWord x 1 := by
          rw [mul_assoc, ← h61.eq, inv_mul_cancel_left]
        have f7 : (x 7)⁻¹ * pushWord x 1 * x 7 = pushWord x 1 := by
          rw [mul_assoc, ← h71.eq, inv_mul_cancel_left]
        calc m⁻¹ * pushWord x 1 * m = (x 6)⁻¹ * ((x 5)⁻¹ * ((x 7)⁻¹ *
              ((x 6)⁻¹ * pushWord x 1 * x 6) * x 7) * x 5) * x 6 := by rw [hm]; group
          _ = ((x 6)⁻¹ * pushWord x 2 * x 6)⁻¹ * ((x 6)⁻¹ * pushWord x 1 * x 6) := by
            rw [f6, f7, m1]; conv_rhs => rw [← f6]
            group
          _ = _ := by rw [m2, f6]; group
      calc m⁻¹ * q * m = (m⁻¹ * pushWord x 0 * m)⁻¹ * (m⁻¹ * pushWord x 1 * m) := by
            rw [hq]; group
        _ = _ := by
          rw [h1, mul_assoc m⁻¹, ← h0.eq, inv_mul_cancel_left, hA]; group
    have hW1 : pushWord x 3 * pushWord x 1 * W * (pushWord x 3 * pushWord x 1)⁻¹ = E := by
      have h34 := (hWc 3 (by omega)).mul_left (hWc 4 (by omega))
      have hW : Commute (pushWord x 1) W :=
        (h34.mul_left ((hWc 3 (by omega)).mul_left (hWc 0 (by omega)).inv_left)).mul_left
          h34.inv_left
      calc _ = pushWord x 3 * (pushWord x 1 * W * (pushWord x 1)⁻¹) * (pushWord x 3)⁻¹ := by group
        _ = pushWord x 3 * ((pushWord x 3)⁻¹ * E * pushWord x 3) * (pushWord x 3)⁻¹ := by
          rw [hW.eq, mul_inv_cancel_right, R.pushWord_three_conj]
        _ = E := by group
    have heq : Ψ E = k * m * (A⁻¹ * E * A) * (k * m)⁻¹ := by
      calc Ψ E = O⁻¹ * (U * U * E * (U * U)⁻¹) * O := by
            rw [hΨ, MulAut.conj_apply, holeShift, ← hO, ← hU]; group
        _ = (O⁻¹ * k * O) * (O⁻¹ * m * O) * (O⁻¹ * E * O) *
              ((O⁻¹ * k * O) * (O⁻¹ * m * O))⁻¹ := by rw [hU2]; group
        _ = k * (k⁻¹ * (x 4 * x 5 * x 0 * x 4)) * m * W *
              (k * (k⁻¹ * (x 4 * x 5 * x 0 * x 4)) * m)⁻¹ := by
            rw [hOk, hOm, R.arc_conj_shift]; group; rfl
        _ = k * m * (m⁻¹ * q * m * W * (m⁻¹ * q * m)⁻¹) * (k * m)⁻¹ := by rw [hkq]; group
        _ = _ := by rw [hmq, ← hW1]; group
    rw [heq]
    refine commute_conj_of ?_
    have hb : (k * m)⁻¹ * x 3 * (k * m) = x 7 := by
      have e := congrArg (R.chainHom 4 4 (by omega)) braid_pair_shift
      simp [map_mul, chainHom_σ] at e
      calc _ = m⁻¹ * (k⁻¹ * x 3 * k) * m := by group
        _ = m⁻¹ * x 5 * m := by
          rw [hk, show (x 4 * x 5 * x 3 * x 4)⁻¹ * x 3 * (x 4 * x 5 * x 3 * x 4) = x 5 from
            R.skipMover_moves.1]
        _ = x 7 := by rw [mul_assoc, hm, e, ← hm, inv_mul_cancel_left]
    rw [hb]
    have hA7 : Commute (x 7) A :=
      (hp 2 (by omega) 7 (by omega) (by omega) (by omega) (by omega)).mul_right
        (hp 0 (by omega) 7 (by omega) (by omega) (by omega) (by omega))
    exact (hA7.inv_right.mul_right (R.commute_shift (by omega) (by omega))).mul_right hA7
  -- the lantern one hole on
  have hl := congrArg Ψ R.lantern
  simp only [map_mul, e0, e1] at hl
  rw [hΨ, R.holeShift_conj_one, R.holeShift_conj (i := 3) (by omega) (by omega),
    R.holeShift_conj (i := 5) (by omega) (by omega), ← hΨ,
    show Ψ (lanternWord x 2) = holesWord x 4 by
      rw [← holesWord_three, hΨ, R.holeShift_conj_holesWord (by omega) hg]] at hl
  rw [show holesWord x 4 = (x 0 * x 5 * x 7)⁻¹ * (x 0 * x 5 * x 7 * holesWord x 4) by group]
  simp only [Nat.reduceAdd] at hl
  rw [← hl]
  have hm3 : Commute (x 3) m :=
    (((hc 3 6 le_rfl (by omega) (by omega)).mul_right (hc 3 7 le_rfl (by omega) (by omega))).mul_right
      (hc 3 5 le_rfl le_rfl (by omega))).mul_right (hc 3 6 le_rfl (by omega) (by omega))
  exact ((((R.comm_zero 3 (by omega) (by omega) (by omega)).symm.mul_right
    (hc 3 5 le_rfl le_rfl (by omega))).mul_right
    (hc 3 7 le_rfl (by omega) (by omega))).inv_right).mul_right
      (((hWc 3 (by omega)).mul_right ((hm3.mul_right (hWc 3 (by omega))).mul_right
        hm3.inv_right)).mul_right hE)

/-- **The twist round `j` holes commutes with the members of the chain before `2 * j`.** -/
theorem commute_holesWord : ∀ {j i : ℕ}, 1 ≤ i → i + 1 ≤ 2 * j → j ≤ g →
    Commute (x i) (holesWord x j)
  | 0, _, _, h, _ => by omega
  | 1, i, hi, h, _ => by
    obtain rfl : i = 1 := by omega
    exact Commute.refl (x 1)
  | 2, i, hi, h, hg => (R.comm_zero i hi (by omega) (by omega)).symm
  | 3, i, hi, h, _ => by
    rw [holesWord_three]; exact R.commute_widen (.inl (by omega)) (by have := R.three_le; omega)
  | j + 4, i, hi, h, hg => by
    rcases Nat.lt_or_ge i 4 with h4 | h4
    · by_cases h3 : i = 3 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h3
        exact R.commute_three_holesWord_four hg
      · have h0 : Commute (x i) (holesWord x (j + 3)) := commute_holesWord hi (by omega) (by omega)
        have h1 : Commute (x i) (holesWord x (j + 2)) := commute_holesWord hi (by omega) (by omega)
        have hx : ∀ k, 2 * (j + 1) + 2 ≤ k → k ≤ 2 * g → Commute (x i) (x k) := fun k hk hk' =>
          R.comm i k hi (by omega) hk'
        show Commute (x i) (holesWord x (j + 1 + 3))
        rw [holesWord]
        simp only [widenMover, one_ne_zero, if_true, if_false, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one]
        repeat' first
          | exact hx _ (by omega) (by omega)
          | exact h0
          | exact h1
          | refine Commute.mul_right ?_ ?_
          | refine Commute.inv_right ?_
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have hm := (commute_holesWord (j := j + 3) (show 1 ≤ m by omega) (by omega)
        (by omega)).map (MulAut.conj (holeShift g x)).toMonoidHom
      simp only [MulEquiv.coe_toMonoidHom] at hm
      rwa [R.holeShift_conj (by omega) (by omega),
        R.holeShift_conj_holesWord (by omega) (by omega)] at hm

/-- **The twist round `j` holes braids with the member `2 * j` of the chain.** -/
theorem braid_holesWord : ∀ {j : ℕ}, 1 ≤ j → j ≤ g →
    x (2 * j) * holesWord x j * x (2 * j) = holesWord x j * x (2 * j) * holesWord x j
  | 0, h, _ => by omega
  | 1, _, _ => by
    have := R.three_le
    exact R.braid' le_rfl (by omega)
  | 2, _, _ => R.braid_zero.symm
  | j + 3, _, hg => by
    have h := congrArg (MulAut.conj (holeShift g x))
      (braid_holesWord (j := j + 2) (by omega) (by omega))
    simp only [map_mul] at h
    rwa [R.holeShift_conj (by omega) (by omega), R.holeShift_conj_holesWord (by omega) (by omega),
      show 2 * (j + 2) + 2 = 2 * (j + 3) by omega] at h

end Relations

end Surface.Wajnryb
