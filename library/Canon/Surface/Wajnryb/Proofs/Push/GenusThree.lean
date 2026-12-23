/-
The word of the involution squares to one in genus three.
-/
import Canon.Surface.Wajnryb.Proofs.Push.LastBraid

/-!
# The involution in genus three

In genus three the chain of six and the twist `y` round the three holes form a chain of seven.
The lantern relation, conjugated by the word `h` of the involution, turns the full twist of
`x 1, …, x 5` into `y ^ 2`; identities in the braid group on eight strands then make the full
twist of the seven trivial and equal to `h ^ 2`.

## Main statements

* `Surface.Wajnryb.Relations.hyperWord_three_sq`: `h ^ 2 = 1`.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

/-- The full twist of five generators from those of the lantern. -/
private theorem braid_six :
    let S : Fin 7 → BraidGroup 8 := fun i => BraidGroup.σ i
    let W := (S 0 * S 1 * S 2) ^ 4
    let k := S 3 * S 4 * S 2 * S 3
    let m := S 1 * S 2 * S 0 * S 1
    (S 0 * S 1 * S 2 * S 3 * S 4) ^ 6 * (S 0 * S 0 * (S 2 * S 2) * (S 4 * S 4)) =
      W * (k * W * k⁻¹) * (m * (k * W * k⁻¹) * m⁻¹) := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

/-- The full twist of seven generators from that of five, a move and a shift. -/
private theorem braid_eight :
    let S : Fin 7 → BraidGroup 8 := fun i => BraidGroup.σ i
    let W := (S 0 * S 1 * S 2) ^ 4
    let k := S 3 * S 4 * S 2 * S 3
    let m := S 1 * S 2 * S 0 * S 1
    let G := S 5 * S 6 * S 4 * S 5
    let U := S 0 * S 1 * S 2 * S 3 * S 4 * S 5 * S 6
    let B := (S 2 * S 3 * S 4 * S 5 * S 6) ^ 6
    U ^ 8 = (S 0 * S 1 * S 2 * S 3 * S 4) ^ 6 * (G * (k * W * k⁻¹) * G⁻¹) *
        (m * (k * W * k⁻¹) * m⁻¹)⁻¹ * B * (S 6 * S 6)⁻¹ * (S 0 * S 0)⁻¹ ∧
      U * U * (S 0 * S 1 * S 2 * S 3 * S 4) ^ 6 = B * (U * U) ∧
      U * U * (S 6 * S 6) = S 0 * S 0 * (U * U) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The full twist of seven generators through the product there and back. -/
private theorem braid_hyper :
    let S : Fin 7 → BraidGroup 8 := fun i => BraidGroup.σ i
    let L := S 5 * S 4 * S 3 * S 2 * S 1 * S 0 * (S 0 * S 1 * S 2 * S 3 * S 4 * S 5)
    (S 0 * S 1 * S 2 * S 3 * S 4 * S 5 * S 6) ^ 8 =
        S 6 * L * S 6 * L * (S 0 * S 1 * S 2 * S 3 * S 4) ^ 6 ∧
      S 6 * L * S 6 * S 5 = S 5 * (S 6 * L * S 6) := by
  refine ⟨?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- Two conjugates of the fourth generator that commute. -/
private theorem braid_other_skip :
    let S : Fin 7 → BraidGroup 8 := fun i => BraidGroup.σ i
    let a := S 2 * S 1 * S 0 * S 0 * S 1 * S 2
    let b := S 4 * S 2
    a * S 3 * a⁻¹ * (b * S 3 * b⁻¹) = b * S 3 * b⁻¹ * (a * S 3 * a⁻¹) := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

/-- The seven twists of the chain in genus three. -/
private def sevenTwists (x : ℕ → G) (i : Fin 7) : G :=
  if i.val < 6 then x (i.val + 1) else lanternWord x 2

namespace Relations

variable (R : Relations 3 x)
include R

/-- The braid homomorphism of the seven twists. -/
private def sevenHom : BraidGroup 8 →* G :=
  BraidGroup.lift (n := 8) (sevenTwists x)
    (fun i j h => by
      have := j.isLt
      by_cases hj : j.val < 6
      · simp only [sevenTwists, show i.val < 6 by omega, hj, if_true]
        exact (R.comm _ _ (by omega) (by omega) (by omega)).eq
      · simp only [sevenTwists, show i.val < 6 by omega, hj, if_true, if_false]
        exact (R.commute_widen (.inl (by omega)) (by omega)).eq)
    (fun i j h => by
      have := j.isLt
      by_cases hj : j.val < 6
      · simp only [sevenTwists, show i.val < 6 by omega, hj, if_true]
        rw [← h]
        exact R.braid (i.val + 1) (by omega) (by omega)
      · simp only [sevenTwists, show i.val < 6 by omega, hj, if_true, if_false,
          show i.val + 1 = 6 by omega]
        exact R.braid_widen)

/-- The braid homomorphism sends the generators to the twists. -/
private theorem sevenHom_σ (i : Fin 7) : R.sevenHom (BraidGroup.σ i) = sevenTwists x i :=
  BraidGroup.lift_σ (n := 8) _ _ _ i

/-- The twist round three holes commutes with the other twists of the lantern and with the other
circle. -/
private theorem commute_widen_circles :
    Commute (lanternWord x 2) (lanternWord x 1) ∧ Commute (lanternWord x 2) (lanternWord x 0) ∧
      Commute (lanternWord x 2) (otherWord x) := by
  have c : ∀ i, i ≤ 5 → Commute (lanternWord x 2) (x i) := fun i hi =>
    (R.commute_widen (.inl hi) (by omega)).symm
  have h1 : Commute (lanternWord x 2) (lanternWord x 1) := by
    have hk : Commute (lanternWord x 2) (skipMover x) :=
      (((c 4 (by omega)).mul_right (c 5 le_rfl)).mul_right (c 3 (by omega))).mul_right
        (c 4 (by omega))
    exact (hk.mul_right (c 0 (by omega))).mul_right hk.inv_right
  refine ⟨h1, ?_, ?_⟩
  · rw [shift_eq_conj_skip]
    have hm := (((c 2 (by omega)).mul_right (c 3 (by omega))).mul_right (c 1 (by omega))).mul_right
      (c 2 (by omega))
    exact (hm.mul_right h1).mul_right hm.inv_right
  · have hj : Commute (lanternWord x 2) (otherMover x) :=
      ((((((c 4 (by omega)).mul_right (c 3 (by omega))).mul_right (c 2 (by omega))).mul_right
        (c 1 (by omega))).mul_right (c 1 (by omega))).mul_right (c 2 (by omega))).mul_right
        (c 3 (by omega)) |>.mul_right (c 4 (by omega))
    exact (hj.mul_right (c 0 (by omega))).mul_right hj.inv_right

/-- The twists round `c 1`, `c 5` and about the other circle commute. -/
private theorem commute_other_skip : Commute (otherWord x) (lanternWord x 1) := by
  set a := x 3 * x 2 * x 1 * x 1 * x 2 * x 3 with ha
  set b := x 5 * x 3 with hb
  have e := congrArg R.sevenHom braid_other_skip
  simp [sevenHom_σ, sevenTwists] at e
  have hab : Commute (a * x 4 * a⁻¹) (b * x 4 * b⁻¹) := by
    simpa [Commute, SemiconjBy, ha, hb, mul_assoc] using e
  have k0 : x 4 * x 0 * (x 4)⁻¹ = (x 0)⁻¹ * x 4 * x 0 :=
    conj_eq_inv_conj_of_braid R.braid_zero.symm
  have c : ∀ i, 1 ≤ i → i ≠ 4 → i ≤ 6 → Commute (x 0) (x i) := fun i hi h hi' =>
    R.comm_zero i hi h (by omega)
  have ca : Commute (x 0) a :=
    (((((c 3 (by omega) (by omega) (by omega)).mul_right (c 2 (by omega) (by omega)
      (by omega))).mul_right (c 1 le_rfl (by omega) (by omega))).mul_right
      (c 1 le_rfl (by omega) (by omega))).mul_right (c 2 (by omega) (by omega)
      (by omega))).mul_right (c 3 (by omega) (by omega) (by omega))
  have cb : Commute (x 0) b :=
    (c 5 (by omega) (by omega) (by omega)).mul_right (c 3 (by omega) (by omega) (by omega))
  have hz : x 4 * (x 0)⁻¹ * (a * x 4 * a⁻¹) * (x 4 * (x 0)⁻¹)⁻¹ = otherWord x := by
    calc _ = x 4 * ((x 0)⁻¹ * a * x 4 * (a⁻¹ * x 0)) * (x 4)⁻¹ := by group
      _ = x 4 * (a * ((x 0)⁻¹ * x 4 * x 0) * a⁻¹) * (x 4)⁻¹ := by
        rw [ca.inv_left.eq, ← ca.inv_right.eq]; group
      _ = _ := by rw [← k0, ha, otherWord, otherMover]; group
  have hs : x 4 * (x 0)⁻¹ * (b * x 4 * b⁻¹) * (x 4 * (x 0)⁻¹)⁻¹ = lanternWord x 1 := by
    calc _ = x 4 * ((x 0)⁻¹ * b * x 4 * (b⁻¹ * x 0)) * (x 4)⁻¹ := by group
      _ = x 4 * (b * ((x 0)⁻¹ * x 4 * x 0) * b⁻¹) * (x 4)⁻¹ := by
        rw [cb.inv_left.eq, ← cb.inv_right.eq]; group
      _ = _ := by
        rw [← k0, hb]
        show _ = skipMover x * x 0 * (skipMover x)⁻¹
        rw [skipMover]
        group
  have h := hab.map (MulAut.conj (x 4 * (x 0)⁻¹)).toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
  rwa [hz, hs] at h

/-- A move of the chain of seven carries the twist round `c 1`, `c 5` to that round `c 3`,
`c 5`. -/
private theorem move_skip :
    x 6 * lanternWord x 2 * x 5 * x 6 * lanternWord x 1 *
      (x 6 * lanternWord x 2 * x 5 * x 6)⁻¹ = lanternWord x 0 := by
  set y := lanternWord x 2
  set p := lanternWord x 1
  set q := lanternWord x 0
  have hl : x 0 * p * q = x 1 * x 3 * x 5 * y := R.lantern
  have hy : ∀ i, i ≤ 5 → Commute (x i) y := fun i hi => R.commute_widen (.inl hi) (by omega)
  have c : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 6 → Commute (x i) (x j) := fun i j hi hij hj =>
    R.comm i j hi hij (by omega)
  have c0 : ∀ i, 1 ≤ i → i ≠ 4 → i ≤ 6 → Commute (x 0) (x i) := fun i hi h hi' =>
    R.comm_zero i hi h (by omega)
  have h5 : Commute (y * x 5) p :=
    (R.commute_widen_circles.1).mul_left (R.commute_skip (by omega) (by omega))
  have hpq : Commute (x 0) (p * q) := by
    have h : Commute (x 0) (x 0 * p * q) := hl ▸ (((c0 1 le_rfl (by omega) (by omega)).mul_right
      (c0 3 (by omega) (by omega) (by omega))).mul_right
      (c0 5 (by omega) (by omega) (by omega))).mul_right (hy 0 (by omega))
    have := (Commute.refl (x 0)).inv_right.mul_right h
    rwa [show (x 0)⁻¹ * (x 0 * p * q) = p * q by group] at this
  have h13 : ∀ i, i = 1 ∨ i = 3 → Commute (x i) (p * q) := fun i hi =>
    (R.commute_skip (by omega) (by omega)).mul_right (R.commute_shift (by omega) (by omega))
  set u := (x 1 * x 3)⁻¹ * x 0 with hu
  have hu6 : Commute u (x 6) :=
    ((c 1 6 le_rfl (by omega) le_rfl).mul_left (c 3 6 (by omega) (by omega) le_rfl)).inv_left
      |>.mul_left (c0 6 (by omega) (by omega) le_rfl)
  have hupq : Commute u (p * q) :=
    ((h13 1 (.inl rfl)).mul_left (h13 3 (.inr rfl))).inv_left.mul_left hpq
  have e : y * x 5 = p * q * u := by
    rw [← hupq.eq, ← (hy 5 le_rfl).eq, hu,
      show (x 1 * x 3)⁻¹ * x 0 * (p * q) = (x 1 * x 3)⁻¹ * (x 0 * p * q) by group, hl]
    group
  have hb : x 6 * p * x 6 = p * x 6 * p := R.braid_skip (by omega)
  have hb' : q * x 6 * q = x 6 * q * x 6 := (R.braid_shift (by omega)).symm
  calc _ = x 6 * (y * x 5 * (x 6 * p * (x 6)⁻¹) * (y * x 5)⁻¹) * (x 6)⁻¹ := by group
    _ = x 6 * ((y * x 5) * p⁻¹ * x 6 * (p * (y * x 5)⁻¹)) * (x 6)⁻¹ := by
      rw [conj_eq_inv_conj_of_braid hb]; group
    _ = x 6 * (p⁻¹ * ((y * x 5) * x 6 * (y * x 5)⁻¹) * p) * (x 6)⁻¹ := by
      rw [h5.inv_right.eq, ← h5.inv_left.eq]; group
    _ = x 6 * (q * (u * x 6 * u⁻¹) * q⁻¹) * (x 6)⁻¹ := by rw [e]; group
    _ = x 6 * ((x 6)⁻¹ * q * x 6) * (x 6)⁻¹ := by
      rw [hu6.eq, mul_inv_cancel_right,
        conj_eq_inv_conj_of_braid hb']
    _ = q := by group

/-- **The word of the involution squares to one in genus three.** -/
theorem hyperWord_three_sq : hyperWord 3 x ^ 2 = 1 := by
  set y := lanternWord x 2 with hy
  set L := x 6 * x 5 * x 4 * x 3 * x 2 * x 1 * (x 1 * x 2 * x 3 * x 4 * x 5 * x 6) with hL
  have hdu : downWord 3 x * upWord 3 x = L := by
    simp [downWord, upWord, hL, List.range', mul_assoc]
  have hLy : Commute L y := by
    rw [← hdu, hy, ← holesWord_three]; exact R.commute_hyper
  have hh : hyperWord 3 x = y * L * y := by
    rw [hyperWord, holesWord_three, ← hdu, ← hy]; group
  obtain ⟨hc1, hc0, hcz⟩ := R.commute_widen_circles
  obtain ⟨b8, b8'⟩ := braid_hyper
  obtain ⟨e8, eσ6, eσ7⟩ := braid_eight
  have f6 := congrArg R.sevenHom braid_six
  have f8 := congrArg R.sevenHom b8
  have fc := congrArg R.sevenHom b8'
  have g8 := congrArg R.sevenHom e8
  have gσ6 := congrArg R.sevenHom eσ6
  have gσ7 := congrArg R.sevenHom eσ7
  simp only [map_mul, map_inv, map_pow, sevenHom_σ, sevenTwists, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, if_true, if_false,
    R.chain, ← hy] at f6 f8 fc g8 gσ6 gσ7
  rw [← hL] at f8 fc
  -- the involution word conjugates `x 0` to the other circle and fixes the seven twists
  have cy : ∀ i, i ≤ 5 → Commute (x i) y := fun i hi => R.commute_widen (.inl hi) (by omega)
  set C := (MulAut.conj (y * L * y)).toMonoidHom with hC
  have hC' : ∀ a, C a = y * L * y * a * (y * L * y)⁻¹ := fun a => rfl
  have fixC : ∀ {a}, Commute (y * L * y) a → C a = a := fun {a} h => by
    rw [hC', h.eq, mul_inv_cancel_right]
  have hx : ∀ i, 1 ≤ i → i ≤ 5 → C (x i) = x i := fun i hi hi' => fixC
    (((cy i hi').symm.mul_left (hdu ▸ R.commute_downWord_mul_upWord hi (by omega))).mul_left
      (cy i hi').symm)
  have hx6 : C (x 6) = x 6 := fixC fc
  have hCy : C y = y := fixC (((Commute.refl y).mul_left hLy).mul_left (Commute.refl y))
  have hC0 : C (x 0) = otherWord x := by
    have hj : L = x 6 * x 5 * otherMover x * (x 5 * x 6) := by
      rw [hL, otherMover]; group
    have h56 : Commute (x 5 * x 6) (x 0) :=
      ((R.comm_zero 5 (by omega) (by omega) (by omega)).symm).mul_left
        (R.comm_zero 6 (by omega) (by omega) (by omega)).symm
    have hz56 : Commute (otherWord x) (x 6 * x 5) :=
      (R.commute_otherWord (by omega) (by omega) le_rfl).mul_right
        (R.commute_otherWord (by omega) (by omega) (by omega))
    calc C (x 0) = y * (L * (y * x 0 * y⁻¹) * L⁻¹) * y⁻¹ := by rw [hC']; group
      _ = y * (x 6 * x 5 * (otherMover x * (x 5 * x 6 * x 0 * (x 5 * x 6)⁻¹) *
            (otherMover x)⁻¹) * (x 6 * x 5)⁻¹) * y⁻¹ := by
        rw [← (cy 0 (by omega)).eq, mul_inv_cancel_right, hj]; group
      _ = y * (x 6 * x 5 * otherWord x * (x 6 * x 5)⁻¹) * y⁻¹ := by
        rw [h56.eq, mul_inv_cancel_right, otherWord]
      _ = _ := by rw [← hz56.eq, mul_inv_cancel_right, hcz.eq, mul_inv_cancel_right]
  set z := otherWord x with hzdef
  set k := x 4 * x 5 * x 3 * x 4 with hk
  set m := x 2 * x 3 * x 1 * x 2 with hm
  have hb1 : lanternWord x 1 = k * x 0 * k⁻¹ := rfl
  have hb2 : lanternWord x 0 = m * (k * x 0 * k⁻¹) * m⁻¹ := shift_eq_conj_skip
  have hCk : C k = k := by simp only [hk, map_mul, hx, le_refl, Nat.reduceLeDiff]
  have hCm : C m = m := by simp only [hm, map_mul, hx, le_refl, Nat.reduceLeDiff]
  have hC1 : C (lanternWord x 1) = k * z * k⁻¹ := by
    rw [hb1]; simp only [map_mul, map_inv, hCk, hC0]
  have hC2 : C (lanternWord x 0) = m * (k * z * k⁻¹) * m⁻¹ := by
    rw [hb2]; simp only [map_mul, map_inv, hCk, hCm, hC0]
  set G' := x 6 * y * x 5 * x 6 with hG'
  have hCG : C G' = G' := by rw [hG']; simp only [map_mul, hx6, hCy, hx 5 (by omega) le_rfl]
  set p := lanternWord x 1 with hp
  set q := lanternWord x 0 with hq
  set p' := k * z * k⁻¹ with hp'
  set q' := m * p' * m⁻¹ with hq'
  have hmove : G' * p * G'⁻¹ = q := R.move_skip
  have hmove' : G' * p' * G'⁻¹ = q' := by
    simpa only [map_mul, map_inv, hCG, hC1, hC2] using congrArg C hmove
  have hl : x 0 * p * q = x 1 * x 3 * x 5 * y := R.lantern
  have hP : z * p' * q' = x 1 * x 3 * x 5 * y := by
    simpa only [map_mul, hC0, hC1, hC2, hCy, hx, le_refl, Nat.reduceLeDiff] using
      congrArg C hl
  have e13 : k * (x 0 * z) * k⁻¹ = p * p' := by rw [hb1, hp']; group
  have e23 : m * (p * p') * m⁻¹ = q * q' := by rw [hb2, hq', hb1]; group
  rw [e13, e23] at f6 g8
  -- the full twist of five is the square of the seventh
  have hzp : Commute z p := R.commute_other_skip
  have hqq : Commute q q' := by
    rw [hb2, hq', hp']
    have h := R.commute_zero_otherWord.map (MulAut.conj (m * k)).toMonoidHom
    simpa [mul_assoc] using h
  set s := x 1 * x 3 * x 5 with hs
  have hqs : Commute q (s * y) :=
    (((R.commute_shift (i := 1) (by omega) (by omega)).symm.mul_right
      (R.commute_shift (i := 3) (by omega) (by omega)).symm).mul_right
      (R.commute_shift (i := 5) (by omega) (by omega)).symm).mul_right hc0.symm
  have hsy : Commute s y := ((cy 1 (by omega)).mul_left (cy 3 (by omega))).mul_left (cy 5 le_rfl)
  have hys : Commute (y * y) (s * s) :=
    (hsy.symm.mul_right hsy.symm).mul_left (hsy.symm.mul_right hsy.symm)
  have hss : s * s = x 1 * x 1 * (x 3 * x 3) * (x 5 * x 5) := by
    have h13 : Commute (x 1) (x 3) := R.comm 1 3 le_rfl le_rfl (by omega)
    have h15 : Commute (x 5) (x 1 * x 3) :=
      (R.comm 1 5 le_rfl (by omega) (by omega)).symm.mul_right
        (R.comm 3 5 (by omega) le_rfl (by omega)).symm
    rw [hs, show x 1 * x 3 * x 5 * (x 1 * x 3 * x 5) = x 1 * x 3 * (x 5 * (x 1 * x 3)) * x 5 by
      group, h15.eq, show x 1 * x 3 * (x 1 * x 3 * x 5) * x 5 =
      x 1 * (x 3 * x 1) * x 3 * (x 5 * x 5) by group, ← h13.eq]
    group
  have hsix : (x 1 * x 2 * x 3 * x 4 * x 5) ^ 6 = y * y := by
    refine mul_right_cancel (b := s * s) ?_
    rw [hys.eq, hss, f6, ← hss]
    calc x 0 * z * (p * p') * (q * q') = x 0 * (z * p) * p' * (q * q') := by group
      _ = x 0 * p * (z * p' * q') * q := by rw [hzp.eq, hqq.eq]; group
      _ = x 0 * p * q * (s * y) := by rw [hP, mul_assoc _ (s * y), ← hqs.eq, ← mul_assoc]
      _ = s * (y * s) * y := by rw [hl]; group
      _ = _ := by rw [← hsy.eq]; group
  -- the full twist of seven is trivial and is the square of the involution word
  rw [hsix] at g8 gσ6 f8
  have hB := mul_right_cancel (gσ6.symm.trans gσ7)
  rw [hB, show G' * (p * p') * G'⁻¹ = (G' * p * G'⁻¹) * (G' * p' * G'⁻¹) by group, hmove, hmove',
    mul_inv_cancel_right] at g8
  have h11 : Commute (y * y) (x 1 * x 1) :=
    ((cy 1 (by omega)).symm.mul_right (cy 1 (by omega)).symm).mul_left
      ((cy 1 (by omega)).symm.mul_right (cy 1 (by omega)).symm)
  rw [h11.eq, mul_inv_cancel_right, mul_inv_cancel] at g8
  rw [g8] at f8
  rw [hh, pow_two, f8]
  calc y * L * y * (y * L * y) = y * L * y * (y * L) * y := by group
    _ = y * L * y * (L * y) * y := by rw [← hLy.eq]
    _ = _ := by group

end Relations

end Surface.Wajnryb
