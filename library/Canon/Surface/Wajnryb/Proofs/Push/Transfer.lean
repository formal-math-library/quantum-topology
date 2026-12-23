/-
The relations of genus `g - 1` in the quotient of the stabiliser of the first curve.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities
import Canon.Surface.Wajnryb.Proofs.Push.CutFamily
import Canon.Surface.Wajnryb.Proofs.Push.Groups
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Cutting along the first curve

Let `W` be a subgroup of a group with Wajnryb's relations in genus `g` and `π` a homomorphism on
`W` that kills the twist about the first curve, the turn `x₂ x₁² x₂` and the push `x₃ x₀⁻¹`. The
images of the cut family satisfy Wajnryb's relations in genus `g - 1`, and the relations of genus
two when `g = 3`. Their hyperelliptic relation uses what `π` kills: the twist round `k + 1` holes
goes to that round `k` holes of the cut surface, and the word of the involution to its namesake.

## Main definitions

* `Surface.Wajnryb.CutData`: what is asked of `W` and `π`.
* `Surface.Wajnryb.cutMember`: the cut family in the group of the first curve.

## Main statements

* `Surface.Wajnryb.CutData.relations`: the relations of genus `g - 1`.
* `Surface.Wajnryb.CutData.isBraidFive_two`, `Surface.Wajnryb.CutData.relations_two`: the
  relations of genus two.
* `Surface.Wajnryb.CutData.map_mem_closure`: the cut family generates the image of the group of
  the first curve.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G]

/-- A subgroup `W` and a homomorphism `π` on it that kills the first twist, the turn and the
first push, with the members `w` of `W` that are the twists of the cut surface. -/
structure CutData (g : ℕ) (x : ℕ → G) {Q : Type*} [Group Q] (W : Subgroup G) (π : W →* Q)
    (w : ℕ → W) : Prop where
  /-- The members are the twists of the cut surface. -/
  coe_eq : ∀ i ≤ 2 * (g - 1), (w i : G) = cutFamily x i
  /-- The first twist is killed. -/
  first : ∃ u : W, (u : G) = x 1 ∧ π u = 1
  /-- The turn is killed. -/
  turn : ∃ u : W, (u : G) = flipWord x ∧ π u = 1
  /-- The first push is killed. -/
  push : ∃ u : W, (u : G) = x 3 * (x 0)⁻¹ ∧ π u = 1

/-- The graph of a homomorphism on a subgroup. -/
def subgroupGraph {Q : Type*} [Group Q] (W : Subgroup G) (π : W →* Q) : Subgroup (G × Q) :=
  (W.subtype.prod π).range

/-- The graph is that of a function. -/
theorem subgroupGraph_unique {Q : Type*} [Group Q] {W : Subgroup G} {π : W →* Q} {u v : G}
    {p q : Q} (hu : (u, p) ∈ subgroupGraph W π) (hv : (v, q) ∈ subgroupGraph W π) (h : u = v) :
    p = q := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  simp only [MonoidHom.prod_apply, Prod.mk.injEq, Subgroup.coe_subtype] at ha hb
  obtain ⟨ha1, rfl⟩ := ha
  obtain ⟨hb1, rfl⟩ := hb
  rw [Subtype.ext (ha1.trans (h.trans hb1.symm))]

/-- The graph contains the pair of widenings of pairs that it contains. -/
theorem widenMover_mem_graph {Q : Type*} [Group Q] {W : Subgroup G} {π : W →* Q} {y : ℕ → G}
    {z : ℕ → Q} (h : ∀ a ≤ 6, (y a, z a) ∈ subgroupGraph W π) :
    (widenMover y, widenMover z) ∈ subgroupGraph W π := by
  have m : ∀ {u v : G} {p q : Q}, (u, p) ∈ subgroupGraph W π → (v, q) ∈ subgroupGraph W π →
      (u * v, p * q) ∈ subgroupGraph W π := fun hu hv => mul_mem hu hv
  have i : ∀ {u : G} {p : Q}, (u, p) ∈ subgroupGraph W π →
      (u⁻¹, p⁻¹) ∈ subgroupGraph W π := fun hu => inv_mem hu
  simp only [widenMover]
  repeat (first | exact h _ (by omega) | exact i (h _ (by omega)) | refine m ?_ ?_)

private theorem braid_skip :
    let k := (BraidGroup.σ 1 : BraidGroup 4) * BraidGroup.σ 2 * BraidGroup.σ 0 * BraidGroup.σ 1
    k * BraidGroup.σ 0 = BraidGroup.σ 2 * k := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

private theorem braid_five :
    let S : Fin 5 → BraidGroup 6 := fun i => BraidGroup.σ i
    let V := S 4 * S 3 * S 2 * S 1 * S 0 * S 0 * S 1 * S 2 * S 3 * S 4
    (S 0 * S 1 * S 2 * S 3 * S 4) ^ 6 = (S 0 * S 1 * S 2 * S 3) ^ 5 * V ∧
      (S 0 * S 1 * S 2 * S 3) ^ 5 =
        (S 0 * S 1 * S 2) ^ 4 * (S 3 * S 2 * S 1 * S 0 * S 0 * S 1 * S 2 * S 3) ∧
      V * S 0 = S 0 * V ∧ V * S 1 = S 1 * V ∧ V * S 2 = S 2 * V ∧ V * S 3 = S 3 * V := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The braid homomorphism of the third to the fifth member of the chain. -/
private def skipHom {g : ℕ} {x : ℕ → G} (R : Relations g x) : BraidGroup 4 →* G :=
  BraidGroup.lift (fun i : Fin 3 => x (3 + i.val))
    (fun i j h => (R.comm _ _ (by omega) (by omega) (by have := R.three_le; omega)).eq)
    (fun i j h => by
      have := R.three_le
      show x (3 + i.val) * x (3 + j.val) * x (3 + i.val) = _
      rw [← h]
      exact R.braid (3 + i.val) (by omega) (by omega))

namespace CutData

variable {g : ℕ} {x : ℕ → G} {Q : Type*} [Group Q] {W : Subgroup G} {π : W →* Q} {w : ℕ → W}
  (C : CutData g x W π w) (R : Relations g x)
include C

/-- The members of the cut family go to their images. -/
theorem mem_graph {i : ℕ} (hi : i ≤ 2 * (g - 1)) :
    (cutFamily x i, π (w i)) ∈ subgroupGraph W π :=
  ⟨w i, Prod.ext (C.coe_eq i hi) rfl⟩

/-- The first twist goes to `1`. -/
theorem first_mem_graph : (x 1, (1 : Q)) ∈ subgroupGraph W π := by
  obtain ⟨u, hu, hu1⟩ := C.first
  exact ⟨u, Prod.ext hu hu1⟩

include R

/-- The extra generator goes where the third twist does. -/
theorem zero_mem_graph : (x 0, π (w 1)) ∈ subgroupGraph W π := by
  obtain ⟨u, hu, hu1⟩ := C.push
  have := R.three_le
  refine ⟨u⁻¹ * w 1, Prod.ext ?_ ?_⟩
  · simp [hu, C.coe_eq 1 (by omega), cutFamily]
  · simp [hu1]

/-- The twist round three holes goes where the lantern twist does. -/
theorem three_mem_graph : (holesWord x 3, π (w 0)) ∈ subgroupGraph W π := by
  have := R.three_le
  have g1 := C.first_mem_graph
  have g3 : (x 3, π (w 1)) ∈ subgroupGraph W π := C.mem_graph (i := 1) (by omega)
  have g4 : (x 4, π (w 2)) ∈ subgroupGraph W π := C.mem_graph (i := 2) (by omega)
  have g5 : (x 5, π (w 3)) ∈ subgroupGraph W π := C.mem_graph (i := 3) (by omega)
  have ge : (lanternWord x 0, π (w 0)) ∈ subgroupGraph W π := C.mem_graph (i := 0) (by omega)
  have hs : (skipMover x, π (w 2) * π (w 3) * π (w 1) * π (w 2)) ∈ subgroupGraph W π :=
    mul_mem (mul_mem (mul_mem g4 g5) g3) g4
  have e : skipMover x * x 3 = x 5 * skipMover x := by
    have h := congrArg (skipHom R) braid_skip
    simp [skipHom, map_mul] at h
    simpa [skipMover, ← mul_assoc] using h
  have eQ : π (w 2) * π (w 3) * π (w 1) * π (w 2) * π (w 1) *
      (π (w 2) * π (w 3) * π (w 1) * π (w 2))⁻¹ = π (w 3) :=
    mul_inv_eq_iff_eq_mul.2 (subgroupGraph_unique (mul_mem hs g3) (mul_mem g5 hs) e)
  have gl : (lanternWord x 1, π (w 3)) ∈ subgroupGraph W π := by
    rw [← eQ]
    exact mul_mem (mul_mem hs (C.zero_mem_graph R)) (inv_mem hs)
  have e2 : holesWord x 3 =
      (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) := by
    rw [holesWord_three, R.lantern]; group
  rw [e2]
  simpa [mul_assoc] using mul_mem (inv_mem (mul_mem (mul_mem g1 g3) g5))
    (mul_mem (mul_mem (C.zero_mem_graph R) gl) ge)

/-- The twists round the first holes go to those of one hole fewer. -/
theorem holesWord_mem_graph : ∀ {k : ℕ}, k + 1 ≤ g →
    (holesWord x (k + 1), holesWord (fun i => π (w i)) k) ∈ subgroupGraph W π
  | 0, _ => by simpa [holesWord] using C.first_mem_graph
  | 1, _ => by simpa [holesWord] using C.zero_mem_graph R
  | 2, _ => by simpa [holesWord] using C.three_mem_graph R
  | k + 3, hk => by
    have h1 := holesWord_mem_graph (k := k + 2) (by omega)
    have h0 := holesWord_mem_graph (k := k + 1) (by omega)
    have hm : (widenMover (fun a => if a = 0 then holesWord x (k + 1 + 2) else if a = 1 then
          holesWord x (k + 1 + 1) else x (2 * (k + 1) + a)),
        widenMover (fun a => if a = 0 then holesWord (fun i => π (w i)) (k + 2) else if a = 1 then
          holesWord (fun i => π (w i)) (k + 1) else π (w (2 * k + a)))) ∈ subgroupGraph W π := by
      refine widenMover_mem_graph fun a ha => ?_
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · exact h1
        · exact h0
      · have hmem := C.mem_graph (i := 2 * k + a) (by omega)
        simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, if_false]
        rw [cutFamily, if_neg (by omega)] at hmem
        rwa [show 2 * (k + 1) + a = 2 * k + a + 2 by omega]
    exact mul_mem (mul_mem hm h1) (inv_mem hm)

/-- The word of the involution goes to that of the cut surface. -/
theorem hyperWord_mem_graph :
    (hyperWord g x, hyperWord (g - 1) (fun i => π (w i))) ∈ subgroupGraph W π := by
  have := R.three_le
  obtain ⟨u, hu, hu1⟩ := C.turn
  have gf : (x 2 * x 1 * x 1 * x 2, (1 : Q)) ∈ subgroupGraph W π := ⟨u, Prod.ext hu hu1⟩
  have hlist : ∀ l : List ℕ, (∀ i ∈ l, i ≤ 2 * (g - 1)) →
      ((l.map (cutFamily x)).prod, (l.map fun i => π (w i)).prod) ∈ subgroupGraph W π := by
    intro l hl
    induction l with
    | nil => exact one_mem _
    | cons a l ih =>
      simpa using mul_mem (C.mem_graph (hl a (by simp))) (ih fun i hi => hl i (by simp [hi]))
  have hup := hlist (List.range' 1 (2 * (g - 1))) fun i hi => by
    have := List.mem_range'_1.1 hi; omega
  have hdown := hlist (List.range' 1 (2 * (g - 1))).reverse fun i hi => by
    have := List.mem_range'_1.1 (List.mem_reverse.1 hi); omega
  simp only [List.map_reverse] at hdown
  have hsplit : (List.range' 1 (2 * g)).map x =
      x 1 :: x 2 :: (List.range' 1 (2 * (g - 1))).map (cutFamily x) := by
    rw [show 2 * g = 2 * (g - 1) + 1 + 1 by omega, List.range'_succ, List.range'_succ]
    simp only [List.map_cons, List.range'_eq_map_range, List.map_map]
    refine congrArg (fun l => x 1 :: x 2 :: l) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, cutFamily]
    rw [if_neg (by omega)]
    congr 1
    omega
  have hk := C.holesWord_mem_graph R (k := g - 1) (by omega)
  rw [show g - 1 + 1 = g by omega] at hk
  have e : hyperWord g x = holesWord x g *
      (((List.range' 1 (2 * (g - 1))).map (cutFamily x)).reverse.prod *
        (x 2 * x 1 * x 1 * x 2) * ((List.range' 1 (2 * (g - 1))).map (cutFamily x)).prod) *
      holesWord x g := by
    simp only [hyperWord, downWord, upWord, hsplit]
    simp [mul_assoc]
  rw [e]
  simpa [hyperWord, downWord, upWord, mul_assoc] using
    mul_mem (mul_mem hk (mul_mem (mul_mem hdown gf) hup)) hk

/-- The hyperelliptic relation of the cut family. -/
theorem commute_hyperWord : Commute (hyperWord (g - 1) fun i => π (w i))
    (holesWord (fun i => π (w i)) (g - 1)) := by
  have := R.three_le
  have hk := C.holesWord_mem_graph R (k := g - 1) (by omega)
  rw [show g - 1 + 1 = g by omega] at hk
  exact subgroupGraph_unique (mul_mem (C.hyperWord_mem_graph R) hk)
    (mul_mem hk (C.hyperWord_mem_graph R)) R.hyper.eq

/-- The three-chain relation of the images. -/
theorem map_chain :
    (π (w 1) * π (w 2) * π (w 3)) ^ 4 = π (w 0) * otherWord (fun i => π (w i)) := by
  have := R.three_le
  have m : ∀ i ≤ 4, (cutFamily x i, π (w i)) ∈ subgroupGraph W π := fun i hi =>
    C.mem_graph (by omega)
  have hj : (otherMover (cutFamily x), otherMover fun i => π (w i)) ∈ subgroupGraph W π :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (m 4 le_rfl) (m 3 (by omega)))
      (m 2 (by omega))) (m 1 (by omega))) (m 1 (by omega))) (m 2 (by omega))) (m 3 (by omega)))
      (m 4 le_rfl)
  exact subgroupGraph_unique
    (pow_mem (mul_mem (mul_mem (m 1 (by omega)) (m 2 (by omega))) (m 3 (by omega))) 4)
    (mul_mem (m 0 (by omega)) (mul_mem (mul_mem hj (m 0 (by omega))) (inv_mem hj)))
    R.cutFamily_chain

/-- The lantern relation of the images. -/
theorem map_lantern (hg : 4 ≤ g) :
    let z := fun i => π (w i)
    z 0 * lanternWord z 1 * lanternWord z 0 = z 1 * z 3 * z 5 * lanternWord z 2 := by
  intro z
  have m : ∀ i ≤ 6, (cutFamily x i, π (w i)) ∈ subgroupGraph W π := fun i hi =>
    C.mem_graph (by omega)
  have hs : (skipMover (cutFamily x), skipMover z) ∈ subgroupGraph W π :=
    mul_mem (mul_mem (mul_mem (m 4 (by omega)) (m 5 (by omega))) (m 3 (by omega)))
      (m 4 (by omega))
  have ht : (shiftMover (cutFamily x), shiftMover z) ∈ subgroupGraph W π :=
    mul_mem (mul_mem (mul_mem (mul_mem (m 2 (by omega)) (m 3 (by omega))) (m 1 (by omega)))
      (m 2 (by omega))) hs
  have hw : (widenMover (cutFamily x), widenMover z) ∈ subgroupGraph W π :=
    widenMover_mem_graph m
  have hl : ∀ {u : G} {p : Q}, (u, p) ∈ subgroupGraph W π →
      (u * cutFamily x 0 * u⁻¹, p * z 0 * p⁻¹) ∈ subgroupGraph W π := fun hu =>
    mul_mem (mul_mem hu (m 0 (by omega))) (inv_mem hu)
  exact subgroupGraph_unique (mul_mem (mul_mem (m 0 (by omega)) (hl hs)) (hl ht))
    (mul_mem (mul_mem (mul_mem (m 1 (by omega)) (m 3 (by omega))) (m 5 (by omega))) (hl hw))
    (R.cutFamily_lantern hg)

omit R in
/-- The images commute where the cut family does. -/
theorem map_commute {i j : ℕ} (hi : i ≤ 2 * (g - 1)) (hj : j ≤ 2 * (g - 1))
    (h : Commute (cutFamily x i) (cutFamily x j)) : Commute (π (w i)) (π (w j)) :=
  subgroupGraph_unique (mul_mem (C.mem_graph hi) (C.mem_graph hj))
    (mul_mem (C.mem_graph hj) (C.mem_graph hi)) h.eq

omit R in
/-- The images braid where the cut family does. -/
theorem map_braid {i j : ℕ} (hi : i ≤ 2 * (g - 1)) (hj : j ≤ 2 * (g - 1))
    (h : cutFamily x i * cutFamily x j * cutFamily x i =
      cutFamily x j * cutFamily x i * cutFamily x j) :
    π (w i) * π (w j) * π (w i) = π (w j) * π (w i) * π (w j) :=
  subgroupGraph_unique (mul_mem (mul_mem (C.mem_graph hi) (C.mem_graph hj)) (C.mem_graph hi))
    (mul_mem (mul_mem (C.mem_graph hj) (C.mem_graph hi)) (C.mem_graph hj)) h

/-- **The relations of genus `g - 1`.** -/
theorem relations (hg : 4 ≤ g) : Relations (g - 1) fun i => π (w i) where
  three_le := by omega
  braid _ hi hi' := C.map_braid (by omega) hi' (R.cutFamily_braid hi hi')
  comm _ _ hi hij hj := C.map_commute (by omega) hj (R.cutFamily_comm hi hij hj)
  braid_zero := C.map_braid (Nat.zero_le _) (by omega) R.cutFamily_braid_zero
  comm_zero _ hi hi4 hig :=
    C.map_commute (Nat.zero_le _) hig (R.cutFamily_comm_zero hi hi4 hig)
  chain := C.map_chain R
  lantern := C.map_lantern R hg
  hyper := C.commute_hyperWord R

/-- In genus three the images form a chain of five. -/
theorem isBraidFive_two (hg : g = 3) :
    IsBraidFive ![π (w 1), π (w 2), π (w 3), π (w 4), π (w 0)] := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first
        | exact (C.map_commute (by omega) (by omega)
            (R.cutFamily_comm (by omega) (by omega) (by omega))).eq
        | exact (C.map_commute (by omega) (by omega)
            (R.cutFamily_comm_zero (by omega) (by omega) (by omega))).symm.eq
  · fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first
        | exact C.map_braid (by omega) (by omega) (R.cutFamily_braid (by omega) (by omega))
        | exact (C.map_braid (by omega) (by omega) R.cutFamily_braid_zero).symm

/-- **The relations of genus two**: the chain relation, and the square and a commutator of the
word of the involution, given the square of the word of the involution of genus three. -/
theorem relations_two (hg : g = 3) (h2 : hyperWord g x ^ 2 = 1) :
    let a := ![π (w 1), π (w 2), π (w 3), π (w 4), π (w 0)]
    let h := a 0 * a 1 * a 2 * a 3 * a 4 * a 4 * a 3 * a 2 * a 1 * a 0
    (a 0 * a 1 * a 2 * a 3 * a 4) ^ 6 = 1 ∧ h ^ 2 = 1 ∧ Commute h (a 0) := by
  intro a h
  have B := C.isBraidFive_two R hg
  have hchain := C.map_chain R
  have hH2 : hyperWord (g - 1) (fun i => π (w i)) ^ 2 = 1 :=
    subgroupGraph_unique (pow_mem (C.hyperWord_mem_graph R) 2) (one_mem _) h2
  have hcomm := C.commute_hyperWord R
  subst hg
  set J := a 3 * a 2 * a 1 * a 0 * a 0 * a 1 * a 2 * a 3 with hJ
  set V := a 4 * a 3 * a 2 * a 1 * a 0 * a 0 * a 1 * a 2 * a 3 * a 4 with hV
  have hyp : hyperWord (3 - 1) (fun i => π (w i)) = V := by
    simp [hyperWord, downWord, upWord, holesWord, List.range', hV, a, mul_assoc]
  have hh : holesWord (fun i => π (w i)) (3 - 1) = a 4 := by simp [holesWord, a]
  rw [hyp] at hH2
  rw [hyp, hh] at hcomm
  have hVJ : V = a 4 * J * a 4 := by simp [hV, hJ, mul_assoc]
  have hJ4 : Commute J (a 4) := by
    have e := hcomm.eq
    rw [hVJ] at e
    simp only [mul_assoc] at e
    exact mul_right_cancel (b := a 4) (by simpa [mul_assoc] using mul_left_cancel e)
  have hz : otherWord (fun i => π (w i)) = a 4 := by
    rw [otherWord, show otherMover (fun i => π (w i)) = J by simp [otherMover, hJ, a]]
    exact mul_inv_eq_iff_eq_mul.2 hJ4.eq
  rw [hz] at hchain
  obtain ⟨b6, b5, b0, b1, b2, b3⟩ := braid_five
  let f := BraidGroup.lift (n := 6) a B.1 B.2
  have hf : ∀ i : Fin 5, f (BraidGroup.σ i) = a i := fun i =>
    BraidGroup.lift_σ (n := 6) _ _ _ i
  have hcV : ∀ i : Fin 5, Commute V (a i) := by
    intro i
    fin_cases i
    · have e := congrArg f b0
      simp only [map_mul, hf] at e
      exact e
    · have e := congrArg f b1
      simp only [map_mul, hf] at e
      exact e
    · have e := congrArg f b2
      simp only [map_mul, hf] at e
      exact e
    · have e := congrArg f b3
      simp only [map_mul, hf] at e
      exact e
    · exact hcomm
  have hhV : h = V := by
    set A := a 0 * a 1 * a 2 * a 3 * a 4 with hA
    have hAc : Commute V A :=
      ((((hcV 0).mul_right (hcV 1)).mul_right (hcV 2)).mul_right (hcV 3)).mul_right (hcV 4)
    calc h = A * V * A⁻¹ := by simp [h, hA, hV, mul_assoc]
      _ = V := by rw [← hAc.eq, mul_inv_cancel_right]
  refine ⟨?_, by rw [hhV]; exact hH2, by rw [hhV]; exact hcV 0⟩
  have h4 : (a 0 * a 1 * a 2) ^ 4 = a 4 * a 4 := by simpa [a] using hchain
  have e6 := congrArg f b6
  have e5 := congrArg f b5
  simp only [map_mul, map_pow, hf] at e6 e5
  calc (a 0 * a 1 * a 2 * a 3 * a 4) ^ 6 = (a 0 * a 1 * a 2) ^ 4 * J * V := by
        rw [e6, e5]
    _ = a 4 * J * a 4 * V := by
      rw [h4, mul_assoc (a 4) J, hJ4.eq]
      simp only [mul_assoc]
    _ = V * V := congrArg (fun y => y * V) hVJ.symm
    _ = 1 := by rw [← pow_two, hH2]

/-- The images of the cut family generate the image of the group of the first curve. -/
theorem map_mem_closure (u : W) (hu : (u : G) ∈ curveGroup g x) :
    π u ∈ Subgroup.closure ((fun i => π (w i)) '' Set.Iic (2 * (g - 1))) := by
  have := R.three_le
  set K := Subgroup.closure ((fun i => π (w i)) '' Set.Iic (2 * (g - 1))) with hK
  have hmem : ∀ i ≤ 2 * (g - 1), π (w i) ∈ K := fun i hi =>
    Subgroup.subset_closure ⟨i, hi, rfl⟩
  obtain ⟨f, hf, hf1⟩ := C.turn
  have gf : (flipWord x, (1 : Q)) ∈ subgroupGraph W π := ⟨f, Prod.ext hf hf1⟩
  suffices ∀ v ∈ curveGroup g x, ∃ q ∈ K, (v, q) ∈ subgroupGraph W π by
    obtain ⟨q, hq, hm⟩ := this u hu
    rwa [subgroupGraph_unique (⟨u, rfl⟩ : ((u : G), π u) ∈ subgroupGraph W π) hm rfl]
  intro v hv
  induction hv using Subgroup.closure_induction with
  | one => exact ⟨1, K.one_mem, one_mem _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, hp, hp'⟩ := ha
    obtain ⟨q, hq, hq'⟩ := hb
    exact ⟨p * q, K.mul_mem hp hq, mul_mem hp' hq'⟩
  | inv a _ ha =>
    obtain ⟨p, hp, hp'⟩ := ha
    exact ⟨p⁻¹, K.inv_mem hp, inv_mem hp'⟩
  | mem a ha =>
    have g3 : (x 3, π (w 1)) ∈ subgroupGraph W π := C.mem_graph (i := 1) (by omega)
    have g4 : (x 4, π (w 2)) ∈ subgroupGraph W π := C.mem_graph (i := 2) (by omega)
    rcases ha with rfl | (rfl | rfl | rfl | rfl) | ⟨i, ⟨hi, hig⟩, rfl⟩
    · exact ⟨1, K.one_mem, gf⟩
    · exact ⟨1, K.one_mem, C.first_mem_graph⟩
    · exact ⟨_, hmem 1 (by omega), C.zero_mem_graph R⟩
    · have hj := mul_mem (mul_mem (mul_mem (mul_mem g4 g3) gf) g3) g4
      have hJ := K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (hmem 2 (by omega))
        (hmem 1 (by omega))) K.one_mem) (hmem 1 (by omega))) (hmem 2 (by omega))
      refine ⟨_, K.mul_mem (K.mul_mem hJ (hmem 1 (by omega))) (K.inv_mem hJ), ?_⟩
      rw [otherWord, show otherMover x = x 4 * x 3 * flipWord x * x 3 * x 4 by
        simp [otherMover, flipWord, mul_assoc]]
      exact mul_mem (mul_mem hj (C.zero_mem_graph R)) (inv_mem hj)
    · exact ⟨_, hmem 0 (Nat.zero_le _), C.mem_graph (Nat.zero_le _)⟩
    · refine ⟨_, hmem (i - 2) (by omega), ?_⟩
      have hm := C.mem_graph (i := i - 2) (by omega)
      rw [cutFamily, if_neg (by omega)] at hm
      rwa [show i - 2 + 2 = i by omega] at hm

end CutData

/-- The members of the cut family fix the first curve. -/
theorem cutFamily_mem_curveGroup {g : ℕ} {x : ℕ → G} {i : ℕ} (hi : i ≤ 2 * (g - 1)) :
    cutFamily x i ∈ curveGroup g x := by
  refine keepGroup_le_curveGroup ?_
  rcases eq_or_ne i 0 with rfl | h0
  · exact lanternWord_zero_mem_keepGroup
  · simpa [cutFamily, h0] using mem_keepGroup (x := x) (show 3 ≤ i + 2 by omega)
      (show i + 2 ≤ 2 * g by omega)

/-- The cut family in the group of the first curve, continued by `1`. -/
def cutMember (g : ℕ) (x : ℕ → G) (i : ℕ) : curveGroup g x :=
  if h : i ≤ 2 * (g - 1) then ⟨cutFamily x i, cutFamily_mem_curveGroup h⟩ else 1

/-- A homomorphism on the group of the first curve killing the three elements gives the data. -/
theorem cutData_curveGroup {g : ℕ} {x : ℕ → G} (R : Relations g x) {Q : Type*} [Group Q]
    (π : curveGroup g x →* Q)
    (h1 : π ⟨x 1, keepGroup_le_curveGroup one_mem_keepGroup⟩ = 1)
    (hf : π ⟨flipWord x, flipWord_mem_curveGroup⟩ = 1)
    (hp : π ⟨x 3 * (x 0)⁻¹, keepGroup_le_curveGroup (mul_mem (mem_keepGroup le_rfl
      (by have := R.three_le; omega)) (inv_mem zero_mem_keepGroup))⟩ = 1) :
    CutData g x (curveGroup g x) π (cutMember g x) :=
  ⟨fun _ hi => by rw [cutMember, dif_pos hi], ⟨_, rfl, h1⟩, ⟨_, rfl, hf⟩, ⟨_, rfl, hp⟩⟩

end Surface.Wajnryb
