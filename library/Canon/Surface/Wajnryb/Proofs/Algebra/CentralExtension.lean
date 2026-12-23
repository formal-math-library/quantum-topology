/-
Wajnryb's relations lifted to a central extension.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.CommutatorPairing
import Canon.Surface.Wajnryb.Proofs.Push.Complete
import Canon.Surface.Wajnryb.Proofs.Push.HolesBraid

/-!
# Wajnryb's relations in a central extension

Let `x` satisfy Wajnryb's relations in genus `g ≥ 3` in a group `G` and let `p : E →* G` be
surjective with central kernel.  The lifts can be chosen so that the braid relations of
neighbours and the lantern relation hold exactly.  Then the lifts of disjoint generators all
have one commutator, which is its own inverse and is trivial for `g ≥ 4`, and the hyperelliptic
relation holds exactly; only the chain relation can fail.  This is the argument of Korkmaz and
Stipsicz for the second homology of mapping class groups.

## Main definitions

* `Surface.Wajnryb.IsNormalLift`: such lifts.

## Main statements

* `Surface.Wajnryb.Relations.exists_isNormalLift`: they exist.
* `Surface.Wajnryb.IsNormalLift.commutator_eq`: one commutator for all disjoint pairs.
* `Surface.Wajnryb.IsNormalLift.pairClass_mul_self`,
  `Surface.Wajnryb.IsNormalLift.pairClass_eq_one`: its order.
* `Surface.Wajnryb.IsNormalLift.commute_hyper`: the hyperelliptic relation holds.
-/

open scoped commutatorElement
open MonoidHom

namespace Surface.Wajnryb

variable {G E : Type*} [Group G] [Group E] {g : ℕ} {p : E →* G} {x : ℕ → G} {X : ℕ → E}

/-- The family `X` lifts `x` along `p` and satisfies the braid relations of neighbours and the
lantern relation. -/
structure IsNormalLift (g : ℕ) (p : E →* G) (x : ℕ → G) (X : ℕ → E) : Prop where
  /-- The members lift the generators. -/
  map : ∀ i, i ≤ 2 * g → p (X i) = x i
  /-- Neighbours in the chain braid. -/
  braid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g → X i * X (i + 1) * X i = X (i + 1) * X i * X (i + 1)
  /-- The extra generator braids with the fourth. -/
  braid_zero : X 0 * X 4 * X 0 = X 4 * X 0 * X 4
  /-- The lantern relation. -/
  lantern : X 0 * lanternWord X 1 * lanternWord X 0 = X 1 * X 3 * X 5 * lanternWord X 2

/-- The lantern words depend only on the generators up to `6`. -/
theorem lanternWord_congr {X' : ℕ → E} (h : ∀ i, i ≤ 6 → X' i = X i) (k : Fin 3) :
    lanternWord X' k = lanternWord X k := by
  fin_cases k <;>
    simp [lanternWord, shiftMover, skipMover, widenMover, h 0, h 1, h 2, h 3, h 4, h 5, h 6]

/-- The products along the chain depend only on the generators up to `2 g`. -/
theorem upWord_congr {X : ℕ → G} (h : ∀ i, i ≤ 2 * g → X i = x i) : upWord g X = upWord g x := by
  unfold upWord
  congr 1
  refine List.map_congr_left fun i hi => h i ?_
  have := List.mem_range'_1.1 hi
  omega

/-- The products down the chain depend only on the generators up to `2 g`. -/
theorem downWord_congr {X : ℕ → G} (h : ∀ i, i ≤ 2 * g → X i = x i) :
    downWord g X = downWord g x := by
  unfold downWord
  congr 2
  refine List.map_congr_left fun i hi => h i ?_
  have := List.mem_range'_1.1 hi
  omega

/-- The word of the involution depends only on the generators up to `2 g`. -/
theorem hyperWord_congr {X : ℕ → G} (h : ∀ i, i ≤ 2 * g → X i = x i) :
    hyperWord g X = hyperWord g x := by
  simp only [hyperWord, upWord_congr h, downWord_congr h, holesWord_congr h le_rfl]

/-- Being a normal lift depends only on the generators up to `2 g`. -/
theorem IsNormalLift.congr (L : IsNormalLift g p x X) (hg : 3 ≤ g) {X' : ℕ → E}
    (h : ∀ i, i ≤ 2 * g → X' i = X i) : IsNormalLift g p x X' := by
  refine ⟨fun i hi => by rw [h i hi, L.map i hi], fun i hi hi' => ?_, ?_, ?_⟩
  · rw [h i (by omega), h (i + 1) hi', L.braid i hi hi']
  · rw [h 0 (by omega), h 4 (by omega), L.braid_zero]
  · simp only [lanternWord_congr fun i hi => h i (by omega), h 0 (Nat.zero_le _),
      h 1 (by omega), h 3 (by omega), h 5 (by omega)]
    exact L.lantern

namespace Relations

variable (R : Relations g x)
include R

/-- **Normal lifts exist.** -/
theorem exists_isNormalLift (hs : Function.Surjective p) (hp : p.ker ≤ Subgroup.center E) :
    ∃ X, IsNormalLift g p x X := by
  have hg := R.three_le
  choose Y hY using fun i => hs (x i)
  have key : ∀ {a b : E}, p a * p b * p a = p b * p a * p b →
      ∃ b', p b' = p b ∧ a * b' * a = b' * a * b' := fun {a b} h => by
    have hz : p (a * b * a * (b * a * b)⁻¹) = 1 := by simp [h]
    have hc := commute_of_map_eq_one hp hz
    set z := a * b * a * (b * a * b)⁻¹ with hdef
    refine ⟨z * b, by rw [map_mul, hz, one_mul], ?_⟩
    calc a * (z * b) * a = z * (a * b * a) := by
          rw [← mul_assoc a z b, ← (hc a).eq]; group
      _ = z * z * (b * a * b) := by rw [hdef]; group
      _ = z * (b * a) * (z * b) := by
          rw [show z * (b * a) * (z * b) = z * ((b * a) * z) * b by group, ← (hc (b * a)).eq]
          group
      _ = z * b * a * (z * b) := by group
  classical
  let next : ℕ → E → E := fun i a =>
    if h : p a * p (Y i) * p a = p (Y i) * p a * p (Y i) then (key h).choose else Y i
  let C : ℕ → E := Nat.rec (Y 1) fun i a => next (i + 2) a
  have hC : ∀ i, i + 1 ≤ 2 * g → p (C i) = x (i + 1) := fun i hi => by
    induction i with
    | zero => exact hY 1
    | succ i ih =>
      have hb : p (C i) * p (Y (i + 2)) * p (C i) = p (Y (i + 2)) * p (C i) * p (Y (i + 2)) := by
        rw [ih (by omega), hY]; exact R.braid (i + 1) (by omega) hi
      show p (next (i + 2) (C i)) = x (i + 2)
      simp only [next, dif_pos hb]
      rw [(key hb).choose_spec.1, hY]
  have hCb : ∀ i, i + 2 ≤ 2 * g → C i * C (i + 1) * C i = C (i + 1) * C i * C (i + 1) :=
    fun i hi => by
    have hb : p (C i) * p (Y (i + 2)) * p (C i) = p (Y (i + 2)) * p (C i) * p (Y (i + 2)) := by
      rw [hC i (by omega), hY]; exact R.braid (i + 1) (by omega) hi
    show C i * next (i + 2) (C i) * C i = _
    rw [show C (i + 1) = next (i + 2) (C i) from rfl]
    simp only [next, dif_pos hb]
    exact (key hb).choose_spec.2
  obtain ⟨A, hA, hA'⟩ := key (a := C 3) (b := Y 0) (by
    rw [hC 3 (by omega), hY]; exact R.braid_zero.symm)
  let Z : ℕ → E := fun i => if i = 0 then A else C (i - 1)
  have hZ : ∀ i, i ≤ 2 * g → p (Z i) = x i := fun i hi => by
    rcases i with _ | i
    · simpa [Z, hY] using hA
    · simpa [Z] using hC i hi
  set w := Z 0 * lanternWord Z 1 * lanternWord Z 0 *
    (Z 1 * Z 3 * Z 5 * lanternWord Z 2)⁻¹ with hw
  have hw1 : p w = 1 := by
    have e : ∀ k, lanternWord (p ∘ Z) k = lanternWord x k := fun k =>
      lanternWord_congr (fun i hi => hZ i (by omega)) k
    simp only [hw, map_mul, map_inv, map_lanternWord, e, hZ 0 (Nat.zero_le _), hZ 1 (by omega),
      hZ 3 (by omega), hZ 5 (by omega)]
    rw [← R.lantern]
    group
  have hc := commute_of_map_eq_one hp hw1
  have three : ∀ a b c : E, w * a * (w * b) * (w * c) = w * w * w * (a * b * c) := fun a b c => by
    rw [show w * a * (w * b) * (w * c) = w * (a * w) * b * (w * c) by group, ← (hc a).eq,
      show w * (w * a) * b * (w * c) = w * w * (a * b * w) * c by group, ← (hc (a * b)).eq]
    group
  refine ⟨fun i => w * Z i, fun i hi => by simp [hw1, hZ i hi], fun i hi hi' => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [three, three]
    exact congrArg (w * w * w * ·) (hCb j (by omega))
  · rw [three, three]
    exact congrArg (w * w * w * ·) hA'.symm
  · have hf : ∀ i, p (w * Z i) = p (Z i) := fun i => by rw [map_mul, hw1, one_mul]
    have conjw : ∀ m m' : E, p m' = p m → m' * (w * Z 0) * m'⁻¹ = w * (m * Z 0 * m⁻¹) :=
      fun m m' h => by
        rw [conj_eq_of_map_eq hp h, ← mul_assoc m w, ← (hc m).eq]
        group
    have l : ∀ k, lanternWord (fun i => w * Z i) k = w * lanternWord Z k := fun k => by
      fin_cases k <;>
        exact conjw _ _ (by simp only [shiftMover, skipMover, widenMover, map_mul, map_inv, hf])
    simp only [l]
    have four : ∀ a b c d : E, w * a * (w * b) * (w * c) * (w * d) =
        w * w * w * (w * (a * b * c * d)) := fun a b c d => by
      rw [three, show w * w * w * (a * b * c) * (w * d) = w * w * w * (a * b * c * w) * d by group,
        ← (hc (a * b * c)).eq]
      group
    rw [three, four]
    exact congrArg (w * w * w * ·) (by rw [hw]; group)

end Relations

/-- The commutator of the lifts of the first and third member of the chain. -/
def pairClass (X : ℕ → E) : E := ⁅X 1, X 3⁆

namespace IsNormalLift

variable (L : IsNormalLift g p x X) (R : Relations g x) (hp : p.ker ≤ Subgroup.center E)
include L R hp

omit L R hp in
/-- The product of a braiding pair fixes what commutes with both. -/
theorem conj_eq_self {a q : G} (h : Commute a q) : q * a * q⁻¹ = a := by
  rw [← h.eq, mul_inv_cancel_right]

omit hp in
/-- The pair class is a central element of the kernel. -/
theorem map_pairClass : p (pairClass X) = 1 := by
  have := R.three_le
  refine map_commutatorElement_eq_one ?_
  rw [L.map 1 (by omega), L.map 3 (by omega)]
  exact R.comm 1 3 le_rfl le_rfl (by omega)

/-- All disjoint pairs of the chain have the commutator of the first and third. -/
theorem commutator_chain {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j) (hj : j ≤ 2 * g) :
    ⁅X i, X j⁆ = pairClass X := by
  have hg := R.three_le
  have right : ∀ {j}, 3 ≤ j → j ≤ 2 * g → ⁅X 1, X j⁆ = pairClass X := fun {j} hj hjg => by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [← ih (by omega)]
      refine commutatorElement_eq_of_conj hp (X j * X (j + 1)) ?_ ?_ ?_ <;>
        simp only [map_mul, L.map 1 (by omega), L.map j (by omega), L.map (j + 1) hjg]
      · exact R.comm 1 j le_rfl (by omega) (by omega)
      · exact conj_eq_self ((R.comm 1 j le_rfl (by omega) (by omega)).mul_right
          (R.comm 1 (j + 1) le_rfl (by omega) hjg))
      · exact conj_mul_of_braid (R.braid j (by omega) hjg)
  induction i, hi using Nat.le_induction with
  | base => exact right hij hj
  | succ i hi ih =>
    rw [← ih (by omega)]
    refine commutatorElement_eq_of_conj hp (X i * X (i + 1)) ?_ ?_ ?_ <;>
      simp only [map_mul, L.map i (by omega), L.map (i + 1) (by omega), L.map j hj]
    · exact R.comm i j hi (by omega) hj
    · exact conj_mul_of_braid (R.braid i hi (by omega))
    · exact conj_eq_self (((R.comm i j hi (by omega) hj).mul_left
        (R.comm (i + 1) j (by omega) (by omega) hj)).symm)

/-- The extra generator has the same commutator with the members disjoint from it. -/
theorem commutator_zero {i : ℕ} (hi : 1 ≤ i) (hi4 : i ≠ 4) (hig : i ≤ 2 * g) :
    ⁅X 0, X i⁆ = pairClass X ∨ ⁅X 0, X i⁆ = (pairClass X)⁻¹ := by
  have hg := R.three_le
  have m0 := L.map 0 (Nat.zero_le _)
  have m4 := L.map 4 (by omega)
  have four : ∀ {j}, 1 ≤ j → j ≤ 2 * g → j ≠ 4 → (j + 1 ≠ 4) → j ≠ 5 →
      ⁅X 4, X j⁆ = ⁅X 0, X j⁆ := fun {j} hj hjg h4 h3 h5 => by
    refine commutatorElement_eq_of_conj hp (X 0 * X 4) ?_ ?_ ?_ <;>
      simp only [map_mul, m0, m4, L.map j hjg]
    · exact R.comm_zero j hj h4 hjg
    · exact conj_mul_of_braid R.braid_zero
    · exact conj_eq_self ((R.comm_zero j hj h4 hjg).symm.mul_right
        (R.commute hj hjg (by omega) (by omega) (by omega) (by omega)))
  have step : ∀ {j}, 1 ≤ j → j + 1 ≤ 2 * g → j ≠ 4 → j + 1 ≠ 4 →
      ⁅X 0, X (j + 1)⁆ = ⁅X 0, X j⁆ := fun {j} hj hjg h4 h3 => by
    refine commutatorElement_eq_of_conj hp (X j * X (j + 1)) ?_ ?_ ?_ <;>
      simp only [map_mul, m0, L.map j (by omega), L.map (j + 1) hjg]
    · exact R.comm_zero j hj h4 (by omega)
    · exact conj_eq_self ((R.comm_zero j hj h4 (by omega)).mul_right
        (R.comm_zero (j + 1) (by omega) h3 hjg))
    · exact conj_mul_of_braid (R.braid j hj hjg)
  rcases lt_or_gt_of_ne hi4 with h | h
  · right
    have h1 : ⁅X 0, X 1⁆ = (pairClass X)⁻¹ := by
      rw [← four le_rfl (by omega) (by omega) (by omega) (by omega), ← commutatorElement_inv,
        L.commutator_chain R hp le_rfl (by omega : 1 + 2 ≤ 4) (by omega)]
    have h2 : ⁅X 0, X 2⁆ = (pairClass X)⁻¹ :=
      (step le_rfl (by omega) (by omega) (by omega)).trans h1
    interval_cases i
    · exact h1
    · exact h2
    · exact (step (j := 2) (by omega) (by omega) (by omega) (by omega)).trans h2
  · left
    have big : ∀ {j}, 6 ≤ j → j ≤ 2 * g → ⁅X 0, X j⁆ = pairClass X := fun {j} hj hjg => by
      rw [← four (by omega) hjg (by omega) (by omega) (by omega),
        L.commutator_chain R hp (by omega : 1 ≤ 4) (by omega) hjg]
    rcases Nat.lt_or_ge i 6 with h' | h'
    · obtain rfl : i = 5 := by omega
      exact (step (j := 5) (by omega) (by omega) (by omega) (by omega)).symm.trans
        (big le_rfl (by omega))
    · exact big h' hig

/-- **The pair class is its own inverse**: an exchange of the first and third member. -/
theorem pairClass_mul_self : pairClass X * pairClass X = 1 := by
  have hg := R.three_le
  have h : ⁅X 3, X 1⁆ = ⁅X 1, X 3⁆ := by
    have h12 := R.braid 1 le_rfl (by omega)
    have h23 := R.braid 2 (by omega) (by omega)
    have h13 := R.comm 1 3 le_rfl le_rfl (by omega)
    refine commutatorElement_eq_of_conj hp (X 2 * X 3 * (X 1 * X 2)) ?_ ?_ ?_ <;>
      simp only [map_mul, L.map 1 (by omega), L.map 2 (by omega), L.map 3 (by omega)]
    · exact h13
    · calc _ = x 2 * x 3 * (x 1 * x 2 * x 1 * (x 1 * x 2)⁻¹) * (x 2 * x 3)⁻¹ := by group
        _ = x 3 := by rw [conj_mul_of_braid h12, conj_mul_of_braid h23]
    · calc _ = x 2 * x 3 * (x 1 * (x 2 * x 3 * (x 2)⁻¹) * (x 1)⁻¹) * (x 2 * x 3)⁻¹ := by group
        _ = x 2 * x 3 * (x 1 * (x 3)⁻¹ * x 2 * (x 3 * (x 1)⁻¹)) * (x 2 * x 3)⁻¹ := by
            rw [conj_eq_inv_conj_of_braid h23]; group
        _ = x 2 * x 3 * ((x 3)⁻¹ * (x 1 * x 2 * (x 1)⁻¹) * x 3) * (x 2 * x 3)⁻¹ := by
            rw [h13.inv_right.eq, ← h13.inv_left.eq]; group
        _ = x 1 := by rw [conj_eq_inv_conj_of_braid h12]; group
  rw [← commutatorElement_inv] at h
  unfold pairClass
  nth_rw 1 [← h]
  exact inv_mul_cancel _

/-- The pair class is equal to its inverse. -/
theorem pairClass_inv : (pairClass X)⁻¹ = pairClass X :=
  inv_eq_of_mul_eq_one_right (L.pairClass_mul_self R hp)

/-- **All disjoint pairs have one commutator.** -/
theorem commutator_eq {i j : ℕ} (hi : i ≤ 2 * g) (hj : j ≤ 2 * g) (hne : i ≠ j)
    (hij : 1 ≤ i → i + 1 ≠ j) (hji : 1 ≤ j → j + 1 ≠ i) (h0 : ¬ (i = 0 ∧ j = 4))
    (h0' : ¬ (i = 4 ∧ j = 0)) : ⁅X i, X j⁆ = pairClass X := by
  have zero : ∀ {k}, 1 ≤ k → k ≠ 4 → k ≤ 2 * g → ⁅X 0, X k⁆ = pairClass X := fun h1 h2 h3 =>
    (L.commutator_zero R hp h1 h2 h3).elim id fun h => h.trans (L.pairClass_inv R hp)
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · exact zero (by omega) (by omega) hj
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [← commutatorElement_inv, zero hi1 (by omega) hi, L.pairClass_inv R hp]
  rcases lt_or_gt_of_ne hne with h | h
  · exact L.commutator_chain R hp hi1 (by have := hij hi1; omega) hj
  · rw [← commutatorElement_inv,
      L.commutator_chain R hp hj1 (by have := hji hj1; omega) hi, L.pairClass_inv R hp]

/-- **In genus four and more the pair class is trivial**: the lantern relation beside the eighth
member. -/
theorem pairClass_eq_one (hg : 4 ≤ g) : pairClass X = 1 := by
  have c8 : ∀ i, i ≤ 6 → Commute (p (X i)) (p (X 8)) ∧ ⁅X i, X 8⁆ = pairClass X := fun i hi => by
    refine ⟨?_, L.commutator_eq R hp (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)⟩
    rw [L.map i (by omega), L.map 8 (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact R.comm_zero 8 (by omega) (by omega) (by omega)
    · exact R.comm i 8 h (by omega) (by omega)
  have conj : ∀ m : E, Commute (p m) (p (X 8)) →
      Commute (p (m * X 0 * m⁻¹)) (p (X 8)) ∧ ⁅m * X 0 * m⁻¹, X 8⁆ = pairClass X := fun m hm => by
    have h0 := c8 0 (by omega)
    refine ⟨by simpa using (hm.mul_left h0.1).mul_left hm.inv_left, ?_⟩
    rw [← h0.2]
    exact commutatorElement_eq_of_conj hp m h0.1 (by simp) (conj_eq_self hm.symm)
  have hmove : Commute (p (shiftMover X)) (p (X 8)) ∧ Commute (p (skipMover X)) (p (X 8)) ∧
      Commute (p (widenMover X)) (p (X 8)) := by
    have c := fun i hi => (c8 i hi).1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [shiftMover, skipMover, widenMover, map_mul, map_inv] <;>
      repeat' first | exact c _ (by omega) | exact (c _ (by omega)).inv_left | apply Commute.mul_left
  obtain ⟨hs, hk, hw⟩ := hmove
  have l0 := conj _ hs
  have l1 := conj _ hk
  have l2 := conj _ hw
  have e : ⁅[X 0, lanternWord X 1, lanternWord X 0].prod, X 8⁆ =
      ⁅[X 1, X 3, X 5, lanternWord X 2].prod, X 8⁆ := by
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, L.lantern]
  rw [commutatorElement_list_prod_left hp (κ := pairClass X),
    commutatorElement_list_prod_left hp (κ := pairClass X)] at e
  · simpa [pow_succ, L.pairClass_mul_self R hp] using e
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c8 1 (by omega), c8 3 (by omega), c8 5 (by omega), l2⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c8 0 (by omega), l1, l0⟩

/-- **The hyperelliptic relation holds for normal lifts.** -/
theorem commute_hyper : Commute (hyperWord g X) (holesWord X g) := by
  have hg := R.three_le
  obtain ⟨k, hk⟩ : ∃ k, 2 * g = k + 2 := ⟨2 * g - 2, by omega⟩
  set y := holesWord x g with hy
  set H := hyperWord g X with hH
  set Y := holesWord X g with hY
  have hmap : ∀ i, i ≤ 2 * g → p (X i) = x i := L.map
  set A := ((List.range' 1 (k + 1)).map x).reverse.prod *
    ((List.range' 1 (k + 1)).map x).prod with hA
  have hyi : ∀ i, 1 ≤ i → i < 2 * g → Commute y (x i) := fun i h1 h2 =>
    (R.commute_holesWord h1 h2 le_rfl).symm
  have hyA : Commute y A := by
    refine (Commute.list_prod_right _ _ fun a ha => ?_).mul_right
      (Commute.list_prod_right _ _ fun a ha => ?_) <;>
    · simp only [List.mem_reverse, List.mem_map] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
      exact hyi i h1 (by omega)
  have hdu : downWord g x * upWord g x = x (k + 2) * A * x (k + 2) := by
    rw [downWord, upWord, hk, List.range'_concat, List.map_append, List.reverse_append,
      List.prod_append, List.prod_append, hA]
    simp [mul_assoc, show 1 + (k + 1) = k + 2 by omega]
  have hlast : Commute (hyperWord g x) (x (2 * g)) := by
    have hb : y * x (k + 2) * y = x (k + 2) * y * x (k + 2) := by
      have := R.braid_holesWord (j := g) (by omega) le_rfl
      rw [hk] at this
      exact this.symm
    have e : hyperWord g x = y * (x (k + 2) * A * x (k + 2)) * y := by
      rw [← hdu, hyperWord, ← hy]; group
    rw [hk, Commute, SemiconjBy, e]
    calc y * (x (k + 2) * A * x (k + 2)) * y * x (k + 2)
        = y * x (k + 2) * (A * (x (k + 2) * y * x (k + 2))) := by group
      _ = y * x (k + 2) * (A * y * (x (k + 2) * y)) := by rw [← hb]; group
      _ = y * x (k + 2) * y * (A * x (k + 2) * y) := by rw [← hyA.eq]; group
      _ = x (k + 2) * (y * (x (k + 2) * A * x (k + 2)) * y) := by rw [hb]; group
  have hall : ∀ i, 1 ≤ i → i ≤ 2 * g → Commute (hyperWord g x) (x i) := fun i h1 h2 => by
    rcases Nat.lt_or_ge i (2 * g) with h | h
    · have hd := R.commute_downWord_mul_upWord h1 (by omega : i + 1 ≤ 2 * g)
      have e : hyperWord g x = y * (downWord g x * upWord g x) * y := by
        rw [hyperWord, ← hy]; group
      rw [e]
      exact ((hyi i h1 h).mul_left hd).mul_left (hyi i h1 h)
    · obtain rfl : i = 2 * g := by omega
      exact hlast
  have mY : p Y = y := by
    rw [hY, map_holesWord, hy]
    exact holesWord_congr (g := g) (fun i hi => hmap i hi) le_rfl
  have mH : p H = hyperWord g x := by
    rw [hH, map_hyperWord]
    exact hyperWord_congr (fun i hi => hmap i hi)
  have mDU : p (downWord g X * upWord g X) = downWord g x * upWord g x := by
    rw [map_mul, map_downWord, map_upWord]
    rw [downWord_congr (x := x) (X := p ∘ X) hmap, upWord_congr (x := x) (X := p ∘ X) hmap]
  have walk : ∀ i, 1 ≤ i → i ≤ 2 * g → ⁅H, X i⁆ = ⁅H, X 1⁆ := fun i h1 => by
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i h1 ih =>
      intro h2
      rw [← ih (by omega)]
      refine commutatorElement_eq_of_conj hp (X i * X (i + 1)) ?_ ?_ ?_ <;>
        simp only [map_mul, mH, hmap i (by omega), hmap (i + 1) h2]
      · exact hall i h1 (by omega)
      · exact conj_eq_self ((hall i h1 (by omega)).mul_right (hall (i + 1) (by omega) h2))
      · exact conj_mul_of_braid (R.braid i h1 h2)
  have hb' : x (2 * g) * y * x (2 * g) = y * x (2 * g) * y := by
    have := R.braid_holesWord (j := g) (by omega) le_rfl
    exact this
  have hy1 : ⁅Y, X 1⁆ = pairClass X := by
    rw [← L.commutator_eq R hp (i := 2 * g) (j := 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    refine commutatorElement_eq_of_conj hp (X (2 * g) * Y) ?_ ?_ ?_ <;>
      simp only [map_mul, mY, hmap (2 * g) le_rfl, hmap 1 (by omega)]
    · exact (R.comm 1 (2 * g) le_rfl (by omega) le_rfl).symm
    · exact conj_mul_of_braid hb'
    · exact conj_eq_self ((R.comm 1 (2 * g) le_rfl (by omega) le_rfl).mul_right
        (hyi 1 le_rfl (by omega)).symm)
  have hlastpair : ⁅H, Y⁆ = ⁅H, X 1⁆ := by
    rw [← walk (2 * g) (by omega) le_rfl]
    refine commutatorElement_eq_of_conj hp (X (2 * g) * Y) ?_ ?_ ?_ <;>
      simp only [map_mul, mY, mH, hmap (2 * g) le_rfl]
    · exact hall _ (by omega) le_rfl
    · exact conj_eq_self ((hall _ (by omega) le_rfl).mul_right R.hyper)
    · exact conj_mul_of_braid hb'
  rw [← commutatorElement_eq_one_iff_commute, hlastpair]
  have hy1' : Commute (p Y) (p (X 1)) := by
    rw [mY, hmap 1 (by omega)]; exact hyi 1 le_rfl (by omega)
  have hDU1 : Commute (p (downWord g X * upWord g X)) (p (X 1)) := by
    rw [mDU, hmap 1 (by omega)]; exact R.commute_downWord_mul_upWord le_rfl (by omega)
  have e : H = Y * (downWord g X * upWord g X) * Y := by rw [hH, hyperWord, ← hY]; group
  rw [e, commutatorElement_mul_left hp hy1', commutatorElement_mul_left hp hDU1, hy1]
  suffices h : ⁅downWord g X * upWord g X, X 1⁆ = 1 by
    rw [h, one_mul, L.pairClass_mul_self R hp]
  set T := (List.range' 3 k).map X with hT
  have hsplit : downWord g X * upWord g X = T.reverse.prod * (X 2 * X 1 * X 1 * X 2) * T.prod := by
    rw [downWord, upWord, hk, hT, List.range'_succ, List.range'_succ]
    simp [mul_assoc]
  have hTc : ∀ a ∈ T, Commute (p a) (p (X 1)) ∧ ⁅a, X 1⁆ = pairClass X := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    refine ⟨?_, L.commutator_eq R hp (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)⟩
    rw [hmap i (by omega), hmap 1 (by omega)]
    exact (R.comm 1 i le_rfl (by omega) (by omega)).symm
  have hTc' : ∀ a ∈ T.reverse, Commute (p a) (p (X 1)) ∧ ⁅a, X 1⁆ = pairClass X :=
    fun a ha => hTc a (List.mem_reverse.1 ha)
  have hJ : Commute (X 2 * X 1 * X 1 * X 2) (X 1) := by
    have hb := L.braid 1 le_rfl (by omega)
    show _ = _
    calc X 2 * X 1 * X 1 * X 2 * X 1 = X 2 * X 1 * (X 1 * X 2 * X 1) := by group
      _ = X 2 * X 1 * X 2 * (X 1 * X 2) := by rw [hb]; group
      _ = X 1 * (X 2 * X 1 * X 1 * X 2) := by rw [← hb]; group
  have hTp : Commute (p T.prod) (p (X 1)) := by
    rw [map_list_prod]
    refine Commute.list_prod_left _ _ fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (hTc a ha).1
  rw [hsplit, commutatorElement_mul_left hp hTp, commutatorElement_mul_left hp (hJ.map p),
    commutatorElement_list_prod_left hp hTc, commutatorElement_list_prod_left hp hTc',
    commutatorElement_eq_one_iff_commute.2 hJ, one_mul, List.length_reverse, ← pow_add,
    ← two_mul, pow_mul, pow_two, L.pairClass_mul_self R hp, one_pow]

end IsNormalLift

end Surface.Wajnryb
