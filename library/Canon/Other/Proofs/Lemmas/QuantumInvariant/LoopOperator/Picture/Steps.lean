import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.States

/-!
# The moves of loops and strands at one hole

A loop rises beyond a hole under the loops and strands in its way, a strand goes down outside the
disc, in below it, up through the hole and in above it, and a loop returns to its lane. Each of
these moves keeps the loops inside the handlebody and the strands outside it.

## Main results

* `Canon.LoopOperator.Picture.isSteps_rise_one`, `isSteps_pass`, `isSteps_return_one`.
-/

noncomputable section

open Finset

namespace Canon.LoopOperator.Picture

open BraidSchedule DiscPolar

variable {g k : ℕ} {N : ℕ}

/-- The loops of a list move beyond a hole. -/
def riseSteps (N : ℕ) (d : ℝ) (l : List (Fin k)) : List (Fin (N + k) × (ℝ × ℝ)) :=
  l.map fun a => (Fin.natAdd N a, (beyondLane d a, loopHeight a))

/-- The loops of a list move back to their lanes. -/
def returnSteps (N : ℕ) (l : List (Fin k)) : List (Fin (N + k) × (ℝ × ℝ)) :=
  l.map fun a => (Fin.natAdd N a, (loopLane a, loopHeight a))

/-- A strand goes down outside the disc, in below it, up through a hole and in above it. -/
def passSteps (g k N : ℕ) (d : ℝ) (q : ℕ) : List (Fin (N + k) × (ℝ × ℝ)) :=
  if h : q < N then
    let r : Fin (N + k) := Fin.castAdd k ⟨q, h⟩
    [(r, (outLane g ⟨q, h⟩, -1)), (r, (d, -1)), (r, (d, 3 / 2)), (r, (parkLane ⟨q, h⟩, 3 / 2))]
  else []

/-- The number of indices below a bound. -/
lemma card_filter_val_lt {P : ℕ} (h : P ≤ N) :
    (univ.filter fun q : Fin N => (q : ℕ) < P).card = P := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- The point between two values. -/
lemma mem_segment_bounds {u v lo hi s : ℝ} (hu : u ∈ Set.Icc lo hi) (hv : v ∈ Set.Icc lo hi)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : u + s * (v - u) ∈ Set.Icc lo hi := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hs1, hs2⟩ := hs
  constructor <;> nlinarith

/-- One loop rises beyond a hole under all in its way. -/
lemma isSteps_rise_one {i : Fin g} {a : Fin k} {s : Finset (Fin k)} {P : ℕ} (hP : P ≤ N)
    (ha : a ∉ s) (hs : ∀ b ∈ s, a < b) {t₀ t₁ : ℝ}
    (ht : ∀ t ∈ Set.Icc t₀ t₁, ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧
      29 / 20 ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t) :
    IsSteps (Placed g) t₀ t₁ (state g N (holeDistance g i) s P)
      (state g N (holeDistance g i) (insert a s) P) (riseSteps N (holeDistance g i) [a])
      ((List.range ((univ.filter fun b => a < b ∧ b ∉ s).card + P)).map
        fun x => (N + k - 2 - a - x, false)) := by
  set d := holeDistance g i
  obtain ⟨hd0, hd1⟩ := holeDistance_mem i
  have hst : ∀ t ∈ Set.Icc t₀ t₁, ∀ s' P', ∀ j : Fin (N + k),
      Placed g t j (state g N d s' P' j) := fun t h s' P' j => by
    obtain ⟨x, hx, -, rfl⟩ := ht t h
    exact placed_state hx s' P' j
  set mv : BraidMove (N + k) := ⟨Fin.natAdd N a, 0, 1, (beyondLane d a, loopHeight a)⟩
  have hUa := beyondLane_mem d a
  have hLa := loopLane_mem a
  simp only [Set.mem_Ioc] at hUa hLa
  have hcomp : ∀ b : Fin k, (loopLane a < (state g N d s P (Fin.natAdd N b)).1 ↔ a < b) := by
    intro b
    simp only [state_natAdd]
    have := beyondLane_mem d b
    simp only [Set.mem_Ioc] at this
    split_ifs with hb
    · exact iff_of_true (by linarith) (hs b hb)
    · exact loopLane_strictMono.lt_iff_lt
  have hpassed : ∀ b : Fin k, Fin.natAdd N b ∈ passed (state g N d s P) mv ↔ a < b ∧ b ∉ s := by
    intro b
    have := beyondLane_mem d b; have := loopLane_mem b; have := hcomp b
    simp only [passed, mv, mem_filter, mem_univ, true_and, ne_eq, Fin.natAdd_inj, state_natAdd,
      if_neg ha, Set.mem_Ioc] at *
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨h1.ne', .inl ⟨?_, ?_⟩⟩⟩
    · rcases h2 with h2 | h2
      · refine ⟨(hcomp b).1 (by simpa [state_natAdd] using h2.1), fun hb => ?_⟩
        rw [if_pos hb] at h2
        exact absurd h2.2 (beyondLane_strictMono d (hs b hb)).not_gt
      · rcases h2 with ⟨h2, h3⟩; exact absurd (h2.trans h3) (by linarith)
    · rw [if_neg h2]; exact loopLane_strictMono h1
    · rw [if_neg h2]; linarith
  have hring : ∀ q : Fin N, Fin.castAdd k q ∈ passed (state g N d s P) mv ↔ (q : ℕ) < P := by
    intro q
    have := parkLane_mem q; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
    simp only [passed, mv, mem_filter, mem_univ, true_and, state_castAdd, state_natAdd, if_neg ha,
      Set.mem_Ioc] at *
    refine ⟨fun ⟨_, h2⟩ => ?_, fun h => ⟨fun e => absurd (congrArg Fin.val e) (by simp; omega), ?_⟩⟩
    · by_contra hq
      rw [if_neg hq] at h2
      rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]
    · rw [if_pos h]; exact .inl ⟨by linarith, by linarith⟩
  have hcard : (passed (state g N d s P) mv).card =
      (univ.filter fun b => a < b ∧ b ∉ s).card + P := by
    rw [← filter_univ_mem (passed _ _), card_filter_append, add_comm]
    simp only [hpassed, hring, card_filter_val_lt hP]
  have hout : outside (state g N d s P) mv = N + (k - 1 - a) := by
    simp only [outside, mv, state_natAdd, if_neg ha, card_filter_append]
    congr 1
    · rw [filter_true_of_mem fun q _ => ?_, card_univ, Fintype.card_fin]
      have := parkLane_mem q; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
      simp only [state_castAdd, Set.mem_Ioc] at *
      split_ifs <;> linarith
    · rw [show (k : ℕ) - 1 - a = (Ioi a).card from (Fin.card_Ioi a).symm]
      exact congrArg card (Finset.ext fun b => by simpa using hcomp b)
  have hunder : ∀ j ∈ passed (state g N d s P) mv,
      (state g N d s P mv.strand).2 < (state g N d s P j).2 := by
    intro j hj
    induction j using Fin.addCases with
    | left q =>
      have := (loopHeight_mem a).2
      simp only [mv, state_natAdd, state_castAdd]
      linarith
    | right b =>
      simp only [mv, state_natAdd]
      exact loopHeight_strictMono ((hpassed b).1 hj).1
  have hlev : moveLevels (state g N d s P) mv =
      (List.range ((univ.filter fun b => a < b ∧ b ∉ s).card + P)).map
        fun x => (N + k - 2 - a - x, false) := by
    classical
    rw [moveLevels, hcard, hout, if_pos (by simp [mv, ha]; linarith)]
    refine List.map_congr_left fun x hx => Prod.ext ?_ ?_
    · have := a.isLt; simp only; omega
    · refine decide_eq_false fun ho => ?_
      obtain ⟨j, hj⟩ := (card_pos (s := passed (state g N d s P) mv)).1
        (by rw [hcard]; have := List.mem_range.1 hx; omega)
      exact (hunder j hj).asymm (ho j hj)
  have hnew : Function.update (state g N d s P) (Fin.natAdd N a) (beyondLane d a, loopHeight a) =
      state g N d (insert a s) P := by
    funext j
    induction j using Fin.addCases with
    | left q =>
      rw [Function.update_of_ne (fun e => absurd (congrArg Fin.val e) (by simp; omega))]
      simp
    | right b =>
      by_cases hb : b = a
      · subst hb; simp
      · rw [Function.update_of_ne (by simpa using hb)]; simp [hb]
  rw [← hlev, ← List.append_nil (moveLevels _ _)]
  refine .cons (state_injective (by linarith) hd1 s P) (state_pos (by linarith) s P)
    (fun t h j => hst t h s P j) (.inr ⟨by simp, .inr hunder⟩) (fun t h u hu => ?_) (by
      rw [hnew]
      exact .nil (state_injective (by linarith) hd1 _ P) (state_pos (by linarith) _ P)
        fun t h j => hst t h _ P j)
  obtain ⟨x, hx, hx', rfl⟩ := ht t h
  simp only [placed_natAdd, state_natAdd, if_neg ha, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self, mul_zero, add_zero]
  refine ⟨?_, loopHeight_mem a⟩
  obtain ⟨h1, h2⟩ := mem_segment_bounds (lo := 0) (hi := d + 21 / 20)
    ⟨hLa.1.le, by linarith⟩ ⟨by linarith, hUa.2⟩ hu
  exact mem_interior_side i hx hx' h1 h2

/-- One loop returns to its lane under all in its way. -/
lemma isSteps_return_one {i : Fin g} {a : Fin k} {s : Finset (Fin k)} {P : ℕ} (hP : P ≤ N)
    (ha : a ∉ s) (hs : ∀ b ∈ s, a < b) {t₀ t₁ : ℝ}
    (ht : ∀ t ∈ Set.Icc t₀ t₁, ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧
      29 / 20 ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t) :
    IsSteps (Placed g) t₀ t₁ (state g N (holeDistance g i) (insert a s) P)
      (state g N (holeDistance g i) s P) (returnSteps N [a])
      ((List.range ((univ.filter fun b => a < b ∧ b ∉ s).card + P)).reverse.map
        fun x => (N + k - 2 - a - x, true)) := by
  set d := holeDistance g i
  obtain ⟨hd0, hd1⟩ := holeDistance_mem i
  have hst : ∀ t ∈ Set.Icc t₀ t₁, ∀ s' P', ∀ j : Fin (N + k),
      Placed g t j (state g N d s' P' j) := fun t h s' P' j => by
    obtain ⟨x, hx, -, rfl⟩ := ht t h
    exact placed_state hx s' P' j
  set mv : BraidMove (N + k) := ⟨Fin.natAdd N a, 0, 1, (loopLane a, loopHeight a)⟩
  have hmem : a ∈ insert a s := mem_insert_self a s
  have hUa := beyondLane_mem d a
  have hLa := loopLane_mem a
  simp only [Set.mem_Ioc] at hUa hLa
  have hpassed : ∀ b : Fin k,
      Fin.natAdd N b ∈ passed (state g N d (insert a s) P) mv ↔ a < b ∧ b ∉ s := by
    intro b
    have := beyondLane_mem d b; have := loopLane_mem b
    simp only [passed, mv, mem_filter, mem_univ, true_and, ne_eq, Fin.natAdd_inj, state_natAdd,
      if_pos hmem, Set.mem_Ioc] at *
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨h1.ne', .inr ⟨?_, ?_⟩⟩⟩
    · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · linarith
      · by_cases hb : b ∈ s
        · rw [if_pos (mem_insert_of_mem hb)] at h3
          exact absurd h3 (beyondLane_strictMono d (hs b hb)).not_gt
        · rw [if_neg (by simp [h1, hb])] at h2
          exact ⟨loopLane_strictMono.lt_iff_lt.1 h2, hb⟩
    · rw [if_neg (by simp [h1.ne', h2])]; exact loopLane_strictMono h1
    · rw [if_neg (by simp [h1.ne', h2])]; linarith
  have hring : ∀ q : Fin N,
      Fin.castAdd k q ∈ passed (state g N d (insert a s) P) mv ↔ (q : ℕ) < P := by
    intro q
    have := parkLane_mem q; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
    simp only [passed, mv, mem_filter, mem_univ, true_and, state_castAdd, state_natAdd,
      if_pos hmem, Set.mem_Ioc] at *
    refine ⟨fun ⟨_, h2⟩ => ?_, fun h => ⟨fun e => absurd (congrArg Fin.val e) (by simp; omega), ?_⟩⟩
    · by_contra hq
      rw [if_neg hq] at h2
      rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]
    · rw [if_pos h]; exact .inr ⟨by linarith, by linarith⟩
  have hcard : (passed (state g N d (insert a s) P) mv).card =
      (univ.filter fun b => a < b ∧ b ∉ s).card + P := by
    rw [← filter_univ_mem (passed _ _), card_filter_append, add_comm]
    simp only [hpassed, hring, card_filter_val_lt hP]
  have hout : outside (state g N d (insert a s) P) mv + P +
      (univ.filter fun b => a < b ∧ b ∉ s).card = N + (k - 1 - a) := by
    have hb' : ∀ b, (beyondLane d a < (state g N d (insert a s) P (Fin.natAdd N b)).1 ↔ b ∈ s) := by
      intro b
      have := beyondLane_mem d b; have := loopLane_mem b
      simp only [state_natAdd, Set.mem_Ioc] at *
      split_ifs with hb
      · rcases mem_insert.1 hb with rfl | hb
        · simpa using ha
        · exact iff_of_true (beyondLane_strictMono d (hs b hb)) hb
      · exact iff_of_false (by linarith) fun h => hb (mem_insert_of_mem h)
    have hq' : ∀ q, (beyondLane d a < (state g N d (insert a s) P (Fin.castAdd k q)).1 ↔
        ¬ (q : ℕ) < P) := by
      intro q
      have := parkLane_mem q; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
      simp only [state_castAdd, Set.mem_Ioc] at *
      split_ifs with hq
      · exact iff_of_false (by linarith) (not_not.2 hq)
      · exact iff_of_true (by linarith) hq
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun q => (q : ℕ) < P
    rw [card_filter_val_lt hP, card_univ, Fintype.card_fin] at h1
    have h2 : s.card + (univ.filter fun b => a < b ∧ b ∉ s).card = k - 1 - a := by
      rw [← Fin.card_Ioi, ← card_union_of_disjoint (disjoint_left.2 fun b hb hb' =>
        (mem_filter.1 hb').2.2 hb)]
      exact congrArg card (Finset.ext fun b => by
        by_cases hb : b ∈ s <;> simp [hb, hs b])
    have hself : (state g N d (insert a s) P (Fin.natAdd N a)).1 = beyondLane d a := by
      rw [state_natAdd, if_pos hmem]
    simp only [outside, mv, card_filter_append, hself, hb', hq', filter_univ_mem]
    omega
  have hunder : ∀ j ∈ passed (state g N d (insert a s) P) mv,
      (state g N d (insert a s) P mv.strand).2 < (state g N d (insert a s) P j).2 := by
    intro j hj
    induction j using Fin.addCases with
    | left q =>
      have := (loopHeight_mem a).2
      simp only [mv, state_natAdd, state_castAdd]
      linarith
    | right b =>
      simp only [mv, state_natAdd]
      exact loopHeight_strictMono ((hpassed b).1 hj).1
  have hlev : moveLevels (state g N d (insert a s) P) mv =
      (List.range ((univ.filter fun b => a < b ∧ b ∉ s).card + P)).reverse.map
        fun x => (N + k - 2 - a - x, true) := by
    classical
    rw [moveLevels, hcard, if_neg (by simp [mv]; linarith)]
    refine List.ext_getElem (by simp) fun x h₁ h₂ => ?_
    have hx : x < (univ.filter fun b => a < b ∧ b ∉ s).card + P := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
    refine Prod.ext ?_ ?_
    · have := a.isLt; simp only; omega
    · have hn : ¬ IsOver (state g N d (insert a s) P) mv := fun ho => by
        obtain ⟨j, hj⟩ := (card_pos (s := passed (state g N d (insert a s) P) mv)).1
          (by rw [hcard]; omega)
        exact (hunder j hj).asymm (ho j hj)
      simp [hn]
  have hnew : Function.update (state g N d (insert a s) P) (Fin.natAdd N a)
      (loopLane a, loopHeight a) = state g N d s P := by
    funext j
    induction j using Fin.addCases with
    | left q =>
      rw [Function.update_of_ne (fun e => absurd (congrArg Fin.val e) (by simp; omega))]
      simp
    | right b =>
      by_cases hb : b = a
      · subst hb; simp [ha]
      · rw [Function.update_of_ne (by simpa using hb)]; simp [hb]
  rw [← hlev, ← List.append_nil (moveLevels _ _)]
  refine .cons (state_injective (by linarith) hd1 _ P) (state_pos (by linarith) _ P)
    (fun t h j => hst t h _ P j) (.inr ⟨by simp, .inr hunder⟩) (fun t h u hu => ?_) (by
      rw [hnew]
      exact .nil (state_injective (by linarith) hd1 _ P) (state_pos (by linarith) _ P)
        fun t h j => hst t h _ P j)
  obtain ⟨x, hx, hx', rfl⟩ := ht t h
  simp only [placed_natAdd, state_natAdd, if_pos hmem, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self, mul_zero, add_zero]
  refine ⟨?_, loopHeight_mem a⟩
  obtain ⟨h1, h2⟩ := mem_segment_bounds (lo := 0) (hi := d + 21 / 20)
    ⟨by linarith, hUa.2⟩ ⟨hLa.1.le, by linarith⟩ hu
  exact mem_interior_side i hx hx' h1 h2

/-- A strand passes below the loops beyond a hole and comes up through the hole. -/
lemma isSteps_pass {i : Fin g} {s : Finset (Fin k)} {q : ℕ} (hq : q < N) {t₀ t₁ : ℝ}
    (ht : ∀ t ∈ Set.Icc t₀ t₁, ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 9 / 20 ∧ sectorTime g x = t) :
    IsSteps (Placed g) t₀ t₁ (state g N (holeDistance g i) s q)
      (state g N (holeDistance g i) s (q + 1)) (passSteps g k N (holeDistance g i) q)
      ((List.range s.card).map fun x => (N - 1 - q + x, true)) := by
  set d := holeDistance g i
  obtain ⟨hd0, hd1⟩ := holeDistance_mem i
  set q' : Fin N := ⟨q, hq⟩
  set r : Fin (N + k) := Fin.castAdd k q'
  set x₀ := state g N d s q
  set x₁ := Function.update x₀ r (outLane g q', -1)
  set x₂ := Function.update x₁ r (d, -1)
  set x₃ := Function.update x₂ r (d, 3 / 2)
  have hg := Nat.cast_nonneg (α := ℝ) g
  have hO := le_outLane g q'
  have hr0 : x₀ r = (outLane g q', 3 / 2) := by
    simp only [x₀, r, q', state_castAdd, lt_irrefl, if_false]
  have hne : ∀ j, j ≠ r → x₁ j = x₀ j ∧ x₂ j = x₀ j ∧ x₃ j = x₀ j := fun j hj => by
    simp [x₁, x₂, x₃, hj]
  have hbase : Function.Injective fun j => (x₀ j).1 := state_injective (by linarith) hd1 s q
  have hfree : ∀ j, (x₀ j).1 ≠ d := by
    intro j
    induction j using Fin.addCases with
    | left p =>
      have := parkLane_mem p; have := le_outLane g p
      simp only [x₀, state_castAdd, Set.mem_Ioc] at *
      split_ifs <;> intro <;> linarith
    | right a =>
      have := loopLane_mem a; have := beyondLane_mem d a
      simp only [x₀, state_natAdd, Set.mem_Ioc] at *
      split_ifs <;> intro <;> linarith
  have hinj₁ : Function.Injective fun j => (x₁ j).1 := fun j l h => hbase (by
    have e : ∀ j, (x₁ j).1 = (x₀ j).1 := fun j => by
      by_cases hj : j = r
      · subst hj; simp [x₁, hr0]
      · rw [(hne j hj).1]
    simpa [e] using h)
  have hinj₂ : Function.Injective fun j => (x₂ j).1 := fun j l h => by
    by_cases hj : j = r <;> by_cases hl : l = r
    · rw [hj, hl]
    · subst hj; simp [x₂, x₁, hl] at h; exact absurd h.symm (hfree l)
    · subst hl; simp [x₂, x₁, hj] at h; exact absurd h (hfree j)
    · exact hbase (by simpa [(hne j hj).2.1, (hne l hl).2.1] using h)
  have hinj₃ : Function.Injective fun j => (x₃ j).1 := fun j l h => hinj₂ (by
    have e : ∀ j, (x₃ j).1 = (x₂ j).1 := fun j => by
      by_cases hj : j = r
      · subst hj; simp [x₃, x₂]
      · rw [(hne j hj).2.2, (hne j hj).2.1]
    simpa [e] using h)
  have hpos : ∀ j, 0 < (x₀ j).1 ∧ 0 < (x₁ j).1 ∧ 0 < (x₂ j).1 ∧ 0 < (x₃ j).1 := fun j => by
    have h0 := state_pos (N := N) (g := g) (d := d) (by linarith) s q j
    by_cases hj : j = r
    · subst hj
      exact ⟨h0, by simp [x₁]; linarith, by simp [x₂]; linarith, by simp [x₃]; linarith⟩
    · obtain ⟨e₁, e₂, e₃⟩ := hne j hj
      exact ⟨h0, by rw [e₁]; exact h0, by rw [e₂]; exact h0, by rw [e₃]; exact h0⟩
  have hlr : ∀ a, Fin.natAdd N a ≠ r := fun a e => by
    have := congrArg Fin.val e
    simp [r, q', Fin.val_natAdd] at this
    omega
  have hin : ∀ t ∈ Set.Icc t₀ t₁, ∀ j, j ≠ r → Placed g t j (x₀ j) := fun t h j _ => by
    obtain ⟨x, hx, rfl⟩ := ht t h
    exact placed_state (hx.trans (by norm_num)) s q j
  have hnew : Function.update x₃ r (parkLane q', 3 / 2) = state g N d s (q + 1) := by
    funext j
    by_cases hj : j = r
    · subst hj; simp only [Function.update_self, r, q', state_castAdd, lt_add_one, if_true]
    · rw [Function.update_of_ne hj, (hne j hj).2.2]
      induction j using Fin.addCases with
      | left p =>
        have hp : (p : ℕ) ≠ q := fun e => hj (by simp [r, q', Fin.ext_iff, e])
        simp only [x₀, state_castAdd, show (p : ℕ) < q + 1 ↔ (p : ℕ) < q by omega]
      | right a => simp [x₀]
  -- only the move inwards below the disc passes other strands
  have hp₂ : ∀ j, j ∈ passed x₁ ⟨r, 0, 1, (d, -1)⟩ ↔ ∃ a ∈ s, Fin.natAdd N a = j := by
    intro j
    by_cases hj : j = r
    · subst hj
      simp only [passed, mem_filter, mem_univ, true_and, ne_eq, not_true, false_and, false_iff]
      rintro ⟨a, -, e⟩
      exact absurd e (hlr _)
    simp only [passed, mem_filter, mem_univ, true_and, ne_eq, hj, not_false_iff, (hne j hj).1]
    simp only [x₁, Function.update_self]
    induction j using Fin.addCases with
    | left p =>
      refine iff_of_false ?_ fun ⟨a, _, e⟩ => absurd (congrArg Fin.val e) (by simp; omega)
      have := parkLane_mem p
      simp only [x₀, state_castAdd, Set.mem_Ioc] at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · split_ifs at h1 h2 with hp
        · linarith
        · have hqp : q' < p := lt_of_le_of_ne (Fin.mk_le_of_le_val (not_lt.1 hp))
            fun e => hj (by rw [← e])
          exact absurd h2 (outLane_strictMono hqp).not_gt
    | right a =>
      have := loopLane_mem a; have := beyondLane_mem d a
      simp only [x₀, state_natAdd, Set.mem_Ioc, Fin.natAdd_inj, exists_eq_right] at *
      split_ifs with ha
      · exact iff_of_true (.inr ⟨by linarith, by linarith⟩) ha
      · exact iff_of_false (fun h => by rcases h with h | h <;> linarith [h.1, h.2]) ha
  have hcard : (passed x₁ ⟨r, 0, 1, (d, -1)⟩).card = s.card := by
    rw [show passed x₁ ⟨r, 0, 1, (d, -1)⟩ = s.image (Fin.natAdd N) from
      Finset.ext fun j => by rw [hp₂, mem_image]]
    exact card_image_of_injective _ fun a b h => by simpa using h
  have hout : outside x₁ ⟨r, 0, 1, (d, -1)⟩ = N - 1 - q := by
    simp only [outside, x₁, Function.update_self, card_filter_append]
    have h1 : (univ.filter fun p : Fin N => outLane g q' <
        ((Function.update x₀ r (outLane g q', (-1 : ℝ))) (Fin.castAdd k p)).1) = Ioi q' := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
      by_cases hp : p = q'
      · subst hp; simp [r]
      · rw [Function.update_of_ne (by simpa [r] using hp)]
        have := parkLane_mem p
        simp only [x₀, state_castAdd, Set.mem_Ioc] at *
        split_ifs with hpq
        · exact iff_of_false (by linarith) fun h => by
            have : q < (p : ℕ) := h
            omega
        · exact outLane_strictMono.lt_iff_lt
    have h2 : (univ.filter fun a : Fin k => outLane g q' <
        ((Function.update x₀ r (outLane g q', (-1 : ℝ))) (Fin.natAdd N a)).1) = ∅ := by
      refine filter_eq_empty_iff.2 fun a _ => ?_
      rw [Function.update_of_ne fun e => absurd e (hlr _)]
      have := loopLane_mem a; have := beyondLane_mem d a
      simp only [x₀, state_natAdd, Set.mem_Ioc, not_lt] at *
      split_ifs <;> linarith
    rw [h1, h2, Fin.card_Ioi, card_empty, add_zero]
  have hbelow : ∀ j ∈ passed x₁ ⟨r, 0, 1, (d, -1)⟩, (x₁ r).2 < (x₁ j).2 := fun j hj => by
    obtain ⟨a, -, rfl⟩ := (hp₂ j).1 hj
    rw [(hne _ fun e => absurd e (hlr _)).1]
    have := (loopHeight_mem a).1
    simp [x₁, x₀]
    linarith
  have hp₄ : passed x₃ ⟨r, 0, 1, (parkLane q', 3 / 2)⟩ = ∅ := by
    refine filter_eq_empty_iff.2 fun j _ => ?_
    rintro ⟨hj, h⟩
    simp only [(hne j hj).2.2] at h
    simp only [x₃, Function.update_self] at h
    have := parkLane_mem q'
    induction j using Fin.addCases with
    | left p =>
      have := parkLane_mem p; have := le_outLane g p
      simp only [x₀, state_castAdd, Set.mem_Ioc] at *
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · split_ifs at h1 with hp
        · exact absurd h1 (parkLane_strictMono (show p < q' from hp)).not_gt
        · rw [if_neg hp] at h2; linarith
    | right a =>
      have := loopLane_mem a; have := beyondLane_mem d a
      simp only [x₀, state_natAdd, Set.mem_Ioc] at *
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;> linarith
  have hsame : ∀ (z : Fin (N + k) → ℝ × ℝ) (u : ℝ × ℝ), u.1 = (z r).1 →
      moveLevels z ⟨r, 0, 1, u⟩ = [] := fun z u hu => by
    have : passed z ⟨r, 0, 1, u⟩ = ∅ := filter_eq_empty_iff.2 fun j _ => by
      rintro ⟨-, h | h⟩ <;> simp only [hu] at h <;> linarith [h.1, h.2]
    simp [moveLevels, this]
  have hlev : moveLevels x₀ ⟨r, 0, 1, (outLane g q', -1)⟩ ++ (moveLevels x₁ ⟨r, 0, 1, (d, -1)⟩ ++
      (moveLevels x₂ ⟨r, 0, 1, (d, 3 / 2)⟩ ++
        (moveLevels x₃ ⟨r, 0, 1, (parkLane q', 3 / 2)⟩ ++ []))) =
      (List.range s.card).map fun x => (N - 1 - q + x, true) := by
    classical
    rw [hsame x₀ _ (by rw [hr0]), hsame x₂ _ (by simp [x₂]), moveLevels, hcard, hout,
      if_neg (by simp [x₁]; linarith), moveLevels, hp₄]
    simp only [List.nil_append, card_empty, List.range_zero, List.map_nil, ite_self,
      List.append_nil]
    refine List.map_congr_left fun x hx => Prod.ext rfl ?_
    have hn : ¬ IsOver x₁ ⟨r, 0, 1, (d, -1)⟩ := fun ho => by
      obtain ⟨j, hj⟩ := (card_pos (s := passed x₁ ⟨r, 0, 1, (d, -1)⟩)).1
        (by rw [hcard]; have := List.mem_range.1 hx; omega)
      exact (hbelow j hj).asymm (ho j hj)
    simp [hn]
  have hplaced : ∀ t ∈ Set.Icc t₀ t₁, ∀ u : ℝ × ℝ, u.2 < 0 ∨ 1 < u.2 ∨
      polar g u.1 t ∉ discWithHoles g → Placed g t r u := fun t _ u hu => by
    simpa [r] using hu
  have hlast : ∀ t ∈ Set.Icc t₀ t₁, ∀ j, Placed g t j (state g N d s (q + 1) j) := fun t h j => by
    obtain ⟨x, hx, rfl⟩ := ht t h
    exact placed_state (hx.trans (by norm_num)) s (q + 1) j
  have e₁ : x₁ r = (outLane g q', -1) := Function.update_self ..
  have e₂ : x₂ r = (d, -1) := Function.update_self ..
  have e₃ : x₃ r = (d, 3 / 2) := Function.update_self ..
  rw [← hlev, passSteps, dif_pos hq]
  refine .cons hbase (fun j => (hpos j).1) (fun t h j => ?_) (.inl (by rw [hr0]))
    (fun t h u _ => hplaced t h _ (.inr (.inr ?_)))
    (.cons hinj₁ (fun j => (hpos j).2.1) (fun t h j => ?_)
      (.inr ⟨by simp [x₀], .inr hbelow⟩)
      (fun t h u _ => hplaced t h _ (.inl (by simp [x₀])))
      (.cons hinj₂ (fun j => (hpos j).2.2.1) (fun t h j => ?_) (.inl (by simp [x₀]))
        (fun t h u _ => hplaced t h _ (.inr (.inr ?_)))
        (.cons hinj₃ (fun j => (hpos j).2.2.2) (fun t h j => ?_)
          (.inr ⟨by simp [x₀], .inr (by rw [hp₄]; simp)⟩)
          (fun t h u _ => hplaced t h _ (.inr (.inl (by simp [x₀]; norm_num))))
          (by
            rw [hnew]
            exact .nil (state_injective (by linarith) hd1 _ _) (state_pos (by linarith) _ _)
              fun t h j => hlast t h j))))
  · obtain ⟨x, hx, rfl⟩ := ht t h
    exact placed_state (hx.trans (by norm_num)) s q j
  · rw [hr0]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    exact notMem_of_lt (by linarith) t
  · show Placed g t j (x₁ j)
    by_cases hj : j = r
    · rw [hj, e₁]; exact hplaced t h _ (.inl (by norm_num))
    · rw [(hne j hj).1]; exact hin t h j hj
  · show Placed g t j (x₂ j)
    by_cases hj : j = r
    · rw [hj, e₂]; exact hplaced t h _ (.inl (by norm_num))
    · rw [(hne j hj).2.1]; exact hin t h j hj
  · obtain ⟨x, hx, rfl⟩ := ht t h
    show polar g (x₂ r + u • ((d, (3 / 2 : ℝ)) - x₂ r)).1 _ ∉ _
    rw [e₂]
    simpa using notMem_middle i hx
  · show Placed g t j (x₃ j)
    by_cases hj : j = r
    · rw [hj, e₃]; exact hplaced t h _ (.inr (.inl (by norm_num)))
    · rw [(hne j hj).2.2]; exact hin t h j hj

end Canon.LoopOperator.Picture
