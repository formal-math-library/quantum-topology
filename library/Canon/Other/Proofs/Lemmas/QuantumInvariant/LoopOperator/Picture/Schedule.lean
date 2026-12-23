import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.Steps

/-!
# The schedule of loops linked with strands through holes

The holes are met round the axis from the last to the first. At each hole the loops that pass
beyond it rise, its strands pass under them and up through it, and the loops return; then all
strands move out again above, and far out neighbouring strands go round one another as told.
This schedule has the letters of the loop word followed by squares, loops inside, strands outside.

## Main definitions

* `Canon.LoopOperator.Picture.moves`: the schedule;
* `Canon.LoopOperator.Picture.signedSquareLevels`: the letters of squares.

## Main results

* `Canon.LoopOperator.Picture.isStretch_moves`: its states, letters and places.
-/

noncomputable section

open Finset

namespace Canon.LoopOperator.Picture

open BraidSchedule DiscPolar

variable {g k : ℕ} (S : Fin k → Finset (Fin g)) (n : Fin g → ℕ)

/-- The centre of the hole met at a place in the order round the axis. -/
def holeCentre (e : Fin g) : ℝ := 3 * ((e.rev : ℝ) + 1)

/-- The number of strands of the first holes in that order. -/
def risen (j : ℕ) : ℕ := ∑ i ∈ univ.filter (fun i : Fin g => (i : ℕ) < j), n i

/-- The moves at one hole. -/
def holeMoves (e : Fin g) : List (BraidMove ((∑ i, n i) + k)) :=
  let d := holeDistance g e.rev
  let c := holeCentre e
  spread (sectorTime g (c + 3 / 2)) (sectorTime g (c + 29 / 20))
      (riseSteps (∑ i, n i) d (outerLoops S e).reverse) ++
    spread (sectorTime g (c + 9 / 20)) (sectorTime g (c - 9 / 20))
      ((List.range (n e)).flatMap fun j => passSteps g k (∑ i, n i) d (strandsBefore n e + j)) ++
    spread (sectorTime g (c - 29 / 20)) (sectorTime g (c - 3 / 2))
      (returnSteps (∑ i, n i) (outerLoops S e))

/-- The strands move out above, the outer ones first. -/
def outSteps (g k N : ℕ) : List (Fin (N + k) × (ℝ × ℝ)) :=
  (List.finRange N).reverse.map fun q => (Fin.castAdd k q, (outLane g q, 3 / 2))

/-- One strand goes round its outer neighbour at the level `j`. -/
def squareSteps (g k : ℕ) {N : ℕ} (b : Fin (N - 1) × Bool) : List (Fin (N + k) × (ℝ × ℝ)) :=
  let q : Fin N := ⟨N - 2 - b.1, by omega⟩
  let r : Fin (N + k) := Fin.castAdd k q
  let z₁ : ℝ := if b.2 then 2 else 6 / 5
  let z₂ : ℝ := if b.2 then 6 / 5 else 2
  [(r, (outLane g q, z₁)), (r, (outLane g q + 3 / 2, z₁)), (r, (outLane g q + 3 / 2, z₂)),
    (r, (outLane g q, z₂)), (r, (outLane g q, 3 / 2))]

/-- The letters of squares. -/
def signedSquareLevels {N : ℕ} (bs : List (Fin (N - 1) × Bool)) : List (ℕ × Bool) :=
  bs.flatMap fun b => [((b.1 : ℕ), b.2), ((b.1 : ℕ), b.2)]

/-- The schedule of the picture. -/
def moves (bs : List (Fin ((∑ i, n i) - 1) × Bool)) : List (BraidMove ((∑ i, n i) + k)) :=
  (List.finRange g).flatMap (holeMoves S n) ++
    spread (sectorTime g (3 / 2)) (1 / 2) (outSteps g k (∑ i, n i)) ++
    spread (1 / 2) (3 / 4) (bs.flatMap (squareSteps g k))

variable {S n}

lemma strandsBefore_eq_risen (e : Fin g) : strandsBefore n e = risen n e := by
  unfold strandsBefore risen
  exact congrArg (fun s => ∑ i ∈ s, n i) (Finset.ext fun i => by simp)

lemma risen_succ (e : Fin g) : risen n (e + 1) = risen n e + n e := by
  unfold risen
  rw [show (univ.filter fun i : Fin g => (i : ℕ) < e + 1) =
      insert e (univ.filter fun i : Fin g => (i : ℕ) < e) from Finset.ext fun i => by
        simp [Fin.ext_iff]; omega, sum_insert (by simp), add_comm]

lemma risen_zero : risen n 0 = 0 := by simp [risen]

lemma risen_self : risen n g = (∑ i, n i) := by simp [risen]

/-- In the list of the loops beyond a hole the later ones are further out. -/
lemma mem_suffix {e : Fin g} {pre suf : List (Fin k)} {a : Fin k}
    (h : outerLoops S e = pre ++ a :: suf) (b : Fin k) : b ∈ suf ↔ a < b ∧ e ∈ S b := by
  have hp : (outerLoops S e).Pairwise (· < ·) := (List.pairwise_lt_finRange k).filter _
  rw [h, List.pairwise_append] at hp
  obtain ⟨-, hp2, hp3⟩ := hp
  rw [List.pairwise_cons] at hp2
  refine ⟨fun hb => ⟨hp2.1 b hb, ?_⟩, fun ⟨hab, hb⟩ => ?_⟩
  · have : b ∈ outerLoops S e := h ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    simpa [outerLoops] using this
  · have : b ∈ pre ++ a :: suf := h ▸ (by simp [outerLoops, hb])
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h' | rfl | h'
    · exact absurd (hp3 b h' a (List.mem_cons_self)) hab.not_gt
    · exact absurd hab (lt_irrefl _)
    · exact h'

lemma loopsPassed_eq {e : Fin g} {pre suf : List (Fin k)} {a : Fin k}
    (h : outerLoops S e = pre ++ a :: suf) :
    (univ.filter fun b => a < b ∧ b ∉ suf.toFinset) = univ.filter fun b => a < b ∧ e ∉ S b := by
  refine filter_congr fun b _ => ?_
  simp only [List.mem_toFinset, mem_suffix h]
  tauto

/-- A time in a sector is that of a ray in it. -/
lemma exists_ray {i : Fin g} {u v t : ℝ} (hu : 0 ≤ u) (hv : v ≤ 3 / 2)
    (ht : t ∈ Set.Icc (sectorTime g (3 * ((i : ℝ) + 1) + v))
      (sectorTime g (3 * ((i : ℝ) + 1) + u))) :
    ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧ u ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t := by
  obtain ⟨x, hx, rfl⟩ := exists_sectorTime_eq ht
  refine ⟨x, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, rfl⟩
  rw [abs_of_nonneg] <;> linarith [hx.1]

/-- A time in the part of a sector before its middle is that of a ray in it. -/
lemma exists_ray_neg {i : Fin g} {u v t : ℝ} (hu : 0 ≤ u) (hv : v ≤ 3 / 2)
    (ht : t ∈ Set.Icc (sectorTime g (3 * ((i : ℝ) + 1) - u))
      (sectorTime g (3 * ((i : ℝ) + 1) - v))) :
    ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧ u ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t := by
  obtain ⟨x, hx, rfl⟩ := exists_sectorTime_eq ht
  refine ⟨x, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, rfl⟩
  rw [abs_of_nonpos] <;> linarith [hx.2]

/-- Waiting at a hole is a stretch. -/
lemma isStretch_wait {i : Fin g} {s : Finset (Fin k)} {P : ℕ} {N : ℕ} {t₀ t₁ : ℝ} (h : t₀ < t₁)
    (ht : ∀ t ∈ Set.Icc t₀ t₁, ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧ sectorTime g x = t) :
    IsStretch (Placed g) t₀ t₁ (state g N (holeDistance g i) s P)
      (state g N (holeDistance g i) s P) [] [] := by
  obtain ⟨h0, h1⟩ := holeDistance_mem i
  have hs : IsSteps (Placed g) t₀ t₁ (state g N (holeDistance g i) s P)
      (state g N (holeDistance g i) s P) [] [] :=
    .nil (state_injective (by linarith) h1 s P) (state_pos (by linarith) s P) fun t ht' j => by
      obtain ⟨x, hx, rfl⟩ := ht t ht'
      exact placed_state hx s P j
  exact hs.isStretch_spread h

/-- The moves at one hole. -/
lemma isStretch_holeMoves (e : Fin g) :
    IsStretch (Placed g) (sectorTime g (holeCentre e + 3 / 2))
      (sectorTime g (holeCentre e - 3 / 2))
      (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) (strandsBefore n e))
      (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) (strandsBefore n e + n e))
      (holeMoves S n e) (holeLevels S n e) := by
  set i := e.rev
  set d := holeDistance g i
  set P := strandsBefore n e
  obtain ⟨hd0, hd1⟩ := holeDistance_mem i
  have hlt : ∀ {u v : ℝ}, u < v →
      sectorTime g (holeCentre e + v) < sectorTime g (holeCentre e + u) := fun h =>
    sectorTime_strictAnti g (by linarith)
  have hgt : ∀ {u v : ℝ}, u < v →
      sectorTime g (holeCentre e - u) < sectorTime g (holeCentre e - v) := fun h =>
    sectorTime_strictAnti g (by linarith)
  have hPn : P + n e ≤ (∑ i, n i) := strandsBefore_add_le n e
  have hA : ∀ t ∈ Set.Icc (sectorTime g (holeCentre e + 3 / 2))
      (sectorTime g (holeCentre e + 29 / 20)), ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧
        29 / 20 ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t := fun t ht =>
    exists_ray (by norm_num) le_rfl ht
  have hC : ∀ t ∈ Set.Icc (sectorTime g (holeCentre e - 29 / 20))
      (sectorTime g (holeCentre e - 3 / 2)), ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2 ∧
        29 / 20 ≤ |x - 3 * ((i : ℝ) + 1)| ∧ sectorTime g x = t := fun t ht =>
    exists_ray_neg (by norm_num) le_rfl ht
  have hB : ∀ t ∈ Set.Icc (sectorTime g (holeCentre e + 9 / 20))
      (sectorTime g (holeCentre e - 9 / 20)), ∃ x, |x - 3 * ((i : ℝ) + 1)| ≤ 9 / 20 ∧
        sectorTime g x = t := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := exists_sectorTime_eq ht
    have : holeCentre e = 3 * ((i : ℝ) + 1) := rfl
    exact ⟨x, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  have hrise : ∀ suf pre, outerLoops S e = pre ++ suf → IsSteps (Placed g)
      (sectorTime g (holeCentre e + 3 / 2)) (sectorTime g (holeCentre e + 29 / 20))
      (state g (∑ i, n i) d ∅ P) (state g (∑ i, n i) d suf.toFinset P)
      (riseSteps (∑ i, n i) d suf.reverse)
      (suf.reverse.flatMap fun a => riseLevels n a (loopsPassed S e a + P)) := by
    intro suf
    induction suf with
    | nil =>
      exact fun _ _ => .nil (state_injective (by linarith) hd1 _ _) (state_pos (by linarith) _ _)
        fun t ht j => by
          obtain ⟨x, hx, -, rfl⟩ := hA t ht
          exact placed_state hx _ P j
    | cons a suf ih =>
      intro pre h
      have h1 := ih (pre ++ [a]) (by rw [h]; simp)
      have h2 := isSteps_rise_one (N := (∑ i, n i)) (P := P) (s := suf.toFinset) (a := a) (by omega)
        (by simp [mem_suffix h]) (fun b hb => ((mem_suffix h b).1 (List.mem_toFinset.1 hb)).1) hA
      rw [loopsPassed_eq h] at h2
      rw [List.toFinset_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
        riseSteps, List.map_append]
      exact h1.append h2
  have hret : ∀ suf pre, outerLoops S e = pre ++ suf → IsSteps (Placed g)
      (sectorTime g (holeCentre e - 29 / 20)) (sectorTime g (holeCentre e - 3 / 2))
      (state g (∑ i, n i) d suf.toFinset (P + n e)) (state g (∑ i, n i) d ∅ (P + n e))
      (returnSteps (∑ i, n i) suf)
      (suf.flatMap fun a => returnLevels n a (loopsPassed S e a + P + n e)) := by
    intro suf
    induction suf with
    | nil =>
      exact fun _ _ => .nil (state_injective (by linarith) hd1 _ _) (state_pos (by linarith) _ _)
        fun t ht j => by
          obtain ⟨x, hx, -, rfl⟩ := hC t ht
          exact placed_state hx _ _ j
    | cons a suf ih =>
      intro pre h
      have h1 := ih (pre ++ [a]) (by rw [h]; simp)
      have h2 := isSteps_return_one (N := (∑ i, n i)) (P := P + n e) (s := suf.toFinset) (a := a)
        hPn
        (by simp [mem_suffix h]) (fun b hb => ((mem_suffix h b).1 (List.mem_toFinset.1 hb)).1) hC
      rw [loopsPassed_eq h, ← add_assoc] at h2
      rw [List.toFinset_cons, List.flatMap_cons]
      exact h2.append h1
  have hcard : (outerLoops S e).toFinset.card = (outerLoops S e).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)
  have hpass := IsSteps.flatMap_range (Q := Placed g) (a := sectorTime g (holeCentre e + 9 / 20))
    (b := sectorTime g (holeCentre e - 9 / 20))
    (f := fun j => state g (∑ i, n i) d (outerLoops S e).toFinset (P + j))
    (l := fun j => passSteps g k (∑ i, n i) d (P + j))
    (w := fun j => passLevels n (P + j) (outerLoops S e).length)
    (.nil (state_injective (by linarith) hd1 _ _) (state_pos (by linarith) _ _) fun t ht j => by
      obtain ⟨x, hx, rfl⟩ := hB t ht
      exact placed_state (hx.trans (by norm_num)) _ _ j)
    (n e) fun j hj => by
      have := isSteps_pass (N := (∑ i, n i)) (k := k) (i := i) (s := (outerLoops S e).toFinset)
        (q := P + j) (by omega) hB
      rwa [hcard] at this
  have wait₁ := isStretch_wait (k := k) (i := i) (s := (outerLoops S e).toFinset) (P := P)
    (N := (∑ i, n i)) (hlt (show (9 / 20 : ℝ) < 29 / 20 by norm_num)) fun t ht => by
      obtain ⟨x, hx, -, e'⟩ := exists_ray (i := i) (by norm_num) (by norm_num) ht
      exact ⟨x, hx, e'⟩
  have wait₂ := isStretch_wait (k := k) (i := i) (s := (outerLoops S e).toFinset) (P := P + n e)
    (N := (∑ i, n i)) (hgt (show (9 / 20 : ℝ) < 29 / 20 by norm_num)) fun t ht => by
      obtain ⟨x, hx, -, e'⟩ := exists_ray_neg (i := i) (by norm_num) (by norm_num) ht
      exact ⟨x, hx, e'⟩
  have hmid : sectorTime g (holeCentre e + 9 / 20) < sectorTime g (holeCentre e - 9 / 20) :=
    sectorTime_strictAnti g (by linarith)
  have all := ((((hrise (outerLoops S e) [] rfl).isStretch_spread
    (hlt (by norm_num))).trans wait₁).trans
    ((by simpa using hpass : IsSteps _ _ _ (state g (∑ i, n i) d (outerLoops S e).toFinset P) _ _ _
      ).isStretch_spread hmid)).trans
    (wait₂.trans ((hret (outerLoops S e) [] rfl).isStretch_spread (hgt (by norm_num))))
  rw [state_empty d P, state_empty d (P + n e)] at all
  simpa [holeMoves, holeLevels, d, i, P, List.append_assoc] using all

/-- The first holes in turn. -/
lemma isStretch_holes : ∀ j ≤ g,
    IsStretch (Placed g) 0 (sectorTime g (3 * ((g : ℝ) - j) + 3 / 2))
      (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0)
      (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) (risen n j))
      (((List.finRange g).take j).flatMap (holeMoves S n))
      (((List.finRange g).take j).flatMap (holeLevels S n))
  | 0, _ => by
    have h : IsSteps (Placed g) 0 (sectorTime g (3 * ((g : ℝ) - (0 : ℕ)) + 3 / 2))
        (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0) (state g (∑ i, n i) 0 ∅ 0) [] [] :=
      .nil (state_injective le_rfl (by positivity) _ _) (state_pos le_rfl _ _)
        fun t _ i => placed_base _ t i
    simpa [risen_zero, spread] using h.isStretch_spread (sectorTime_mem g _).1
  | j + 1, hj => by
    set e : Fin g := ⟨j, hj⟩
    have h := isStretch_holeMoves (S := S) (n := n) e
    have hc : holeCentre e = 3 * ((g : ℝ) - j) := by
      rw [holeCentre, Fin.val_rev, Nat.cast_sub (by omega)]
      simp [e]
      ring
    rw [hc, strandsBefore_eq_risen, show (e : ℕ) = j from rfl] at h
    have h' := (isStretch_holes j (by omega)).trans h
    rw [List.take_add_one, List.flatMap_append, List.flatMap_append,
      List.getElem?_eq_getElem (by simpa using hj), show risen n (j + 1) = _ from risen_succ e]
    have e2 : 3 * ((g : ℝ) - ((j + 1 : ℕ) : ℝ)) + 3 / 2 = 3 * ((g : ℝ) - j) - 3 / 2 := by
      push_cast; ring
    rw [e2]
    simpa [e] using h'

/-- The strands move back out. -/
lemma isSteps_out {N : ℕ} {t₀ t₁ : ℝ} :
    IsSteps (Placed g) t₀ t₁ (state g N 0 (∅ : Finset (Fin k)) N) (state g N 0 ∅ 0)
      (outSteps g k N) [] := by
  have key : ∀ j ≤ N, IsSteps (Placed g) t₀ t₁ (state g N 0 (∅ : Finset (Fin k)) j)
      (state g N 0 ∅ 0)
      (((List.finRange N).take j).reverse.map fun q => (Fin.castAdd k q, (outLane g q, 3 / 2)))
      [] := by
    intro j
    induction j with
    | zero =>
      exact fun _ => .nil (state_injective le_rfl (by positivity) _ _) (state_pos le_rfl _ _)
        fun t _ i => placed_base 0 t i
    | succ j ih =>
      intro hj
      set q : Fin N := ⟨j, hj⟩
      have hpas : passed (state g N 0 (∅ : Finset (Fin k)) (j + 1))
          ⟨Fin.castAdd k q, 0, 1, (outLane g q, 3 / 2)⟩ = ∅ := by
        refine filter_eq_empty_iff.2 fun i _ => ?_
        rintro ⟨hi, h⟩
        have := parkLane_mem q; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
        simp only [state_castAdd, show (q : ℕ) < j + 1 from Nat.lt_succ_self j, if_true,
          Set.mem_Ioc] at *
        induction i using Fin.addCases with
        | left p =>
          have := parkLane_mem p; have := le_outLane g p
          simp only [state_castAdd, Set.mem_Ioc] at *
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 with hp
          · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hp) with hp' | hp'
            · exact hi (by rw [show p = q from Fin.ext hp'])
            · exact absurd h1 (parkLane_strictMono (show p < q from hp')).not_gt
          · exact absurd h2 (outLane_strictMono (show q < p from by
              show j < (p : ℕ); omega)).not_gt
          · linarith
          · linarith
        | right a =>
          have := loopLane_mem a
          simp only [state_natAdd, notMem_empty, if_false, Set.mem_Ioc] at *
          rcases h with h | h <;> linarith [h.1, h.2]
      have hnew : Function.update (state g N 0 (∅ : Finset (Fin k)) (j + 1)) (Fin.castAdd k q)
          (outLane g q, 3 / 2) = state g N 0 ∅ j := by
        funext i
        by_cases hi : i = Fin.castAdd k q
        · subst hi; simp only [Function.update_self, state_castAdd, q, lt_irrefl, if_false]
        · rw [Function.update_of_ne hi]
          induction i using Fin.addCases with
          | left p =>
            have hp : (p : ℕ) ≠ j := fun h => hi (by rw [show p = q from Fin.ext h])
            simp only [state_castAdd, show (p : ℕ) < j + 1 ↔ (p : ℕ) < j by omega]
          | right a => simp
      have h0 : moveLevels (state g N 0 (∅ : Finset (Fin k)) (j + 1))
          ⟨Fin.castAdd k q, 0, 1, (outLane g q, 3 / 2)⟩ = [] := by
        simp [moveLevels, hpas]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj), Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
        List.map_cons, ← List.append_nil ([] : List (ℕ × Bool))]
      have hstep := IsSteps.cons (Q := Placed g) (a := t₀) (b := t₁)
        (i := Fin.castAdd k q) (p := (outLane g q, (3 / 2 : ℝ)))
        (state_injective le_rfl (by positivity) ∅ (j + 1)) (state_pos le_rfl ∅ (j + 1))
        (fun t _ i => placed_base (j + 1) t i)
        (.inr ⟨by simp, .inr (by rw [hpas]; simp)⟩)
        (fun t _ u _ => by simp; norm_num) (by rw [hnew]; exact ih (by omega))
      rw [h0] at hstep
      simpa [q] using hstep
  have h := key N le_rfl
  rwa [List.take_of_length_le (by simp)] at h

/-- One strand goes round its neighbour. -/
lemma isSteps_square {N : ℕ} {t₀ t₁ : ℝ} (b : Fin (N - 1) × Bool) :
    IsSteps (Placed g) t₀ t₁ (state g N 0 (∅ : Finset (Fin k)) 0) (state g N 0 ∅ 0)
      (squareSteps g k b) [((b.1 : ℕ), b.2), ((b.1 : ℕ), b.2)] := by
  classical
  obtain ⟨⟨j, hj⟩, pos⟩ := b
  set q : Fin N := ⟨N - 2 - j, by omega⟩
  set q' : Fin N := ⟨N - 1 - j, by omega⟩
  set r : Fin (N + k) := Fin.castAdd k q
  set r' : Fin (N + k) := Fin.castAdd k q'
  set x := state g N 0 (∅ : Finset (Fin k)) 0
  set z₁ : ℝ := if pos then 2 else 6 / 5
  set z₂ : ℝ := if pos then 6 / 5 else 2
  have hz : 1 < z₁ ∧ 1 < z₂ := by constructor <;> simp only [z₁, z₂] <;> split_ifs <;> norm_num
  have hqq : outLane g q' = outLane g q + 1 := by
    have : ((q' : ℕ) : ℝ) = (q : ℕ) + 1 := by
      norm_cast
      show N - 1 - j = N - 2 - j + 1
      omega
    simp only [outLane, this]
    ring
  have hxr : x r = (outLane g q, 3 / 2) := by simp [x, r]
  have hxr' : x r' = (outLane g q', 3 / 2) := by simp [x, r']
  have hrr : r' ≠ r := fun h => by
    have := congrArg (fun i => ((x i).1)) h
    simp only [hxr, hxr', hqq] at this
    linarith
  have hinj : Function.Injective fun i => (x i).1 := state_injective le_rfl (by positivity) _ _
  have hfar : ∀ i, (x i).1 ≠ outLane g q + 3 / 2 ∧ (i ≠ r → i ≠ r' →
      ¬ ((x i).1 ∈ Set.Ioo (outLane g q) (outLane g q + 3 / 2))) := by
    intro i
    induction i using Fin.addCases with
    | left p =>
      simp only [x, state_castAdd, Nat.not_lt_zero, if_false, outLane]
      refine ⟨fun h => ?_, fun h1 h2 ⟨h3, h4⟩ => ?_⟩
      · have : (2 * (p : ℕ) : ℝ) = ((2 * (q : ℕ) + 3 : ℕ) : ℝ) := by push_cast; linarith
        have := (Nat.cast_mul (α := ℝ) 2 p).trans this
        have := Nat.cast_inj.1 this
        omega
      · have h3' : (q : ℕ) < p := by exact_mod_cast (by linarith : ((q : ℕ) : ℝ) < (p : ℕ))
        have h4' : (p : ℕ) < q + 2 := by
          have : ((p : ℕ) : ℝ) < (((q : ℕ) + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact h2 (by
          simp only [r']
          rw [show p = q' from Fin.ext (by show (p : ℕ) = N - 1 - j; simp [q] at h3' h4'; omega)])
    | right a =>
      have := loopLane_mem a; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
      simp only [x, state_natAdd, notMem_empty, if_false, Set.mem_Ioc] at *
      exact ⟨by linarith, fun _ _ h => by linarith [h.1]⟩
  -- the states with the strand at a place and height
  have upd_inj : ∀ u : ℝ × ℝ, (u.1 = outLane g q ∨ u.1 = outLane g q + 3 / 2) →
      (Function.Injective fun i => (Function.update x r u i).1) := fun u hu i l h => by
    rcases hu with hu | hu <;> by_cases hi : i = r <;> by_cases hl : l = r
    all_goals simp [hi, hl, hu] at h
    · rw [hi, hl]
    · exact absurd (hinj (show (x r).1 = (x l).1 by rw [hxr]; exact h)) (Ne.symm hl)
    · exact absurd (hinj (show (x i).1 = (x r).1 by rw [hxr]; exact h)) hi
    · exact hinj h
    · rw [hi, hl]
    · exact absurd h.symm (hfar l).1
    · exact absurd h (hfar i).1
    · exact hinj h
  have upd_pos : ∀ u : ℝ × ℝ, (u.1 = outLane g q ∨ u.1 = outLane g q + 3 / 2) →
      ∀ i, 0 < (Function.update x r u i).1 := fun u hu i => by
    by_cases hi : i = r
    · have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
      rw [hi, Function.update_self]
      rcases hu with hu | hu <;> linarith
    · rw [Function.update_of_ne hi]; exact state_pos le_rfl _ _ i
  have upd_placed : ∀ u : ℝ × ℝ, 1 < u.2 → ∀ t ∈ Set.Icc t₀ t₁, ∀ i,
      Placed g t i (Function.update x r u i) := fun u hu t _ i => by
    by_cases hi : i = r
    · rw [hi, Function.update_self]; simp [r, hu]
    · rw [Function.update_of_ne hi]; exact placed_base 0 t i
  have upd_seg : ∀ u v : ℝ × ℝ, 1 < u.2 → 1 < v.2 → ∀ t ∈ Set.Icc t₀ t₁,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Placed g t r (Function.update x r u r + s • (v - Function.update x r u r)) := by
    intro u v hu hv t _ s hs
    rw [Function.update_self]
    simp only [r, placed_castAdd, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    refine .inr (.inl ?_)
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · simp [← h0]; exact hu
    · nlinarith [hs.2]
  have hsame : ∀ (y : Fin (N + k) → ℝ × ℝ) (u : ℝ × ℝ), u.1 = (y r).1 →
      moveLevels y ⟨r, 0, 1, u⟩ = [] := fun y u hu => by
    have : passed y ⟨r, 0, 1, u⟩ = ∅ := filter_eq_empty_iff.2 fun i _ => by
      rintro ⟨-, h | h⟩ <;> simp only [hu] at h <;> linarith [h.1, h.2]
    simp [moveLevels, this]
  have hp : ∀ (z : ℝ) (a c : ℝ), (a = outLane g q ∧ c = a + 3 / 2) ∨
      (c = outLane g q ∧ a = c + 3 / 2) →
      passed (Function.update x r (a, z)) ⟨r, 0, 1, (c, z)⟩ = {r'} := by
    intro z a c hac
    ext i
    simp only [passed, mem_filter, mem_univ, true_and, Function.update_self, mem_singleton]
    by_cases hi : i = r
    · subst hi; simp [hrr.symm]
    rw [Function.update_of_ne hi]
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hi, ?_⟩⟩
    · by_contra hi'
      refine (hfar i).2 hi hi' ?_
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact ⟨h1, h2⟩ | linarith
    · subst h
      rw [hxr', hqq]
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
  have hcount : (univ.filter fun i => outLane g q < (x i).1).card = j + 1 ∧
      ∀ z, outside (Function.update x r (outLane g q, z))
        ⟨r, 0, 1, (outLane g q + 3 / 2, z)⟩ = j + 1 ∧
      outside (Function.update x r (outLane g q + 3 / 2, z)) ⟨r, 0, 1, (outLane g q, z)⟩ = j := by
    have h1 : (univ.filter fun i => outLane g q < (x i).1).card = j + 1 := by
      rw [card_filter_append]
      have e1 : (univ.filter fun p : Fin N => outLane g q < (x (Fin.castAdd k p)).1) = Ioi q :=
        Finset.ext fun p => by simpa [x] using outLane_strictMono.lt_iff_lt
      have e2 : (univ.filter fun a : Fin k => outLane g q < (x (Fin.natAdd N a)).1) = ∅ :=
        filter_eq_empty_iff.2 fun a _ => by
          have := loopLane_mem a; have := le_outLane g q; have := Nat.cast_nonneg (α := ℝ) g
          simp only [x, state_natAdd, notMem_empty, if_false, Set.mem_Ioc, not_lt] at *
          linarith
      rw [e1, e2, Fin.card_Ioi, card_empty]
      show N - 1 - (N - 2 - j) + 0 = j + 1
      omega
    refine ⟨h1, fun z => ⟨?_, ?_⟩⟩
    · rw [← h1]
      simp only [outside, Function.update_self]
      exact congrArg card (filter_congr fun i _ => by
        by_cases hi : i = r
        · simp [hi, hxr]
        · rw [Function.update_of_ne hi])
    · have e3 : (univ.filter fun i => outLane g q < (x i).1) =
          insert r' (univ.filter fun i => outLane g q + 3 / 2 < (x i).1) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        refine ⟨fun h => ?_, ?_⟩
        · by_contra hn
          simp only [not_or, not_lt] at hn
          refine (hfar i).2 (fun e => by rw [e, hxr] at h; exact lt_irrefl _ h) hn.1
            ⟨h, lt_of_le_of_ne hn.2 (hfar i).1⟩
        · rintro (rfl | h)
          · rw [hxr', hqq]; linarith
          · linarith
      rw [e3, card_insert_of_notMem (by simp [hxr', hqq]; linarith), add_left_inj] at h1
      rw [← h1]
      simp only [outside, Function.update_self]
      exact congrArg card (filter_congr fun i _ => by
        by_cases hi : i = r
        · simp [hi, hxr]; linarith
        · rw [Function.update_of_ne hi])
  obtain ⟨-, hcount⟩ := hcount
  have hside : ∀ (z : ℝ) (a c : ℝ), (a = outLane g q ∧ c = a + 3 / 2) ∨
      (c = outLane g q ∧ a = c + 3 / 2) →
      (IsOver (Function.update x r (a, z)) ⟨r, 0, 1, (c, z)⟩ ↔ 3 / 2 < z) := by
    intro z a c hac
    simp [IsOver, hp z a c hac, hxr', Function.update_of_ne hrr]
  have hlev : moveLevels x ⟨r, 0, 1, (outLane g q, z₁)⟩ ++
      (moveLevels (Function.update x r (outLane g q, z₁)) ⟨r, 0, 1, (outLane g q + 3 / 2, z₁)⟩ ++
      (moveLevels (Function.update x r (outLane g q + 3 / 2, z₁))
        ⟨r, 0, 1, (outLane g q + 3 / 2, z₂)⟩ ++
      (moveLevels (Function.update x r (outLane g q + 3 / 2, z₂)) ⟨r, 0, 1, (outLane g q, z₂)⟩ ++
      (moveLevels (Function.update x r (outLane g q, z₂)) ⟨r, 0, 1, (outLane g q, 3 / 2)⟩ ++
        [])))) = [(j, pos), (j, pos)] := by
    rw [hsame x _ (by rw [hxr]), hsame (Function.update x r (outLane g q + 3 / 2, z₁)) _ (by simp),
      hsame (Function.update x r (outLane g q, z₂)) _ (by simp)]
    simp only [moveLevels, hp _ _ _ (.inl ⟨rfl, rfl⟩), hp _ _ _ (.inr ⟨rfl, rfl⟩), (hcount _).1,
      (hcount _).2, hside _ _ _ (.inl ⟨rfl, rfl⟩), hside _ _ _ (.inr ⟨rfl, rfl⟩),
      Function.update_self, card_singleton]
    rw [if_pos (by linarith), if_neg (by linarith)]
    cases pos <;> norm_num [z₁, z₂, List.range_succ]
  rw [← hlev]
  have side : ∀ (z : ℝ), z ≠ 3 / 2 → ∀ (a c : ℝ), (a = outLane g q ∧ c = a + 3 / 2) ∨
      (c = outLane g q ∧ a = c + 3 / 2) →
      IsOver (Function.update x r (a, z)) ⟨r, 0, 1, (c, z)⟩ ∨
      ∀ i ∈ passed (Function.update x r (a, z)) ⟨r, 0, 1, (c, z)⟩,
        (Function.update x r (a, z) r).2 < (Function.update x r (a, z) i).2 := by
    intro z hz' a c hac
    rcases lt_or_gt_of_ne hz' with h | h
    · refine .inr fun i hi => ?_
      rw [hp z a c hac, mem_singleton] at hi
      subst hi
      simp [Function.update_of_ne hrr, hxr', h]
    · exact .inl ((hside z a c hac).2 h)
  have hne₁ : z₁ ≠ 3 / 2 ∧ z₂ ≠ 3 / 2 := by
    constructor <;> simp only [z₁, z₂] <;> split_ifs <;> norm_num
  have hx0 : Function.update x r (x r) = x := Function.update_eq_self ..
  show IsSteps (Placed g) t₀ t₁ x x [(r, (outLane g q, z₁)), (r, (outLane g q + 3 / 2, z₁)),
    (r, (outLane g q + 3 / 2, z₂)), (r, (outLane g q, z₂)), (r, (outLane g q, 3 / 2))] _
  refine .cons hinj (state_pos le_rfl _ _) (fun t _ i => placed_base 0 t i) (.inl (by rw [hxr]))
    (fun t ht s hs => by
      have h := upd_seg (x r) (outLane g q, z₁) (by rw [hxr]; norm_num) hz.1 t ht s hs
      rwa [hx0] at h) ?_
  refine .cons (upd_inj _ (.inl rfl)) (upd_pos _ (.inl rfl)) (upd_placed _ hz.1)
    (.inr ⟨by simp, side z₁ hne₁.1 _ _ (.inl ⟨rfl, rfl⟩)⟩) (upd_seg _ _ hz.1 hz.1) ?_
  rw [Function.update_idem]
  refine .cons (upd_inj _ (.inr rfl)) (upd_pos _ (.inr rfl)) (upd_placed _ hz.1)
    (.inl (by simp)) (upd_seg _ _ hz.1 hz.2) ?_
  rw [Function.update_idem]
  refine .cons (upd_inj _ (.inr rfl)) (upd_pos _ (.inr rfl)) (upd_placed _ hz.2)
    (.inr ⟨by simp, side z₂ hne₁.2 _ _ (.inr ⟨rfl, rfl⟩)⟩) (upd_seg _ _ hz.2 hz.2) ?_
  rw [Function.update_idem]
  refine .cons (upd_inj _ (.inl rfl)) (upd_pos _ (.inl rfl)) (upd_placed _ hz.2)
    (.inl (by simp)) (upd_seg _ _ hz.2 (by norm_num)) ?_
  rw [Function.update_idem, ← hxr, hx0]
  exact .nil hinj (state_pos le_rfl _ _) fun t _ i => placed_base 0 t i

/-- The squares. -/
lemma isSteps_squares {N : ℕ} {t₀ t₁ : ℝ} : ∀ bs : List (Fin (N - 1) × Bool),
    IsSteps (Placed g) t₀ t₁ (state g N 0 (∅ : Finset (Fin k)) 0) (state g N 0 ∅ 0)
      (bs.flatMap (squareSteps g k)) (signedSquareLevels bs)
  | [] => .nil (state_injective le_rfl (by positivity) _ _) (state_pos le_rfl _ _)
      fun t _ i => placed_base 0 t i
  | b :: bs => (isSteps_square b).append (isSteps_squares bs)

variable (S n) in
/-- The schedule goes once round from the state with every loop near the axis and every strand
outside back to it, keeping loops and strands in place, with the letters of the loop word followed
by the squares. -/
theorem isStretch_moves (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    IsStretch (Placed g) 0 (3 / 4) (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0)
      (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0) (moves S n bs)
      (loopLevels S n ++ signedSquareLevels bs) := by
  have h1 := isStretch_holes (S := S) (n := n) g le_rfl
  rw [risen_self, List.take_of_length_le (by simp), sub_self, mul_zero, zero_add] at h1
  have h2 := (isSteps_out (g := g) (k := k) (N := (∑ i, n i)) (t₀ := sectorTime g (3 / 2))
    (t₁ := 1 / 2)).isStretch_spread (sectorTime_mem g _).2
  have h3 := (isSteps_squares (g := g) (k := k) (t₀ := 1 / 2) (t₁ := 3 / 4) bs).isStretch_spread
    (by norm_num)
  simpa [moves, loopLevels, List.append_assoc] using (h1.trans h2).trans h3

end Canon.LoopOperator.Picture
