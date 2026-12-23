import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Stretch
import Canon.Other.Proofs.Lemmas.Manifold.Disc.WithHolesPolar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopWord

/-!
# The states of the picture of loops and strands through holes

Seen from an axis in the disc with holes, the loops run at fixed heights inside the thickened
disc, near the axis or just beyond a hole, and the strands run outside it: far out, in a hole,
below, or above near the axis. These are the states of the schedule that draws the loop word.

## Main definitions

* `Canon.LoopOperator.Picture.state`: a state of the schedule;
* `Canon.LoopOperator.Picture.Placed`: loops are inside the handlebody, strands outside.
-/

noncomputable section

open Finset

namespace Canon.LoopOperator.Picture

open BraidSchedule DiscPolar

variable {g k : ℕ} {N : ℕ}

/-- The radius of a loop near the axis. -/
def loopLane (a : Fin k) : ℝ := ((a : ℝ) + 1) / (4 * ((k : ℝ) + 1))

/-- The height of a loop. -/
def loopHeight (a : Fin k) : ℝ := ((a : ℝ) + 1) / ((k : ℝ) + 2)

/-- The radius of a loop beyond a hole at the distance `d` from the axis. -/
def beyondLane (d : ℝ) (a : Fin k) : ℝ := d + 1 + ((a : ℝ) + 1) / (20 * ((k : ℝ) + 1))

/-- The radius of a strand near the axis. -/
def parkLane (q : Fin N) : ℝ := 1 / 2 + ((q : ℝ) + 1) / (2 * ((N : ℝ) + 1))

/-- The radius of a strand outside the disc. -/
def outLane (g : ℕ) (q : Fin N) : ℝ := 7 * g + 8 + q

/-- The loops of `beyond` are beyond the hole at the distance `d`, the others near the axis; the
strands below `P` are above near the axis, the others outside the disc. -/
def state (g N : ℕ) (d : ℝ) (beyond : Finset (Fin k)) (P : ℕ) : Fin (N + k) → ℝ × ℝ :=
  Fin.append (fun q : Fin N => (if (q : ℕ) < P then parkLane q else outLane g q, 3 / 2))
    fun a => (if a ∈ beyond then beyondLane d a else loopLane a, loopHeight a)

@[simp] lemma state_castAdd (d : ℝ) (s : Finset (Fin k)) (P : ℕ) (q : Fin N) :
    state g N d s P (Fin.castAdd k q) =
      (if (q : ℕ) < P then parkLane q else outLane g q, 3 / 2) :=
  Fin.append_left _ _ _

@[simp] lemma state_natAdd (d : ℝ) (s : Finset (Fin k)) (P : ℕ) (a : Fin k) :
    state g N d s P (Fin.natAdd N a) =
      (if a ∈ s then beyondLane d a else loopLane a, loopHeight a) :=
  Fin.append_right _ _ _

/-- With no loop beyond a hole the distance of the hole plays no part. -/
lemma state_empty (d : ℝ) (P : ℕ) :
    state g N d (∅ : Finset (Fin k)) P = state g N 0 (∅ : Finset (Fin k)) P := by
  funext i
  induction i using Fin.addCases <;> simp

/-- A loop inside the thickened disc, or a strand outside it, at an angle. -/
def Placed (g : ℕ) (t : ℝ) (i : Fin (N + k)) (p : ℝ × ℝ) : Prop :=
  Fin.addCases (fun _ : Fin N => p.2 < 0 ∨ 1 < p.2 ∨ polar g p.1 t ∉ discWithHoles g)
    (fun _ : Fin k => polar g p.1 t ∈ interior (discWithHoles g) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) i

@[simp] lemma placed_castAdd (t : ℝ) (q : Fin N) (p : ℝ × ℝ) :
    Placed g t (Fin.castAdd k q) p ↔
      p.2 < 0 ∨ 1 < p.2 ∨ polar g p.1 t ∉ discWithHoles g := by
  simp [Placed]

@[simp] lemma placed_natAdd (t : ℝ) (a : Fin k) (p : ℝ × ℝ) :
    Placed g t (Fin.natAdd N a) p ↔
      polar g p.1 t ∈ interior (discWithHoles g) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  simp [Placed]

lemma loopLane_mem (a : Fin k) : loopLane a ∈ Set.Ioc (0 : ℝ) (1 / 4) := by
  have h : (a : ℝ) + 1 ≤ k := by exact_mod_cast a.isLt
  refine ⟨by unfold loopLane; positivity, ?_⟩
  rw [loopLane, div_le_iff₀ (by positivity)]
  linarith

lemma parkLane_mem (q : Fin N) : parkLane q ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
  have h : (q : ℝ) + 1 ≤ N := by exact_mod_cast q.isLt
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  have : ((q : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold parkLane
  linarith

lemma loopHeight_mem (a : Fin k) : loopHeight a ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : (a : ℝ) + 1 ≤ k := by exact_mod_cast a.isLt
  refine ⟨by unfold loopHeight; positivity, ?_⟩
  rw [loopHeight, div_lt_one (by positivity)]
  linarith

lemma loopHeight_strictMono : StrictMono (loopHeight (k := k)) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold loopHeight
  gcongr

lemma loopLane_strictMono : StrictMono (loopLane (k := k)) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold loopLane
  gcongr

lemma parkLane_strictMono : StrictMono (parkLane (N := N)) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold parkLane
  gcongr

lemma outLane_strictMono : StrictMono (outLane g (N := N)) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold outLane
  linarith

lemma beyondLane_strictMono (d : ℝ) : StrictMono (beyondLane d (k := k)) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold beyondLane
  gcongr

lemma beyondLane_mem (d : ℝ) (a : Fin k) :
    beyondLane d a ∈ Set.Ioc (d + 1) (d + 21 / 20) := by
  have h : (a : ℝ) + 1 ≤ k := by exact_mod_cast a.isLt
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  have : ((a : ℝ) + 1) / (20 * ((k : ℝ) + 1)) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold beyondLane
  linarith

lemma le_outLane (g : ℕ) (q : Fin N) : 7 * (g : ℝ) + 8 ≤ outLane g q :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma holeDistance_mem (i : Fin g) :
    holeDistance g i ∈ Set.Icc (9 / 2 : ℝ) (6 * g + 3) := by
  obtain ⟨h1, h2⟩ := hole_bounds i
  constructor
  · rw [holeDistance, Real.le_sqrt (by norm_num) (by positivity), axisDepth]
    nlinarith
  · rw [holeDistance, Real.sqrt_le_iff, axisDepth]
    exact ⟨by positivity, by nlinarith⟩

/-- The radii of a state are distinct. -/
lemma state_injective {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 6 * g + 3) (s : Finset (Fin k)) (P : ℕ) :
    Function.Injective fun i => (state g N d s P i).1 := by
  have hg := Nat.cast_nonneg (α := ℝ) g
  have cross : ∀ (q : Fin N) (a : Fin k), (state g N d s P (Fin.castAdd k q)).1 ≠
      (state g N d s P (Fin.natAdd N a)).1 := fun q a => by
    have := loopLane_mem a; have := beyondLane_mem d a; have := parkLane_mem q
    have := le_outLane g q
    simp only [state_castAdd, state_natAdd, Set.mem_Ioc] at *
    split_ifs <;> linarith
  intro i j h
  induction i using Fin.addCases with
  | left q =>
    induction j using Fin.addCases with
    | left q' =>
      have := parkLane_mem q; have := parkLane_mem q'
      have := le_outLane g q; have := le_outLane g q'
      simp only [state_castAdd, Set.mem_Ioc] at *
      congr 1
      split_ifs at h
      exacts [parkLane_strictMono.injective h, by linarith, by linarith,
        outLane_strictMono.injective h]
    | right a => exact absurd h (cross q a)
  | right a =>
    induction j using Fin.addCases with
    | left q => exact absurd h.symm (cross q a)
    | right b =>
      have := loopLane_mem a; have := loopLane_mem b
      have := beyondLane_mem d a; have := beyondLane_mem d b
      simp only [state_natAdd, Set.mem_Ioc] at *
      congr 1
      split_ifs at h
      exacts [(beyondLane_strictMono d).injective h, by linarith, by linarith,
        loopLane_strictMono.injective h]

/-- The radii of a state are positive. -/
lemma state_pos {d : ℝ} (h0 : 0 ≤ d) (s : Finset (Fin k)) (P : ℕ) (i : Fin (N + k)) :
    0 < (state g N d s P i).1 := by
  have hg := Nat.cast_nonneg (α := ℝ) g
  induction i using Fin.addCases with
  | left q =>
    have := parkLane_mem q; have := le_outLane g q
    simp only [state_castAdd, Set.mem_Ioc] at *
    split_ifs <;> linarith
  | right a =>
    have := loopLane_mem a; have := beyondLane_mem d a
    simp only [state_natAdd, Set.mem_Ioc] at *
    split_ifs <;> linarith

/-- A count over all strands is a count over the strands of holes and one over the loops. -/
lemma card_filter_append (p : Fin (N + k) → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun q => p (Fin.castAdd k q)).card +
      (univ.filter fun a => p (Fin.natAdd N a)).card := by
  simp only [card_filter, Fin.sum_univ_add]

/-- The strands at angles over a hole that the state puts in place. -/
lemma placed_state {i : Fin g} {x : ℝ} (hx : |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2)
    (s : Finset (Fin k)) (P : ℕ) (j : Fin (N + k)) :
    Placed g (sectorTime g x) j (state g N (holeDistance g i) s P j) := by
  induction j using Fin.addCases with
  | left q =>
    simp only [placed_castAdd, state_castAdd]
    exact .inr (.inl (by norm_num))
  | right a =>
    simp only [placed_natAdd, state_natAdd]
    refine ⟨?_, loopHeight_mem a⟩
    split_ifs
    · exact mem_interior_beyond i hx (beyondLane_mem _ a).1 (beyondLane_mem _ a).2
    · exact mem_interior_of_le (loopLane_mem a).1.le (loopLane_mem a).2 _

/-- With no loop beyond a hole every strand is in place at every angle. -/
lemma placed_base (P : ℕ) (t : ℝ) (j : Fin (N + k)) :
    Placed g t j (state g N 0 ∅ P j) := by
  induction j using Fin.addCases with
  | left q =>
    simp only [placed_castAdd, state_castAdd]
    exact .inr (.inl (by norm_num))
  | right a =>
    simp only [placed_natAdd, state_natAdd, notMem_empty, if_false]
    exact ⟨mem_interior_of_le (loopLane_mem a).1.le (loopLane_mem a).2 _, loopHeight_mem a⟩

end Canon.LoopOperator.Picture
