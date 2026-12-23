import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# The chord diagram of a closed walk

A closed walk in a band graph, its first edge kept apart, gives a chord diagram with one component
and a layout of it: the first edge runs at a quarter of the band's half width to one side, the
other edges between an eighth on either side, and each chord is above the earlier ones.
-/

noncomputable section

open Set Canon.ChordCalculus

namespace Canon.Skein.BandModel

/-- A closed walk in a band graph: `step i` is an edge with its direction, `true` from the first
square to the last. The first step is forwards. -/
structure ClosedWalk {F : Type*} (G : BandData F) where
  /-- One less than the number of steps. -/
  size : ℕ
  /-- The steps. -/
  step : Fin (size + 1) → Fin G.numEdges × Bool
  forward : (step 0).2 = true
  chain : ∀ i, G.sideSquare ((step i).1, (step i).2) =
    G.sideSquare ((step (i + 1)).1, !(step (i + 1)).2)

namespace ClosedWalk

variable {F : Type*} {G : BandData F} (w : ClosedWalk G) (above : Bool)

/-- The strand number of a step; the first is above all the others, or below them. -/
def label (i : Fin (w.size + 1)) : ℕ :=
  if i = 0 then (bif above then w.size + 1 else 0) else i

/-- The step with a given strand number. -/
def index (j : ℕ) : Fin (w.size + 1) :=
  if h : j ≠ w.label above 0 ∧ j < w.size + 1 then ⟨j, h.2⟩ else 0

/-- The number of a step determines it. -/
lemma index_label (i : Fin (w.size + 1)) : w.index above (w.label above i) = i := by
  rw [index]
  by_cases hi : i = 0
  · rw [dif_neg (fun h => h.1 (by rw [hi])), hi]
  · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
    have h : w.label above i = i := if_neg hi
    have h0 : w.label above 0 = bif above then w.size + 1 else 0 := if_pos rfl
    rw [dif_pos ⟨by rw [h, h0]; cases above <;> simp <;> omega, by rw [h]; exact i.2⟩]
    exact Fin.ext h

/-- The port at which a step leaves its band. -/
def exitPort (i : Fin (w.size + 1)) : Port (Fin G.numEdges) :=
  (((w.step i).1, w.label above i), (w.step i).2)

/-- The port at which a step enters its band. -/
def entryPort (i : Fin (w.size + 1)) : Port (Fin G.numEdges) :=
  partner (w.exitPort above i)

/-- The chord after a step. -/
def chord (i : Fin (w.size + 1)) : Port (Fin G.numEdges) × Port (Fin G.numEdges) :=
  (w.exitPort above i, w.entryPort above (i + 1))

/-- The chord diagram of the walk, the last chord uppermost. -/
def state : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)) :=
  (List.finRange (w.size + 1)).reverse.map (w.chord above)

variable {w above}

lemma exitPort_injective : Function.Injective (w.exitPort above) := fun i j h => by
  simpa [exitPort, index_label] using
    congrArg (fun p : Port (Fin G.numEdges) => w.index above p.1.2) h

lemma entryPort_injective : Function.Injective (w.entryPort above) := fun i j h => by
  refine exitPort_injective (w := w) (above := above) ?_
  simpa [entryPort, partner, Prod.ext_iff] using h

lemma exitPort_ne_entryPort (i j : Fin (w.size + 1)) :
    w.exitPort above i ≠ w.entryPort above j := fun h => by
  have hij : i = j := by
    simpa [index_label, entryPort, exitPort, partner] using
      congrArg (fun p : Port (Fin G.numEdges) => w.index above p.1.2) h
  subst hij
  simpa [entryPort, exitPort, partner] using congrArg Prod.snd h

/-- A port is an end of the diagram if it is the exit or the entry of a step. -/
lemma mem_ends_state {p : Port (Fin G.numEdges)} :
    p ∈ ends (w.state above) ↔ ∃ i, p = w.exitPort above i ∨ p = w.entryPort above i := by
  simp only [ends, state, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨c, ⟨i, rfl⟩, hp⟩
    simp only [chord, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨i, .inl rfl⟩, ⟨i + 1, .inr rfl⟩]
  · rintro ⟨i, rfl | rfl⟩
    exacts [⟨_, ⟨i, rfl⟩, by simp [chord]⟩, ⟨_, ⟨i - 1, rfl⟩, by simp [chord]⟩]

variable (w above)

/-- The exit of a step is an end. -/
lemma exitPort_mem (i : Fin (w.size + 1)) : w.exitPort above i ∈ ends (w.state above) :=
  mem_ends_state.2 ⟨i, .inl rfl⟩

/-- The entry of a step is an end. -/
lemma entryPort_mem (i : Fin (w.size + 1)) : w.entryPort above i ∈ ends (w.state above) :=
  mem_ends_state.2 ⟨i, .inr rfl⟩

/-- The diagram of a walk is a state. -/
lemma isState : IsState (fun s => (G.sideSquare s : ℕ)) (w.state above) := by
  refine ⟨?_, fun p hp => ?_, fun c hc => ?_⟩
  · have hchord : ∀ i j, i ≠ j → List.Disjoint
        [(w.chord above i).1, (w.chord above i).2] [(w.chord above j).1, (w.chord above j).2] := by
      intro i j hij p hp hq
      simp only [chord, List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with h | h
      · exact hij (exitPort_injective h)
      · exact exitPort_ne_entryPort _ _ h
      · exact exitPort_ne_entryPort _ _ h.symm
      · exact hij (by simpa using entryPort_injective h)
    rw [ends, state, List.flatMap_map]
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · simpa [chord] using exitPort_ne_entryPort (w := w) (above := above) i (i + 1)
    · exact (List.nodup_reverse.2 (List.nodup_finRange _)).pairwise_of_forall_ne
        fun i _ j _ h => hchord i j h
  · obtain ⟨i, rfl | rfl⟩ := mem_ends_state.1 hp
    · exact w.entryPort_mem above i
    · rw [entryPort, partner, partner]
      simpa using w.exitPort_mem above i
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    simpa [chord, entryPort, exitPort, partner, side] using congrArg Fin.val (w.chain i)

/-- The mate of an exit is the next entry. -/
lemma mate_exitPort (i : Fin (w.size + 1)) :
    mate (w.state above) (w.exitPort above i) = w.entryPort above (i + 1) :=
  (mate_of_mem (w.isState above).nodup (c := w.chord above i)
    (List.mem_map.2 ⟨i, by simp, rfl⟩)).1

/-- The place of a strand across its band. -/
def place (j : ℕ) : ℝ :=
  if j = w.label above 0 then (bif above then 1 / 4 else -(1 / 4))
  else -(1 / 8) + (j : ℝ) / (4 * (w.size + 1))

/-- The number of the chord at a port. -/
def chordIndex (p : Port (Fin G.numEdges)) : Fin (w.size + 1) :=
  if p.2 = (w.step (w.index above p.1.2)).2 then w.index above p.1.2 else w.index above p.1.2 - 1

/-- The layout of the walk. -/
def layout : Layout (Fin G.numEdges) where
  pos r := w.place above r.2
  radius _ := min (1 / 50) (G.width / (128 * (w.size + 1)))
  base _ := 1 / 4
  level p := ((w.chordIndex above p : ℕ) + 1) / (4 * ((w.size : ℝ) + 2))
  scale := 1

/-- The chord at the exit of a step is the one after it. -/
lemma chordIndex_exitPort (i : Fin (w.size + 1)) :
    w.chordIndex above (w.exitPort above i) = i := by
  simp [chordIndex, exitPort, index_label]

/-- The chord at the entry of a step is the one before it. -/
lemma chordIndex_entryPort (i : Fin (w.size + 1)) :
    w.chordIndex above (w.entryPort above i) = i - 1 := by
  simp [chordIndex, entryPort, exitPort, partner, index_label]

/-- The first strand lies a quarter to one side. -/
lemma place_label_zero :
    w.place above (w.label above 0) = bif above then 1 / 4 else -(1 / 4) :=
  if_pos rfl

/-- The other strands lie within an eighth. -/
lemma abs_place_le {i : Fin (w.size + 1)} (hi : i ≠ 0) :
    |w.place above (w.label above i)| ≤ 1 / 8 := by
  have hne : w.label above i ≠ w.label above 0 := fun h => hi (by
    simpa [index_label] using congrArg (w.index above) h)
  have hl : w.label above i = i := if_neg hi
  have hlt : ((i : ℕ) : ℝ) ≤ w.size + 1 := by exact_mod_cast i.2.le
  rw [place, if_neg hne, hl, abs_le]
  have h1 : ((i : ℕ) : ℝ) / (4 * (w.size + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (4 * (w.size + 1)) := by positivity
  constructor <;> linarith

/-- Larger numbers lie further up, by at least a fixed step. -/
lemma place_add_le {i j : Fin (w.size + 1)} (h : w.label above i < w.label above j) :
    w.place above (w.label above i) + 1 / (8 * (w.size + 1)) ≤
      w.place above (w.label above j) := by
  have hN : (0 : ℝ) < w.size + 1 := by positivity
  have hsmall : 1 / (8 * ((w.size : ℝ) + 1)) ≤ 1 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := fun e => by simp [e] at h
    obtain ⟨hj₁, -⟩ := abs_le.1 (w.abs_place_le above hj)
    rw [place_label_zero]
    cases above
    · simp only [cond_false]; linarith
    · exfalso
      simp [label, hj] at h
      have := j.2
      omega
  by_cases hj : j = 0
  · subst hj
    obtain ⟨-, hi₂⟩ := abs_le.1 (w.abs_place_le above hi)
    rw [place_label_zero]
    cases above
    · exfalso
      simp [label] at h
    · simp only [cond_true]; linarith
  have hne : ∀ k : Fin (w.size + 1), k ≠ 0 → w.label above k ≠ w.label above 0 := fun k hk e =>
    hk (by simpa [index_label] using congrArg (w.index above) e)
  rw [place, if_neg (hne i hi), place, if_neg (hne j hj)]
  have h' : ((w.label above i : ℕ) : ℝ) + 1 ≤ (w.label above j : ℕ) := by exact_mod_cast h
  have := div_le_div_of_nonneg_right h' (show (0 : ℝ) ≤ 4 * ((w.size : ℝ) + 1) by positivity)
  rw [add_div] at this
  have h48 : 1 / (8 * ((w.size : ℝ) + 1)) ≤ 1 / (4 * ((w.size : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- The layout of a walk is admissible. -/
lemma isAdmissible (hw : 0 < G.width) :
    G.IsAdmissible (w.layout above) (w.state above) := by
  have hN : (0 : ℝ) < 4 * ((w.size : ℝ) + 2) := by positivity
  have hrad : 0 < min (1 / 50) (G.width / (128 * ((w.size : ℝ) + 1))) :=
    lt_min (by norm_num) (by positivity)
  have hlab : ∀ p ∈ ends (w.state above), ∃ i, p.1.2 = w.label above i := by
    intro p hp
    obtain ⟨i, rfl | rfl⟩ := mem_ends_state.1 hp <;> exact ⟨i, rfl⟩
  have hlevel : ∀ p, (w.layout above).level p ∈ Ioc (0 : ℝ) (1 / 4) := fun p => by
    have h : ((w.chordIndex above p : ℕ) : ℝ) ≤ w.size := by
      exact_mod_cast Nat.lt_succ_iff.1 (w.chordIndex above p).2
    refine ⟨div_pos (by positivity) hN, (div_le_iff₀ hN).2 ?_⟩
    linarith
  refine ⟨fun p hp => ?_, fun p _ => hrad, fun p _ => min_le_left _ _,
    fun p hp q hq he hlt => ?_, fun c hc => rfl, fun c hc => ?_,
    fun p _ => by norm_num [layout], fun p _ => ?_, zero_lt_one, ?_⟩
  · obtain ⟨i, hi⟩ := hlab p hp
    simp only [layout, hi]
    by_cases h0 : i = 0
    · subst h0
      rw [place_label_zero]
      cases above <;> norm_num
    · exact (w.abs_place_le above h0).trans (by norm_num)
  · obtain ⟨i, hi⟩ := hlab p hp
    obtain ⟨j, hj⟩ := hlab q hq
    have h := w.place_add_le above (hi ▸ hj ▸ hlt)
    have hr := min_le_right (1 / 50 : ℝ) (G.width / (128 * ((w.size : ℝ) + 1)))
    simp only [layout, hi, hj]
    calc 4 * (min (1 / 50) (G.width / (128 * ((w.size : ℝ) + 1))) +
          min (1 / 50) (G.width / (128 * ((w.size : ℝ) + 1))))
        ≤ 8 * (G.width / (128 * ((w.size : ℝ) + 1))) := by linarith
      _ = G.width * (1 / (8 * ((w.size : ℝ) + 1))) / 2 := by field_simp; ring
      _ < G.width * (1 / (8 * ((w.size : ℝ) + 1))) :=
        half_lt_self (mul_pos hw (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw.le
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    simp [layout, chord, chordIndex_exitPort, chordIndex_entryPort]
  · obtain ⟨h₁, h₂⟩ := hlevel p
    constructor <;> simp only [layout] at h₁ h₂ ⊢ <;> linarith
  · refine List.pairwise_map.2 (List.pairwise_reverse.2 ((List.pairwise_lt_finRange _).imp ?_))
    intro i j hij _
    refine ⟨le_rfl, ?_⟩
    simp only [layout, chord, chordIndex_exitPort]
    gcongr
    exact_mod_cast hij

end ClosedWalk

end Canon.Skein.BandModel
