/-
Tests for the states of the arrow polynomial as splicings.
-/
import Canon.Published.Virtual.StateSplice
import Canon.Lemmas.Virtual.DiagramExamples

/-!
# Tests for the states as splicings

* The states are described crossing by crossing: straight on at a virtual crossing, and one of the
  two smoothings, without or with cusps, at a classical one.
* A circle with a virtual curl has one state, a circle with a classical curl has two.
-/

namespace Published.Virtual.StateSpliceSanity

open _root_.Virtual _root_.Virtual.Witnesses

variable (X : OrientedDiagram)

/-- At a classical crossing a state joins each end to one of its two neighbours. -/
theorem smooth_eq_or (s : X.State) {c : X.code.Crossing} (hc : X.isVirtual c = false) (i : ZMod 4) :
    X.smooth s (c, i) = (c, i + 1) ∨ X.smooth s (c, i) = (c, i - 1) := by
  rw [show X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hc⟩) (c, i) from dif_pos hc,
    Diagram.PD.smooth]
  split <;> simp

/-- The two neighbours of an end are opposite, so they differ in direction. -/
theorem out_sub_one (c : X.code.Crossing) (i : ZMod 4) :
    X.orientation.out (c, i - 1) = !X.orientation.out (c, i + 1) := by
  rw [← X.orientation.out_opp]
  have h : i - 1 = i + 1 + 2 := by revert i; decide
  rw [h]
  rfl

/-- A neighbour of an end is determined by its direction. -/
theorem eq_of_out_eq {c : X.code.Crossing} {i : ZMod 4} {e e' : X.code.Dart}
    (he : e = (c, i + 1) ∨ e = (c, i - 1)) (he' : e' = (c, i + 1) ∨ e' = (c, i - 1))
    (h : X.orientation.out e = X.orientation.out e') : e = e' := by
  have := out_sub_one X c i
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all

/-- One of the two smoothings of a classical crossing joins ends with the same direction. -/
theorem exists_out_smooth_iff {c : X.code.Crossing} (hc : X.isVirtual c = false) :
    ∃ b : Bool, ∀ (s : X.State) (i : ZMod 4),
      X.orientation.out (X.smooth s (c, i)) = X.orientation.out (c, i) ↔ s ⟨c, hc⟩ = b := by
  refine ⟨X.code.isOver (c, 0) == (X.orientation.out (c, 0) == X.orientation.out (c, 1)), ?_⟩
  intro s
  have h2 : X.orientation.out (c, 2) = !X.orientation.out (c, 0) := X.orientation.out_opp (c, 0)
  have h3 : X.orientation.out (c, 3) = !X.orientation.out (c, 1) := X.orientation.out_opp (c, 1)
  have o1 : X.code.isOver (c, 1) = !X.code.isOver (c, 0) := X.code.isOver_rot c 0
  have o2 : X.code.isOver (c, 2) = !X.code.isOver (c, 1) := X.code.isOver_rot c 1
  have o3 : X.code.isOver (c, 3) = !X.code.isOver (c, 2) := X.code.isOver_rot c 2
  have hs : ∀ i : ZMod 4, X.smooth s (c, i) =
      if X.code.isOver (c, i) = s ⟨c, hc⟩ then (c, i + 1) else (c, i - 1) := fun i => dif_pos hc
  generalize s ⟨c, hc⟩ = b at hs
  have e : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i
  rw [hs i]
  rcases e i with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) - 1 = 3 by decide]
    cases h0 : X.code.isOver (c, 0) <;> cases p0 : X.orientation.out (c, 0) <;>
      cases p1 : X.orientation.out (c, 1) <;> cases b <;> simp_all
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) - 1 = 0 by decide]
    cases h0 : X.code.isOver (c, 0) <;> cases p0 : X.orientation.out (c, 0) <;>
      cases p1 : X.orientation.out (c, 1) <;> cases b <;> simp_all
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide]
    cases h0 : X.code.isOver (c, 0) <;> cases p0 : X.orientation.out (c, 0) <;>
      cases p1 : X.orientation.out (c, 1) <;> cases b <;> simp_all
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide]
    cases h0 : X.code.isOver (c, 0) <;> cases p0 : X.orientation.out (c, 0) <;>
      cases p1 : X.orientation.out (c, 1) <;> cases b <;> simp_all

/-- A pairing of the ends and a weighting come from a state exactly if every virtual crossing is
passed straight on with weight `0` and every classical crossing in one of two ways: each end is
joined to a neighbour of the other direction, with weight `0`, or each end is joined to a neighbour
of the same direction, with the sign of the cusp as its weight. -/
theorem isStateSplice_iff (σ : Equiv.Perm X.code.Dart) (w : X.code.Dart → ℤ) :
    IsStateSplice X σ w ↔
      (∀ c, X.isVirtual c = true → ∀ i, σ (c, i) = (c, i + 2) ∧ w (c, i) = 0) ∧
      ∀ c, X.isVirtual c = false → (∀ i, σ (c, i) = (c, i + 1) ∨ σ (c, i) = (c, i - 1)) ∧
        ((∀ i, X.orientation.out (σ (c, i)) ≠ X.orientation.out (c, i) ∧ w (c, i) = 0) ∨
          ∀ i, X.orientation.out (σ (c, i)) = X.orientation.out (c, i) ∧
            w (c, i) = (if X.orientation.out (c, i) then -1 else 1) *
              (if σ (c, i) = (c, i + 1) then 1 else -1)) := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨fun c hc i => ?_, fun c hc => ⟨smooth_eq_or X s hc, ?_⟩⟩
    · have h : X.smooth s (c, i) = (c, i + 2) := dif_neg (by simp [hc])
      have h' : X.orientation.out (c, i + 2) = !X.orientation.out (c, i) :=
        X.orientation.out_opp (c, i)
      exact ⟨h, if_neg (by rw [h, h']; simp)⟩
    · obtain ⟨b, hb⟩ := exists_out_smooth_iff X hc
      by_cases h : s ⟨c, hc⟩ = b
      · exact Or.inr fun i => ⟨(hb s i).2 h, if_pos ((hb s i).2 h)⟩
      · exact Or.inl fun i => ⟨fun h' => h ((hb s i).1 h'), if_neg fun h' => h ((hb s i).1 h')⟩
  · rintro ⟨hv, hc⟩
    choose b hb using fun c : X.ClassicalCrossing => exists_out_smooth_iff X c.2
    classical
    let s : X.State := fun c =>
      if ∀ i, X.orientation.out (σ (c.1, i)) = X.orientation.out (c.1, i) then b c else !b c
    have hσ : ∀ e, σ e = X.smooth s e := by
      rintro ⟨c, i⟩
      cases h : X.isVirtual c
      · refine eq_of_out_eq X ((hc c h).1 i) (smooth_eq_or X s h i) ?_
        have hs := hb ⟨c, h⟩ s i
        rcases (hc c h).2 with h' | h'
        · have hs' : s ⟨c, h⟩ = !b ⟨c, h⟩ := if_neg fun h'' => (h' i).1 (h'' i)
          rw [hs'] at hs
          have h1 := (h' i).1
          have h2 : X.orientation.out (X.smooth s (c, i)) ≠ X.orientation.out (c, i) := by
            rw [Ne, hs]; simp
          revert h1 h2
          cases X.orientation.out (σ (c, i)) <;> cases X.orientation.out (c, i) <;>
            cases X.orientation.out (X.smooth s (c, i)) <;> simp
        · have hs' : s ⟨c, h⟩ = b ⟨c, h⟩ := if_pos fun i => (h' i).1
          rw [(h' i).1, hs.2 hs']
      · have h0 : X.smooth s (c, i) = (c, i + 2) := dif_neg (by simp [h])
        rw [(hv c h i).1, h0]
    refine ⟨s, Equiv.ext hσ, funext ?_⟩
    rintro ⟨c, i⟩
    rw [cuspValue, ← hσ]
    cases h : X.isVirtual c
    · rcases (hc c h).2 with h' | h'
      · rw [if_neg (h' i).1, (h' i).2]
      · rw [if_pos (h' i).1, (h' i).2]
        rfl
    · have h' : X.orientation.out (c, i + 2) ≠ X.orientation.out (c, i) := by
        rw [show X.orientation.out (c, i + 2) = !X.orientation.out (c, i) from
          X.orientation.out_opp (c, i)]
        simp
      rw [(hv c h i).2, (hv c h i).1, if_neg h']

/-- A pairing of the ends at a single crossing: straight on, to the opposite end. -/
def straight : Equiv.Perm (Fin 1 × ZMod 4) := (Equiv.refl _).prodCongr (Equiv.addRight 2)

/-- A pairing of the ends at a single crossing: `0` with `3` and `1` with `2`. -/
def sideways : Equiv.Perm (Fin 1 × ZMod 4) := (Equiv.refl _).prodCongr (Equiv.subLeft 3)

/-- A pairing of the ends at a single crossing: `0` with `1` and `2` with `3`. -/
def turnBack : Equiv.Perm (Fin 1 × ZMod 4) := (Equiv.refl _).prodCongr (Equiv.subLeft 1)

/-- Example. A circle with a virtual curl is its own state, without cusps. -/
theorem isStateSplice_kinkVirtual : IsStateSplice kinkVirtual straight 0 :=
  ⟨fun _ => false, Equiv.ext (by decide +kernel), funext (by decide +kernel)⟩

/-- Example. The smoothing of a curl along the orientation: two circles without cusps. -/
theorem isStateSplice_sideways : IsStateSplice kinkPositive sideways 0 :=
  ⟨fun _ => false, Equiv.ext (by decide +kernel), funext (by decide +kernel)⟩

/-- Example. The smoothing of a curl against the orientation: a circle with two cusps, whose values
are `1` for a loop that arrives at the end `1` or `2` and `-1` in the other direction. -/
theorem isStateSplice_turnBack :
    IsStateSplice kinkPositive turnBack fun e => if e.2 = 1 ∨ e.2 = 2 then 1 else -1 :=
  ⟨fun _ => true, Equiv.ext (by decide +kernel), funext (by decide +kernel)⟩

/-- Non-example. No state goes straight on at a classical crossing. -/
theorem not_isStateSplice_straight : ¬ ∃ w, IsStateSplice kinkPositive straight w := by
  rintro ⟨w, s, h, -⟩
  have h0 := Equiv.congr_fun h ((0 : Fin 1), (0 : ZMod 4))
  clear h
  revert s
  decide +kernel

/-- Non-example. The cusps of a curl do not have the value `1` in both directions. -/
theorem not_isStateSplice_one : ¬ IsStateSplice kinkPositive turnBack fun _ => 1 := by
  rintro ⟨s, -, h⟩
  have h0 := congrFun h ((0 : Fin 1), (0 : ZMod 4))
  clear h
  revert s
  decide +kernel

end Published.Virtual.StateSpliceSanity
