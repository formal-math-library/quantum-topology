/-
Tests for the values of the cusps of a state.
-/
import Canon.Published.Virtual.CuspValue
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Virtual.CuspReduction.Sanity
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Tests for the values of the cusps

* The sum of the values on a loop is, up to sign, twice its arrow number.
* Running through a cusp the other way changes the sign of its value.
* Values: a curl, where the values on the loop cancel, and the virtual Hopf link, where they do not.
-/

namespace Published.Virtual.CuspValueSanity

open _root_.Virtual _root_.Virtual.CuspReductionSanity _root_.Virtual.Witnesses

variable (X : OrientedDiagram) (s : X.State)

/-- The sign of a dart: `-1` if the strand leaves the crossing there. -/
def dartSign (e : X.code.Dart) : ℤ := if X.orientation.out e then -1 else 1

/-- The sides of the cusps met in `n` steps from the dart `d`. -/
def sides (d : X.code.Dart) (n : ℕ) : List Bool :=
  (((List.range n).map fun k => X.code.edge ((X.loopStep s)^[k] d)).filter fun e =>
      X.orientation.out (X.smooth s e) == X.orientation.out e).map
    fun e => X.smooth s e == X.code.rot e

theorem sides_succ (d : X.code.Dart) (n : ℕ) :
    sides X s d (n + 1) =
      (if X.orientation.out (X.smooth s (X.code.edge d)) = X.orientation.out (X.code.edge d) then
        [X.smooth s (X.code.edge d) == X.code.rot (X.code.edge d)] else []) ++
      sides X s (X.loopStep s d) n := by
  rw [sides, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.filter_cons, Function.iterate_zero, id]
  split <;> rename_i h <;> simp_all [sides, Function.comp_def]

/-- The sum of the values met in some steps is, up to the sign of the first dart, the alternating
sum of the sides, and the sign at the end is given by the number of cusps. -/
theorem sum_cuspValue_eq (n : ℕ) : ∀ d : X.code.Dart,
    ∑ k ∈ Finset.range n, cuspValue X s (X.code.edge ((X.loopStep s)^[k] d)) =
      dartSign X (X.code.edge d) * altSum (sides X s d n) ∧
    dartSign X (X.code.edge ((X.loopStep s)^[n] d)) =
      (-1) ^ (sides X s d n).length * dartSign X (X.code.edge d) := by
  induction n with
  | zero => intro d; simp [sides, altSum]
  | succ n ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (X.loopStep s d)
    have hs : dartSign X (X.code.edge (X.loopStep s d)) =
        if X.orientation.out (X.smooth s (X.code.edge d)) = X.orientation.out (X.code.edge d)
        then -dartSign X (X.code.edge d) else dartSign X (X.code.edge d) := by
      have : X.loopStep s d = X.smooth s (X.code.edge d) := rfl
      rw [this, dartSign, dartSign, X.orientation.out_edge]
      cases X.orientation.out (X.smooth s (X.code.edge d)) <;>
        cases X.orientation.out (X.code.edge d) <;> simp
    rw [Finset.sum_range_succ', sides_succ, Function.iterate_succ_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [h1, h2, hs, cuspValue]
    split
    · simp only [List.singleton_append, altSum, List.length_cons, pow_succ, beq_iff_eq, sideSign,
        dartSign]
      constructor <;> ring
    · simp

/-- The orbit of a point under a permutation consists of as many iterates as it has points. -/
theorem filter_sameCycle_eq {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (d : α) :
    (Finset.univ.filter fun x => f.SameCycle d x) =
      (Finset.range (Function.minimalPeriod f d)).image fun k => f^[k] d := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod f d, Nat.mod_lt _
      (Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts d)), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by rw [Equiv.Perm.iterate_eq_pow, zpow_natCast]⟩

/-- Property. The sum of the values of the cusps on a loop is, up to sign, twice the arrow number of
the loop. -/
theorem two_mul_arrowNumber (d : X.code.Dart) :
    2 * arrowNumber (X.cuspSides s d) =
      (∑ x with (X.loopStep s).SameCycle d x, cuspValue X s (X.code.edge x)).natAbs := by
  have hinj : Set.InjOn (fun k => (X.loopStep s)^[k] d)
      (Finset.range (Function.minimalPeriod (X.loopStep s) d)) := by
    rw [Finset.coe_range]
    exact Function.iterate_injOn_Iio_minimalPeriod
  have hsides : X.cuspSides s d = sides X s d (Function.minimalPeriod (X.loopStep s) d) := by
    rw [OrientedDiagram.cuspSides, filter_sameCycle_eq, Finset.card_image_of_injOn hinj,
      Finset.card_range, sides]
  obtain ⟨h1, h2⟩ := sum_cuspValue_eq X s (Function.minimalPeriod (X.loopStep s) d) d
  have hd : dartSign X (X.code.edge d) = 1 ∨ dartSign X (X.code.edge d) = -1 := by
    rw [dartSign]; split <;> simp
  have heven : Even (sides X s d (Function.minimalPeriod (X.loopStep s) d)).length := by
    rw [Function.iterate_minimalPeriod] at h2
    by_contra hodd
    rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h2
    omega
  rw [filter_sameCycle_eq, Finset.sum_image hinj, h1, hsides, arrowNumber_eq_altSum heven,
    Int.natAbs_mul]
  rcases hd with h | h <;> simp [h]

/-- At a cusp the loop leaves at the next dart on one of the two sides. -/
theorem smooth_eq_rot_iff {e : X.code.Dart}
    (h : X.orientation.out (X.smooth s e) = X.orientation.out e) :
    e = X.code.rot (X.smooth s e) ↔ X.smooth s e ≠ X.code.rot e := by
  obtain ⟨c, i⟩ := e
  have hi : ∀ j : ZMod 4, j ≠ j + 1 + 1 ∧ j - 1 ≠ j + 1 := by decide
  by_cases hc : X.isVirtual c = false
  · have hs : X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hc⟩) (c, i) := dif_pos hc
    rw [hs, Diagram.PD.smooth]
    split <;> simp [Diagram.PD.rot, hi i]
  · rw [show X.smooth s (c, i) = X.code.opp (c, i) from dif_neg hc, X.orientation.out_opp] at h
    simp at h

/-- Property. Running through a cusp the other way changes the sign of its value. -/
theorem cuspValue_smooth (e : X.code.Dart) :
    cuspValue X s (X.smooth s e) = -cuspValue X s e := by
  have hinv : X.smooth s (X.smooth s e) = e := X.smooth_involutive s e
  by_cases h : X.orientation.out (X.smooth s e) = X.orientation.out e
  · have hr := smooth_eq_rot_iff X s h
    rw [cuspValue, cuspValue, hinv, if_pos h.symm, if_pos h, h]
    by_cases hs : X.smooth s e = X.code.rot e
    · rw [if_pos hs, if_neg fun h' => hr.1 h' hs]
      ring
    · rw [if_neg hs, if_pos (hr.2 hs)]
      ring
  · rw [cuspValue, cuspValue, hinv, if_neg (Ne.symm h), if_neg h, neg_zero]

/-- Value. A curl with a positive crossing is smoothed against the orientation by the `B`-smoothing.
The strand arrives at the darts `2` and `3`; the cusp between them is on the left for a loop that
arrives at the dart `2`. -/
theorem cuspValue_kinkPositive (i : ZMod 4) :
    cuspValue kinkPositive (fun _ => true) ((0 : Fin 1), i) =
      if i = 1 ∨ i = 2 then 1 else -1 := by
  revert i
  decide +kernel

/-- Degenerate case. A smoothing along the orientation has no cusp. -/
theorem cuspValue_kinkPositive_of_oriented (i : ZMod 4) :
    cuspValue kinkPositive (fun _ => false) ((0 : Fin 1), i) = 0 := by
  revert i
  decide +kernel

/-- Value. On the loop of the curl smoothed against the orientation the values cancel. -/
theorem sum_cuspValue_kinkPositive :
    ∑ x with (kinkPositive.loopStep fun _ => true).SameCycle ((0 : Fin 1), (1 : ZMod 4)) x,
      cuspValue kinkPositive (fun _ => true) (kinkPositive.code.edge x) = 0 := by
  decide +kernel

/-- Value. On the loop of the virtual Hopf link smoothed against the orientation the values add up
to `2`, so its arrow number is `1`. -/
theorem sum_cuspValue_virtualHopf :
    ∑ x with (virtualHopf.loopStep fun _ => false).SameCycle ((0 : Fin 2), (0 : ZMod 4)) x,
      cuspValue virtualHopf (fun _ => false) (virtualHopf.code.edge x) = 2 := by
  decide +kernel

end Published.Virtual.CuspValueSanity
