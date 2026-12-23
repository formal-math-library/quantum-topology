/-
Tests for the partial resolutions of a link diagram.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Links3.Diagram.PartialResolution
import Canon.Published3.Diagram.PartialResolution

/-!
# Tests for the partial resolutions of a link diagram

A partial resolution keeps the crossings where it is `2`; with all of them kept it is the diagram
itself, and with one crossing smoothed it is the usual smoothing of a single crossing.  With all
crossings smoothed its components are the circles of a state.  In standard diagrams it has the
components that one sees.
-/

namespace Published3

namespace PartialResolutionSanity

open Diagram Diagram.Example PartialResolution

/-- With all crossings kept, the resolution is the diagram itself. -/
theorem partialSmoothing_two (D : PD) : partialSmoothing D (fun _ => 2) = D :=
  smoothFirst_eq_self D (w := fun _ => 2) fun _ _ => rfl

/-- The partial resolution with the `0`-smoothing (`b` false) or the `1`-smoothing (`b` true) at the
crossing `c` and all other crossings kept. -/
def single (D : PD) (c : D.Crossing) (b : Bool) : D.Crossing → ZMod 3 :=
  Function.update (fun _ => 2) c (if b then 1 else 0)

/-- With one crossing smoothed, the resolution is the diagram with this smoothing, and so the three
values of `v` at a crossing give the three diagrams of the skein relation. -/
theorem partialSmoothing_single (D : PD) (c : D.Crossing) (b : Bool) :
    partialSmoothing D (single D c b) = D.resolve c b := by
  let w : ℕ → ZMod 3 := fun i => if h : i < D.numCrossings then single D c b ⟨i, h⟩ else 2
  have hc : w c = if b then 1 else 0 := (dif_pos c.2).trans (Function.update_self _ _ _)
  have h2 : ∀ j ≠ c.1, w j = 2 := fun j hj => by
    by_cases h : j < D.numCrossings
    · exact (dif_pos h).trans (Function.update_of_ne (fun h' => hj (congrArg Fin.val h')) _ _)
    · exact dif_neg h
  have key : ∀ i, c.1 < i → smoothFirst i (fun j => w j) D = D.resolve c b := by
    intro i hi
    induction i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ i ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact (congrArg (smoothFirst i fun j => w j)
          (dif_neg fun h' => h'.1 (h2 i h.ne'))).trans (ih h)
      · subst h
        have hb : decide (w c = 1) = b := by
          rw [hc]
          cases b <;> rfl
        exact (congrArg (smoothFirst c fun j => w j) (dif_pos
          ⟨show w c ≠ 2 by rw [hc]; cases b <;> decide, c.2⟩)).trans
          ((smoothFirst_eq_self _ fun j hj => h2 j hj.ne).trans (congrArg (D.resolve c) hb))
  have hw : (fun j : Fin D.numCrossings => w j) = single D c b := funext fun j => dif_pos j.2
  exact (congrArg (fun v => smoothFirst D.numCrossings v D) hw).symm.trans (key _ c.2)

/-- The crossings of the resolution are those that are kept. -/
theorem numCrossings_partialSmoothing (D : PD) (v : D.Crossing → ZMod 3) :
    (partialSmoothing D v).numCrossings = (Finset.univ.filter fun c => v c = 2).card := by
  let w : ℕ → ZMod 3 := fun i => if h : i < D.numCrossings then v ⟨i, h⟩ else 2
  have key : ∀ i (E : PD), i ≤ E.numCrossings →
      (smoothFirst i (fun j => w j) E).numCrossings +
        ∑ j ∈ Finset.range i, (if w j = 2 then 0 else 1) = E.numCrossings := by
    intro i
    induction i with
    | zero => exact fun E _ => rfl
    | succ i ih =>
      intro E hi
      rw [Finset.sum_range_succ]
      by_cases h : w i = 2
      · rw [if_pos h, add_zero]
        exact (congrArg (fun F : PD => F.numCrossings + _)
          (congrArg (smoothFirst i fun j => w j) (dif_neg fun h' => h'.1 h))).trans
              (ih E (Nat.le_of_succ_le hi))
      · have h1 : smoothFirst (i + 1) (fun j => w j) E =
            smoothFirst i (fun j => w j) (E.resolve ⟨i, hi⟩ (w i = 1)) :=
          congrArg (smoothFirst i (fun j => w j)) (dif_pos ⟨h, hi⟩)
        have h3 := ih (E.resolve ⟨i, hi⟩ (w i = 1)) (Nat.le_sub_one_of_lt hi)
        have h4 : (E.resolve ⟨i, hi⟩ (w i = 1)).numCrossings = E.numCrossings - 1 := rfl
        rw [if_neg h, h1]
        omega
  have hw : (fun j : Fin D.numCrossings => w j) = v := funext fun j => dif_pos j.2
  have h := key D.numCrossings D le_rfl
  rw [hw] at h
  have h5 : ∑ j ∈ Finset.range D.numCrossings, (if w j = 2 then 0 else 1) =
      (Finset.univ.filter fun c => ¬ v c = 2).card := by
    rw [Finset.sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show w c = v c from dif_pos c.2]
    exact (ite_not _ _ _).symm
  have h6 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun c => v c = 2
  rw [Finset.card_univ, Fintype.card_fin, ← h5] at h6
  exact Nat.add_right_cancel (h.trans h6.symm)

/-- With all crossings smoothed, the components are the circles of the state. -/
theorem numResolvedComponents_state (D : PD) (s : D.State) :
    numResolvedComponents D (fun c => if s c then 1 else 0) = D.numCircles s := by
  have h : (join_involutive D fun c => if s c then 1 else 0).toPerm = D.smoothPerm s := by
    refine Equiv.ext fun d => ?_
    change join D (fun c => if s c then 1 else 0) d = D.smooth s d
    unfold join PD.smooth
    have h0 : (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by decide
    cases h : s d.1 <;> simp [h, h0]
  rw [numResolvedComponents_eq, numCurves, h]
  rfl

/-- One crossing of the Hopf link smoothed in either way: an unknot. -/
theorem numResolvedComponents_hopf : ∀ c b, numResolvedComponents hopf (single hopf c b) = 1 := by
  decide

/-- One crossing of the left-handed trefoil smoothed: a Hopf link for the one smoothing, an unknot
for the other. -/
theorem numResolvedComponents_trefoilLeft :
    ∀ c b, numResolvedComponents trefoilLeft (single trefoilLeft c b) = if b then 2 else 1 := by
  decide

/-- A diagram of three circles without crossings has these three components. -/
theorem numResolvedComponents_unlink : numResolvedComponents (unlink 3) (fun _ => 0) = 3 := by
  decide

end PartialResolutionSanity

end Published3
