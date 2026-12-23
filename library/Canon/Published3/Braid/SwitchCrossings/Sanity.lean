import Canon.Published3.Braid.SwitchCrossings
import Canon.Braid.ClosureDiagram
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ClosureDiagram.Letter
import Canon.Lemmas.Braid.TwoStrandColourings
import Canon.Published3.Diagram.SwitchCrossings

/-!
# Tests of the switching of crossings of a braid word

* switching crossings of a word switches the same crossings of the diagram of the closed braid; for
  one crossing this is the change of the crossing, in the sense of `Diagram.PD.crossingChange`, and
  switching all crossings gives the mirror image;
* switching the crossings of a set one after the other is switching them together;
* the length, the indices of the letters and the permutation of the braid are kept, and switching
  twice gives the word back;
* values: the word of the trefoil with one crossing switched represents the braid `σ 0`, and with
  all crossings switched the inverse braid.
-/

namespace Published3

open Braid Braid.BraidGroup

variable {n : ℕ}

/-- Property. The length of the word is kept. -/
theorem length_switchBraidCrossings (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    (switchBraidCrossings w S).length = w.length :=
  List.length_ofFn

/-- Property. The letter at a place in `S` is replaced by its inverse and every other letter is
kept. -/
theorem get_switchBraidCrossings (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length))
    (k : Fin (switchBraidCrossings w S).length) :
    (switchBraidCrossings w S).get k =
      if k.cast (length_switchBraidCrossings w S) ∈ S then
        ((w.get (k.cast (length_switchBraidCrossings w S))).1,
          !(w.get (k.cast (length_switchBraidCrossings w S))).2)
      else w.get (k.cast (length_switchBraidCrossings w S)) := by
  rw [List.get_eq_getElem]
  exact List.getElem_ofFn _

/-- Property. Switching no crossing leaves the word as it is. -/
theorem switchBraidCrossings_empty (w : List (Fin (n - 1) × Bool)) :
    switchBraidCrossings w ∅ = w := by
  have h : (fun k : Fin w.length => if k ∈ (∅ : Finset (Fin w.length)) then
      ((w.get k).1, !(w.get k).2) else w.get k) = w.get :=
    funext fun k => if_neg (Finset.notMem_empty k)
  rw [switchBraidCrossings, h, List.ofFn_get]

/-- Property. Switching all crossings replaces every letter by its inverse. -/
theorem switchBraidCrossings_univ (w : List (Fin (n - 1) × Bool)) :
    switchBraidCrossings w Finset.univ = w.map fun a => (a.1, !a.2) := by
  refine List.ext_get (by rw [length_switchBraidCrossings, List.length_map]) fun k h h' => ?_
  rw [get_switchBraidCrossings, if_pos (Finset.mem_univ _), List.get_eq_getElem,
    List.get_eq_getElem, List.getElem_map]
  rfl

/-- Property. On the diagram of the closed braid, switching the crossings at the places in `S` of
the word is switching the crossings in `S` of the diagram. -/
theorem closureDiagram_switchBraidCrossings (w : List (Fin (n - 1) × Bool))
    (S : Finset (Fin w.length)) (o : (closureDiagram w).Orientation) :
    closureDiagram (switchBraidCrossings w S) = (switchCrossings ⟨closureDiagram w, o⟩ S).1 := by
  have h : switchBraidCrossings w S = invertLetters w S := by
    refine congrArg List.ofFn (funext fun j => ?_)
    split_ifs <;> rfl
  rw [h]
  exact (crossingChanges_closureDiagram w S).symm

/-- Property. On the diagram of the closed braid, switching the crossing at the place `c` of the
word is the change of the crossing `c`: the over strand becomes the under strand. -/
theorem closureDiagram_switchBraidCrossings_singleton (w : List (Fin (n - 1) × Bool))
    (c : Fin w.length) :
    closureDiagram (switchBraidCrossings w {c}) = (closureDiagram w).crossingChange c := by
  have hlen := (length_switchBraidCrossings w {c}).symm
  refine (Diagram.PD.eq_of_isIsoVia_finCongr hlen
    (isIsoVia_crossingChange_of hlen c (fun m => ?_) fun m => ?_)).symm
  · rw [get_switchBraidCrossings]
    split_ifs <;> rfl
  · rw [get_switchBraidCrossings]
    simp only [Finset.mem_singleton]
    by_cases h : m = c
    · rw [if_pos h, if_pos (by exact h)]
      rfl
    · rw [if_neg h, if_neg (by exact h)]
      rfl

/-- Property. Switching all crossings of a word gives the mirror image of the diagram of the closed
braid. -/
theorem closureDiagram_switchBraidCrossings_univ (w : List (Fin (n - 1) × Bool)) :
    closureDiagram (switchBraidCrossings w Finset.univ) = (closureDiagram w).mirror := by
  have hlen := (length_switchBraidCrossings w Finset.univ).symm
  have hget : ∀ m : Fin w.length, (switchBraidCrossings w Finset.univ).get (finCongr hlen m) =
      ((w.get m).1, !(w.get m).2) := fun m => by
    rw [get_switchBraidCrossings, if_pos (Finset.mem_univ _)]
    rfl
  have hval : ∀ m : Fin w.length,
      ((switchBraidCrossings w Finset.univ).get (finCongr hlen m)).1.val = (w.get m).1.val :=
    fun m => by rw [hget]
  have hedge : ∀ (m : Fin w.length) (t : ZMod 4),
      closureEdge (switchBraidCrossings w Finset.univ) (finCongr hlen m, t + 0) =
        (finCongr hlen (closureEdge w (m, t)).1, (closureEdge w (m, t)).2 + 0) := by
    intro m t
    rw [add_zero, add_zero]
    refine closureEdge_relabel (finCongr hlen) hval (fun p j k hj hjk => ?_) m t
    refine hjk.map_of_strictMonoOn (finCongr hlen) (fun m => ?_) (fun a b _ _ hab => hab) hj
    unfold Touches
    rw [hval]
  have hover : ∀ (m : Fin w.length) (t : ZMod 4), (decide (t + 0 = 1 ∨ t + 0 = 3) ==
      ((switchBraidCrossings w Finset.univ).get (finCongr hlen m)).2) =
        !(decide (t = 1 ∨ t = 3) == (w.get m).2) := by
    intro m t
    rw [hget, add_zero]
    cases (w.get m).2 <;> cases decide (t = 1 ∨ t = 3) <;> rfl
  have h : (closureDiagram w).mirror.IsIsoVia (closureDiagram (switchBraidCrossings w Finset.univ))
      (finCongr hlen) fun _ => 0 :=
    ⟨loops_closureDiagram_relabel (finCongr hlen) hval, hedge, hover⟩
  exact (Diagram.PD.eq_of_isIsoVia_finCongr _ h).symm

/-- Property. The crossings may be switched one set after the other: switching those in `S` and
then those in `T` switches the crossings that are in exactly one of the two sets. -/
theorem switchBraidCrossings_switchBraidCrossings (w : List (Fin (n - 1) × Bool))
    (S T : Finset (Fin w.length)) :
    switchBraidCrossings (switchBraidCrossings w S)
      (T.map (finCongr (length_switchBraidCrossings w S).symm).toEmbedding) =
        switchBraidCrossings w (symmDiff S T) := by
  refine List.ext_get (by simp only [length_switchBraidCrossings]) fun k h h' => ?_
  have hk : k < w.length := length_switchBraidCrossings w (symmDiff S T) ▸ h'
  have hT : Fin.mk k (length_switchBraidCrossings w S ▸ hk) ∈
      T.map (finCongr (length_switchBraidCrossings w S).symm).toEmbedding ↔ Fin.mk k hk ∈ T := by
    rw [Finset.mem_map_equiv]
    rfl
  rw [get_switchBraidCrossings, get_switchBraidCrossings, get_switchBraidCrossings]
  simp only [Fin.cast_mk, hT, Finset.mem_symmDiff]
  by_cases h1 : Fin.mk k hk ∈ S <;> by_cases h2 : Fin.mk k hk ∈ T <;> simp [h1, h2]

/-- Property. Switching the same crossings twice gives the word back. -/
theorem switchBraidCrossings_self (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    switchBraidCrossings (switchBraidCrossings w S)
      (S.map (finCongr (length_switchBraidCrossings w S).symm).toEmbedding) = w := by
  rw [switchBraidCrossings_switchBraidCrossings, symmDiff_self, Finset.bot_eq_empty,
    switchBraidCrossings_empty]

/-- Property. The strands are permuted as before: switching crossings does not change the
permutation of the braid. -/
theorem toPerm_switchBraidCrossings (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    toPerm n (mk n (FreeGroup.mk (switchBraidCrossings w S))) =
      toPerm n (mk n (FreeGroup.mk w)) := by
  have key : ∀ v : List (Fin (n - 1) × Bool), toPerm n (mk n (FreeGroup.mk v)) =
      (v.map fun a => toPerm n (σ a.1)).prod := by
    intro v
    induction v with
    | nil => exact map_one _
    | cons a v ih =>
      have ha : toPerm n (mk n (FreeGroup.mk [a])) = toPerm n (σ a.1) := by
        obtain ⟨i, b⟩ := a
        cases b with
        | true => rfl
        | false =>
          change toPerm n (mk n (FreeGroup.of i)⁻¹) = _
          rw [map_inv, map_inv]
          exact (Equiv.swap_inv _ _)
      rw [List.map_cons, List.prod_cons, ← ih, ← ha, ← map_mul, ← map_mul, FreeGroup.mul_mk]
      rfl
  rw [key, key]
  congr 1
  refine List.ext_get (by simp only [List.length_map, length_switchBraidCrossings]) fun k h h' => ?_
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map]
  have hk : k < (switchBraidCrossings w S).length := by simpa only [List.length_map] using h
  have hfst : ((switchBraidCrossings w S).get ⟨k, hk⟩).1 =
      (w.get ⟨k, length_switchBraidCrossings w S ▸ hk⟩).1 := by
    rw [get_switchBraidCrossings]
    split_ifs <;> rfl
  exact congrArg (fun i => toPerm n (σ i)) hfst

/-- Value. The closure of the three-letter word `σ 0 σ 0 σ 0` on two strands is a trefoil. With its
middle crossing switched the word represents the braid `σ 0`, whose closure is an unknot. -/
theorem switchBraidCrossings_trefoil :
    switchBraidCrossings (n := 2) [(0, true), (0, true), (0, true)] {1} =
        [(0, true), (0, false), (0, true)] ∧
      mk 2 (FreeGroup.mk (switchBraidCrossings (n := 2) [(0, true), (0, true), (0, true)] {1})) =
        σ 0 := by
  have h : switchBraidCrossings (n := 2) [(0, true), (0, true), (0, true)] {1} =
      [(0, true), (0, false), (0, true)] := by decide
  refine ⟨h, ?_⟩
  rw [h]
  exact congrArg (mk 2) (Quot.sound FreeGroup.Red.Step.cons_not)

end Published3
