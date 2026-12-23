import Canon.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Links3.Jacobi.CloseStrands
import Canon.Published3.Jacobi.CloseStrands
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.List

/-!
# Tests of the closure of strands to circles

Every permutation of finitely many strands has a closure, with one circle for every cycle, and only
the cyclic order of the strands of a circle matters. The closure for the identity puts every strand
on a circle of its own. Two struts on three strands close to two crossing chords on a circle or to
two chords side by side, as the strands are ordered.
-/

namespace Published3

open Jacobi Jacobi.SmallDiagram Jacobi.TangleSpace

variable (k : Type*) [CommRing k]

/-- Property. **Every permutation of the strands has a closure**: its cycles, each written from a
chosen strand on, are lists of the kind asked for, in which every strand is followed by its
image. -/
theorem exists_lists {S : Type} [Finite S] [DecidableEq S] (σ : Equiv.Perm S) :
    ∃ c : Quotient (Equiv.Perm.SameCycle.setoid σ) → List S, (IsCutting c ∧ ∀ t, c t ≠ []) ∧
      ∀ t, ∀ s ∈ c t, ⟦s⟧ = t ∧ (c t).formPerm s = σ s := by
  let n (x : S) : ℕ := Function.minimalPeriod σ x
  have hn (x : S) : 0 < n x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  let c (t : Quotient (Equiv.Perm.SameCycle.setoid σ)) : List S :=
    (List.range (n t.out)).map fun i => σ^[i] t.out
  have hc (t) (s) (hs : s ∈ c t) : ⟦s⟧ = t := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    refine (Quotient.sound ?_).trans t.out_eq
    exact Equiv.Perm.SameCycle.symm ⟨i, by simp [Equiv.Perm.iterate_eq_pow]⟩
  have hnd (t) : (c t).Nodup := by
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) h
  refine ⟨c, ⟨⟨hnd, fun t t' h s hs hs' => h ((hc t s hs).symm.trans (hc t' s hs')), fun s => ?_⟩,
    fun t => ?_⟩, fun t s hs => ⟨hc t s hs, ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := Equiv.Perm.SameCycle.exists_pow_eq'
      (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) s)
    refine ⟨⟦s⟧, List.mem_map.2 ⟨i % n _, List.mem_range.2 (Nat.mod_lt _ (hn _)), ?_⟩⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
    exact hi
  · simp [c, (hn t.out).ne']
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    have h := List.formPerm_apply_getElem (c t) (hnd t) i (by simpa [c] using hi)
    simpa [c, Function.iterate_mod_minimalPeriod_eq, n, Function.iterate_succ_apply'] using h

/-- Property. Only the cyclic order of the strands of each circle matters. -/
theorem closeStrands_of_isRotated {S T : Type} {c c' : T → List S}
    (hr : ∀ t, (c t).IsRotated (c' t)) (hc : IsCutting c ∧ ∀ t, c t ≠ [])
    (hc' : IsCutting c' ∧ ∀ t, c' t ≠ []) : closeStrands k c' hc' = closeStrands k c hc :=
  hom_ext fun D => by
    rw [closeStrands, closeStrands, join_of, join_of]
    exact of_iso (TangleDiagram.iso_join_of_sameLegs _ _ _ (fun _ => Or.inr rfl) fun t =>
      (hr t).symm)

/-- Value. The closure for the identity puts each strand on a circle of its own. -/
theorem closeStrands_id {S : Type} (hc : IsCutting (fun s : S => [s]) ∧ ∀ s : S, [s] ≠ [])
    (D : TangleDiagram S) : closeStrands k (fun s => [s]) hc (of k _ D) = of k _ D := by
  rw [closeStrands, join_of]
  exact of_iso (TangleDiagram.Iso.of_same (V := D.V) (L := D.L) rfl
    (fun s => List.flatMap_singleton ..) _ _ _ _ _ _ _ _)

/-- Value. The closure of one strand is the closure of the line to the circle. -/
theorem closeStrands_singleton (hc : IsCutting (fun _ : Unit => [()]) ∧ ∀ _ : Unit, [()] ≠ []) :
    closeStrands k (fun _ : Unit => [()]) hc = lineClosure k :=
  rfl

/-- Three strands close to one circle, in any order. -/
theorem isCutting_three (x y z : Fin 3) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    IsCutting (fun _ : Unit => [x, y, z]) ∧ ∀ _ : Unit, [x, y, z] ≠ [] :=
  ⟨⟨fun _ => by simp [h], fun _ _ hne => absurd rfl hne, fun t => ⟨(), by
    revert x y z t; decide⟩⟩, fun _ => List.cons_ne_nil _ _⟩

/-- Value. Two struts join the first of three strands to the other two. Closed in the order of the
strands, they are two crossing chords. -/
theorem closeStrands_twoStruts :
    closeStrands k (fun _ : Unit => [0, 1, 2]) (isCutting_three 0 1 2 (by decide))
      (of k _ twoStruts) = of k _ crossedChords := by
  rw [closeStrands, join_of, CloseStrands.of_join_twoStruts]

/-- Value. In the opposite order the same struts are two chords side by side. -/
theorem closeStrands_reverse_twoStruts :
    closeStrands k (fun _ : Unit => [2, 1, 0]) (isCutting_three 2 1 0 (by decide))
      (of k _ twoStruts) = of k _ parallelChords := by
  rw [closeStrands, join_of, CloseStrands.of_join_twoStruts_reverse]

/-- Non-example. So the closure depends on the order of the strands. -/
theorem closeStrands_ne_reverse [CharZero k] :
    closeStrands k (fun _ : Unit => [0, 1, 2]) (isCutting_three 0 1 2 (by decide)) ≠
      closeStrands k (fun _ : Unit => [2, 1, 0]) (isCutting_three 2 1 0 (by decide)) := fun h => by
  have h' := congrArg (fun f => f (of k _ twoStruts)) h
  simp only [closeStrands_twoStruts, closeStrands_reverse_twoStruts] at h'
  exact of_parallelChords_sub_of_crossedChords_ne_zero k (sub_eq_zero.2 h'.symm)

end Published3
