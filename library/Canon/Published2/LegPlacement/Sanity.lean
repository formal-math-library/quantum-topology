import Canon.Published2.LegPlacement
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.TwoChordsStrand

/-!
# Tests for legs attached to an interval in a given order

What one meets along the interval and at the other places; the order in which the legs are listed
already; the symmetrization map is the average over all orders; diagrams that agree up to the order
of their free legs have the same set of placements; and two struts, which give two chords side by
side for one order and two crossing chords for another.
-/

noncomputable section

namespace Published2.LegPlacementSanity

open Jacobi TangleDiagram TangleSpace Published2.LegPlacement

section general

variable {S : Type} [DecidableEq S] (D : TangleDiagram S) (s : S)
  (order : Fin (D.numLegs s) ≃ {l : D.L // l ∈ D.legs s})

omit [DecidableEq S] in
/-- The legs in a given order are a reordering of the legs at the site. -/
theorem ofFn_perm : (List.ofFn fun i => (order i : D.L)).Perm (D.legs s) := by
  refine (List.perm_ext_iff_of_nodup ?_ (D.legs_nodup s)).mpr fun l => ?_
  · exact List.nodup_ofFn.mpr (Subtype.val_injective.comp order.injective)
  · rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (order i).2, fun hl => ⟨order.symm ⟨l, hl⟩, by simp⟩⟩

/-- The interval bears as many legs as had the colour, and the leg `order i` is the one that is
met after `i` others. -/
theorem legs_onInterval_getElem (i : Fin (D.numLegs s)) :
    (onInterval D s order).numLegs s = D.numLegs s ∧
      ((onInterval D s order).legs s)[(i : ℕ)]? = some (order i : D.L) := by
  have h : (onInterval D s order).legs s = List.ofFn fun i => (order i : D.L) :=
    setLegs_legs_self D (ofFn_perm D s order)
  refine ⟨?_, ?_⟩
  · exact (congrArg List.length h).trans List.length_ofFn
  · exact (congrArg (fun m : List D.L => m[(i : ℕ)]?) h).trans (by simp)

/-- At the other sites, and in the graph, nothing changes. -/
theorem legs_onInterval_of_ne {t : S} (h : t ≠ s) :
    (onInterval D s order).legs t = D.legs t ∧ (onInterval D s order).graph = D.graph :=
  ⟨setLegs_legs_of_ne D _ h, rfl⟩

omit [DecidableEq S] in
/-- Every list of the legs of the colour comes from exactly one order of them. -/
theorem existsUnique_order {l : List D.L} (hl : l.Perm (D.legs s)) :
    ∃! order : Fin (D.numLegs s) ≃ {l : D.L // l ∈ D.legs s},
      (List.ofFn fun i => (order i : D.L)) = l := by
  have hn : l.length = D.numLegs s := hl.length_eq
  have hnd : l.Nodup := hl.nodup_iff.mpr (D.legs_nodup s)
  have hbij : Function.Bijective (fun i : Fin (D.numLegs s) =>
      (⟨l.get (i.cast hn.symm), hl.mem_iff.mp (List.get_mem _ _)⟩ :
        {l : D.L // l ∈ D.legs s})) := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · have h := hnd.injective_get (congrArg Subtype.val hij)
      exact Fin.cast_injective _ h
    · obtain ⟨i, hi⟩ := List.get_of_mem (hl.mem_iff.mpr x.2)
      exact ⟨i.cast hn, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_, fun e he => ?_⟩
  · refine List.ext_getElem (by simp [hn]) fun i h₁ h₂ => ?_
    simp
  · refine Equiv.ext fun i => Subtype.ext ?_
    subst he
    simp

/-- The order in which `D` lists the legs of the colour gives `D` itself. -/
theorem exists_onInterval_eq_self : ∃ order, onInterval D s order = D := by
  obtain ⟨order, h, -⟩ := existsUnique_order D s (List.Perm.refl (D.legs s))
  exact ⟨order, (congrArg (D.setLegs s) h).trans (setLegs_self D s)⟩

/-- **The symmetrization map is the average over the orders.** The image of a diagram with `n` legs
of the colour `s` is the sum of the `n!` diagrams with these legs attached in one of their orders,
divided by `n!`. -/
theorem symmetrizationAt_of_eq_sum {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    symmetrizationAt k s κ κ' (Or.inl hs) hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ∑ order : Fin (D.numLegs s) ≃ {l : D.L // l ∈ D.legs s},
          of k κ' (onInterval D s order) := by
  refine (lift_of _ _ _ _ _ _ D).trans (congrArg _ ?_)
  rw [← List.sum_toFinset _ (List.nodup_permutations _ (D.legs_nodup s))]
  refine (Finset.sum_bij (fun order _ => List.ofFn fun i => (order i : D.L)) ?_ ?_ ?_ ?_).symm
  · intro order _
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (ofFn_perm D s order))
  · intro e _ e' _ h
    exact (existsUnique_order D s (ofFn_perm D s e')).unique h rfl
  · intro l hl
    obtain ⟨order, h, -⟩ :=
      existsUnique_order D s (List.mem_permutations.mp (List.mem_toFinset.mp hl))
    exact ⟨order, Finset.mem_univ _, h⟩
  · exact fun _ _ => rfl

end general

section struts

open SmallDiagram

/-- The four legs of two struts in the order `p 0, p 1, p 2, p 3`. -/
def strutOrder (p : Equiv.Perm (Fin 4)) :
    Fin (parallelChords.numLegs ()) ≃
      {l : parallelChords.L // l ∈ parallelChords.legs ()} :=
  p.trans (Equiv.subtypeUnivEquiv (show ∀ l : Fin 4, l ∈ [0, 1, 2, 3] by decide)).symm

/-- Two struts with the legs `0, 1` and `2, 3`, placed in the order `0, 1, 2, 3`, give two chords
side by side; in the order `0, 2, 1, 3` they give two crossing chords. -/
theorem of_onInterval_strutOrder (k : Type*) [CommRing k] :
    of k (fun _ : Unit => SiteKind.interval) (onInterval parallelChords () (strutOrder 1)) =
      of k _ parallelChords ∧
    of k (fun _ : Unit => SiteKind.interval)
        (onInterval parallelChords () (strutOrder (Equiv.swap 1 2))) =
      of k _ crossedChords :=
  ⟨of_setLegs_parallelChords_of_interval rfl [0, 1, 2, 3] 1,
    of_setLegs_parallelChords_eq_crossedChords_of_interval rfl [0, 2, 1, 3] (Equiv.swap 1 2)⟩

/-- The order matters: the two placements of two struts differ in the space of diagrams on an
interval. -/
theorem of_onInterval_strutOrder_ne :
    of ℚ (fun _ : Unit => SiteKind.interval) (onInterval parallelChords () (strutOrder 1)) ≠
      of ℚ _ (onInterval parallelChords () (strutOrder (Equiv.swap 1 2))) := by
  rw [(of_onInterval_strutOrder ℚ).1, (of_onInterval_strutOrder ℚ).2]
  exact (of_line_crossedChords_ne ℚ).symm

end struts

end Published2.LegPlacementSanity

end
