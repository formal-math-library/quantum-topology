/-
Tests of ascending link diagrams.
-/
import Canon.Published3.Diagram.Ascending
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Conway
import Mathlib.Tactic

/-!
# Tests of ascending link diagrams

* The walk from ordered base points meets every passage through a crossing exactly once, so that
  each of the `n` crossings is met twice (`mem_passages`, `nodup_passages`, `length_passages`).
* The ascending state is ascending for the same base points, it is the only ascending diagram with
  the same projection, and no crossing is changed exactly when the diagram is ascending. A crossing
  that is not reached from the base points is kept.
* The diagram of the unknot with one crossing is ascending for one of its two base points.
* The left-handed trefoil is not ascending for any base point.  Its ascending state has one crossing
  changed and the Conway polynomial of the unknot.
* The Hopf link is not ascending.  In its ascending state the component with the second base point
  passes over the other at both crossings, whichever component comes first.
-/

namespace Published3

namespace AscendingTest

open Diagram Diagram.Example Equiv

variable {D : PD} {o : D.Orientation} {l : List D.Dart}

/-! ### The walk from the base points -/

/-- Half of the darts are those at which a strand arrives. -/
theorem card_arrivals (o : D.Orientation) :
    (Finset.univ.filter fun a : D.Dart => o.out a = false).card = 2 * D.numCrossings := by
  have h1 : (Finset.univ.filter fun a : D.Dart => o.out a = false).card =
      (Finset.univ.filter fun a : D.Dart => ¬ o.out a = false).card := by
    refine Finset.card_bij (fun a _ => D.opp a) (fun a ha => ?_) (fun a _ a' _ h => ?_)
      (fun a ha => ⟨D.opp a, ?_, D.opp_opp a⟩)
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, by rw [o.out_opp, ha.2]; decide⟩
    · rw [← D.opp_opp a, h, D.opp_opp]
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [o.out_opp, Bool.eq_true_of_not_eq_false ha.2]
      rfl
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Dart))
    (fun a => o.out a = false)
  have h3 : (Finset.univ : Finset D.Dart).card = D.numCrossings * 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- The directions do not change along the walk. -/
theorem out_iterate (o : D.Orientation) (a : D.Dart) (m : ℕ) :
    o.out ((fun a => D.edge (D.opp a))^[m] a) = o.out a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', o.out_edge, o.out_opp, Bool.not_not, ih]

/-- A passage on the component of a base point is reached from it in fewer steps than there are
darts. -/
theorem exists_iterate (o : D.Orientation) {d a : D.Dart} (hd : o.out d = true)
    (ha : o.out a = false) (h : D.componentOf d = D.componentOf a) :
    ∃ m < Fintype.card D.Dart, a = (fun a => D.edge (D.opp a))^[m] (D.edge d) := by
  have hrel : InvolutionPair.CircleRel D.edgePerm D.oppPerm a d :=
    (InvolutionPair.circleRel_iff_eqvGen D.edge_edge D.opp_opp a d).2
      (Quotient.exact (Sum.inl_injective h.symm))
  have hcyc : (D.edgePerm * D.oppPerm).SameCycle (D.edge d) a := by
    rcases hrel with h1 | h1
    · have h2 : o.out a = o.out d := by
        refine Perm.SameCycle.rel_of_forall_rel_apply (r := fun x y => o.out x = o.out y)
          ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun x => ?_) h1
        show o.out x = o.out (D.opp (D.edge x))
        rw [o.out_opp, o.out_edge, Bool.not_not]
      rw [ha, hd] at h2
      cases h2
    · have h2 : (D.oppPerm * D.edgePerm)⁻¹ = D.edgePerm * D.oppPerm := by
        rw [mul_inv_rev, InvolutionPair.inv_eq_self D.edge_edge,
          InvolutionPair.inv_eq_self D.opp_opp]
      rw [← h2, Perm.sameCycle_inv]
      exact h1.symm
  have hs : ∀ m : ℕ, ((D.edgePerm * D.oppPerm) ^ m) (D.edge d) =
      (fun a => D.edge (D.opp a))^[m] (D.edge d) := by
    intro m
    rw [← Perm.iterate_eq_pow]
    rfl
  by_cases hx : D.edge d ∈ (D.edgePerm * D.oppPerm).support
  · obtain ⟨m, hm, rfl⟩ := hcyc.exists_pow_eq_of_mem_support hx
    exact ⟨m, hm.trans_le (Finset.card_le_univ _), hs m⟩
  · exact ⟨0, Fintype.card_pos_iff.2 ⟨a⟩, (hcyc.eq_of_left (Perm.notMem_support.1 hx)).symm⟩

/-- The walk meets exactly the passages through the crossings. -/
theorem mem_passages (h : IsBasePoints D o l) (a : D.Dart) :
    a ∈ passages D l ↔ o.out a = false := by
  obtain ⟨hout, -, hm⟩ := h
  unfold passages
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, ha⟩
    obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 ha
    rw [out_iterate, o.out_edge, hout d hd]
    rfl
  · intro ha
    obtain ⟨d, hd, hda⟩ := List.mem_map.1 (hm a)
    exact ⟨d, hd, List.mem_iterate.2 (exists_iterate o (hout d hd) ha hda)⟩

/-- Erasing the repetitions of a list leaves a list without repetitions. -/
theorem nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, ih _ ?_ _ rfl⟩
      · simp at hx
      · rw [← h, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The walk meets no passage twice. -/
theorem nodup_passages (D : PD) (l : List D.Dart) : (passages D l).Nodup :=
  nodup_eraseDups _

/-- The walk through a diagram with `n` crossings has `2 n` passages: every crossing is met
twice. -/
theorem length_passages (h : IsBasePoints D o l) : (passages D l).length = 2 * D.numCrossings := by
  rw [← card_arrivals o, ← List.toFinset_card_of_nodup (nodup_passages D l)]
  congr 1
  ext a
  rw [List.mem_toFinset, mem_passages h, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩

/-- Every crossing is met. -/
theorem exists_firstPassage (h : IsBasePoints D o l) (c : D.Crossing) :
    ∃ a ∈ firstPassage D l c, a.1 = c := by
  have hs : (firstPassage D l c).isSome := by
    rw [firstPassage, List.find?_isSome]
    cases hc : o.out (c, 0) with
    | false => exact ⟨(c, 0), (mem_passages h _).2 hc, by simp⟩
    | true =>
      refine ⟨D.opp (c, 0), (mem_passages h _).2 ?_, by simp [PD.opp]⟩
      rw [o.out_opp, hc]
      rfl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨a, ha, by simpa using List.find?_some ha⟩

/-! ### Ascending diagrams -/

/-- At each crossing there is one arriving dart above and one below. -/
theorem eq_of_isOver_eq (o : D.Orientation) {a a' : D.Dart} (h : a.1 = a'.1)
    (hout : o.out a = o.out a') (hover : D.isOver a = D.isOver a') : a = a' := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ∀ i j, f i = f j → g i = g j → i = j := by decide
  obtain ⟨c, i⟩ := a
  obtain ⟨c', j⟩ := a'
  obtain rfl : c = c' := h
  exact congrArg (Prod.mk c) (key (fun i => D.isOver (c, i)) (fun i => o.out (c, i))
    (D.isOver_rot c) (fun i => o.out_opp (c, i)) i j hover hout)

/-- A passage which comes first at its crossing comes before the other passage there. -/
theorem idxOf_lt_idxOf {a a' : D.Dart} (h : a.1 = a'.1) (hne : a ≠ a')
    (hfirst : firstPassage D l a.1 = some a) :
    (passages D l).idxOf a < (passages D l).idxOf a' := by
  obtain ⟨-, l₁, l₂, hl, hn⟩ := List.find?_eq_some_iff_append.1 hfirst
  have h1 : a ∉ l₁ := fun hm => by simpa using hn a hm
  have h2 : a' ∉ l₁ := fun hm => by simpa [h] using hn a' hm
  rw [hl, List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h2, List.idxOf_cons_self,
    List.idxOf_cons_ne _ hne]
  omega

/-- A diagram is ascending when, at each crossing, the passage below comes before the passage above
in the walk from the base points. -/
theorem isAscending_iff (hl : IsBasePoints D o l) :
    IsAscending D o l ↔ ∀ a a' : D.Dart, o.out a = false → o.out a' = false → a.1 = a'.1 →
      D.isOver a = false → D.isOver a' = true →
        (passages D l).idxOf a < (passages D l).idxOf a' := by
  constructor
  · rintro ⟨-, hb⟩ a a' ha _ h hu hv
    obtain ⟨x, hx, hxc⟩ := exists_firstPassage hl a.1
    have hxa : x = a := eq_of_isOver_eq o hxc
      (((mem_passages hl x).1 (List.mem_of_find?_eq_some hx)).trans ha.symm)
      ((hb _ x hx).trans hu.symm)
    subst hxa
    exact idxOf_lt_idxOf h (fun e => by simp [← e, hu] at hv) hx
  · refine fun hb => ⟨hl, fun c x hx => ?_⟩
    have hxc : x.1 = c := by simpa using List.find?_some hx
    have hxo : o.out x = false := (mem_passages hl x).1 (List.mem_of_find?_eq_some hx)
    subst hxc
    by_contra hover
    rw [Bool.not_eq_false] at hover
    have hrot : D.isOver (D.rot x) = false := by
      show D.isOver (x.1, x.2 + 1) = false
      rw [D.isOver_rot, hover]
      rfl
    have hopp : D.isOver (D.opp (D.rot x)) = false := by
      rw [← D.rot_rot]
      show D.isOver (x.1, x.2 + 1 + 1 + 1) = false
      rw [D.isOver_rot, D.isOver_rot, D.isOver_rot, hover]
      rfl
    obtain ⟨a, hac, hao, hau⟩ : ∃ a : D.Dart, a.1 = x.1 ∧ o.out a = false ∧ D.isOver a = false := by
      cases h : o.out (D.rot x) with
      | false => exact ⟨D.rot x, rfl, h, hrot⟩
      | true => exact ⟨D.opp (D.rot x), rfl, by rw [o.out_opp, h]; rfl, hopp⟩
    have h1 := hb a x hao hxo hac hau hover
    have h2 := idxOf_lt_idxOf hac.symm (fun e => by simp [e, hau] at hover) hx
    omega

/-- In the ascending state the strand that is met first passes below at every crossing. -/
theorem isOver_ascendingState_eq_false {c : D.Crossing} {a : D.Dart}
    (ha : a ∈ firstPassage D l c) : (ascendingState D l).isOver a = false := by
  have hc : a.1 = c := by simpa using List.find?_some ha
  show (D.isOver a ^^ (firstPassage D l a.1).any D.isOver) = false
  rw [hc, show firstPassage D l c = some a from ha, Option.any_some, Bool.xor_self]

/-- The orientation of the ascending state: all directions are kept. -/
def ascendingOrientation (o : D.Orientation) (l : List D.Dart) : (ascendingState D l).Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The ascending state is ascending for the same base points. -/
theorem isAscending_ascendingState (h : IsBasePoints D o l) :
    IsAscending (ascendingState D l) (ascendingOrientation o l) l :=
  ⟨h, fun _ _ ha => isOver_ascendingState_eq_false ha⟩

/-- The ascending state is the only choice of the over strands for which the diagram becomes
ascending. -/
theorem eq_isOver_ascendingState (hl : IsBasePoints D o l) (f : D.Dart → Bool)
    (hf : ∀ c i, f (c, i + 1) = !f (c, i)) (h : ∀ c, ∀ a ∈ firstPassage D l c, f a = false) :
    f = (ascendingState D l).isOver := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ∀ i, f i = g i → ∀ j, f j = g j := by decide
  funext d
  obtain ⟨a, ha, hc⟩ := exists_firstPassage hl d.1
  obtain ⟨c, i⟩ := a
  obtain rfl : c = d.1 := hc
  exact key (fun j => f (d.1, j)) (fun j => (ascendingState D l).isOver (d.1, j)) (hf d.1)
    ((ascendingState D l).isOver_rot d.1) i
    ((h _ _ ha).trans (isOver_ascendingState_eq_false ha).symm) d.2

/-- No crossing is changed in the ascending state exactly when the diagram is ascending. -/
theorem isOver_ascendingState_eq_iff (hl : IsBasePoints D o l) :
    (ascendingState D l).isOver = D.isOver ↔ IsAscending D o l :=
  ⟨fun h => ⟨hl, fun _ _ ha => h ▸ isOver_ascendingState_eq_false ha⟩,
    fun h => (eq_isOver_ascendingState hl D.isOver D.isOver_rot h.2).symm⟩

/-- A crossing that the walk from the base points does not reach is kept. -/
theorem isOver_ascendingState_of_not_reached {c : D.Crossing} (h : ∀ a ∈ passages D l, a.1 ≠ c)
    (i : ZMod 4) : (ascendingState D l).isOver (c, i) = D.isOver (c, i) := by
  have hc : firstPassage D l c = none := List.find?_eq_none.2 fun a ha => by simpa using h a ha
  show (D.isOver (c, i) ^^ (firstPassage D l c).any D.isOver) = D.isOver (c, i)
  rw [hc, Option.any_none, Bool.xor_false]

/-! ### Examples -/

/-- On the standard diagram of the left-handed trefoil every arc carries a base point, given by the
dart at which the arc starts and not by the one at which it ends; no base point and two base
points are not allowed. -/
theorem isBasePoints_trefoil :
    (∀ d, IsBasePoints trefoilLeft trefoilLeftOrientation [d] ↔
      trefoilLeftOrientation.out d = true) ∧
    ¬ IsBasePoints trefoilLeft trefoilLeftOrientation [] ∧
    ¬ IsBasePoints trefoilLeft trefoilLeftOrientation
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (3 : ZMod 4))] := by
  decide +kernel

/-- On the diagram of the unknot with one crossing the base point decides: the diagram is ascending
for the base point at which the upper strand leaves the crossing, and not for the one at which the
lower strand does. -/
theorem isAscending_kink :
    ∀ d : Fin 1 × ZMod 4, IsAscending kink kinkOrientation [d] ↔ d = (0, 1) := by
  decide +kernel

/-- The standard diagram of the trefoil, which is alternating, is not ascending for any choice of
the base point. -/
theorem not_isAscending_trefoil : ∀ d, ¬ IsAscending trefoilLeft trefoilLeftOrientation [d] := by
  decide +kernel

/-- The ascending state of the trefoil for the base point on the arc that starts at the dart
`(2, 3)` has one crossing changed, the crossing `0`. -/
theorem isOver_ascendingState_trefoil :
    ∀ x, (ascendingState trefoilLeft [((2 : Fin 3), (3 : ZMod 4))]).isOver x =
      (trefoilLeft.isOver x ^^ decide (x.1.val = 0)) := by
  decide +kernel

/-- The ascending state of the trefoil has the Conway polynomial of the unknot, while the trefoil
has the Conway polynomial `1 + z ^ 2`. -/
theorem conway_coeff_trefoil :
    (∀ k ≤ 3, LinkPoly.conway.coeff (ascendingState trefoilLeft [((2 : Fin 3), (3 : ZMod 4))])
      (ascendingOrientation trefoilLeftOrientation _) k = if k = 0 then 1 else 0) ∧
    ∀ k ≤ 3, LinkPoly.conway.coeff trefoilLeft trefoilLeftOrientation k =
      if k = 0 ∨ k = 2 then 1 else 0 := by
  decide +kernel

/-- The Hopf link is not ascending, whichever component comes first. -/
theorem not_isAscending_hopf : ∀ d d', ¬ IsAscending hopf hopfOrientation [d, d'] := by
  decide +kernel

/-- In the ascending state of the Hopf link the component that comes second passes over the other
at both crossings, so that it can be lifted off. -/
theorem isOver_ascendingState_hopf : ∀ d d', IsBasePoints hopf hopfOrientation [d, d'] →
    ∀ x, (ascendingState hopf [d, d']).isOver x =
      decide (hopf.componentOf x = hopf.componentOf d') := by
  decide +kernel

end AscendingTest

end Published3
