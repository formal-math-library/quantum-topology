/-
Tests for the Reidemeister equivalence of plane diagrams with numbered components.
-/
import Canon.Published.Diagram.NumberedReidemeister
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Diagram.ClaspKink
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.PlaneReindex

/-!
# Tests for the numbered Reidemeister equivalence

The relation is an equivalence relation, it is a finite chain of isotopies and moves, for the empty
set of forms it is the isotopy of the plane that keeps the numbering, and the relation without the
numbering is this one after a renumbering of one of the two diagrams.  Two diagrams are equivalent
under the moves of all oriented forms exactly if their links are isotopic, component by component.

The example is a clasp of two circles together with a separate circle.  A kink on the separate
circle is added by a move of one form and by no move of another kind.  When the separate circle
changes its number with a circle of the clasp, the diagram is no longer equivalent to the old one,
whatever moves are allowed, while the relation without the numbering holds.
-/

namespace Published.Diagram

open _root_.Diagram _root_.Diagram.Witness

variable {n : ℕ} {S T : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
  {D D' : PlaneDiagram n}

/-- The relation is an equivalence relation on the diagrams with `n` numbered components. -/
theorem numberedReidemeisterEquivalentWithin_equivalence
    (S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)) :
    Equivalence (NumberedReidemeisterEquivalentWithin (n := n) S) :=
  ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

/-- Each step can be undone by a step, so two diagrams are equivalent exactly if a finite chain of
isotopies and moves leads from the first to the second. -/
theorem numberedReidemeisterEquivalentWithin_iff_chain :
    NumberedReidemeisterEquivalentWithin S D D' ↔
      Relation.ReflTransGen
        (fun E E' : PlaneDiagram n => E.NumberedIsotopic E' ∨ ∃ τ ∈ S, E.IsOrientedMove τ E')
        D D' := by
  constructor
  · intro h
    induction h with
    | rel E E' h => exact Relation.ReflTransGen.single h
    | refl E => exact Relation.ReflTransGen.refl
    | symm E E' _ ih =>
      clear * - ih
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rcases h with h | ⟨τ, hτ, h⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨τ, hτ, h.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · exact Relation.EqvGen.reflTransGen_le_eqvGen _ _ _

/-- The relation grows with the set of allowed forms. -/
theorem NumberedReidemeisterEquivalentWithin.mono (hST : S ⊆ T)
    (h : NumberedReidemeisterEquivalentWithin S D D') :
    NumberedReidemeisterEquivalentWithin T D D' :=
  Relation.EqvGen.mono (fun _ _ h => Or.imp_right (fun ⟨τ, hτ, h⟩ => ⟨τ, hST hτ, h⟩) h) _ _ h

/-- With no move allowed, the relation is the isotopy of the plane that keeps the numbering. -/
theorem numberedReidemeisterEquivalentWithin_empty_iff :
    NumberedReidemeisterEquivalentWithin ∅ D D' ↔ D.NumberedIsotopic D' := by
  constructor
  · intro h
    induction h with
    | rel E E' h =>
      rcases h with h | ⟨τ, hτ, -⟩
      · exact h
      · exact absurd hτ (Set.notMem_empty τ)
    | refl E => exact PlaneDiagram.NumberedIsotopic.refl E
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · exact fun h => Relation.EqvGen.rel _ _ (Or.inl h)

/-! ### The relation without the numbering -/

/-- A move between two diagrams is a move of the same form after both have been renumbered. -/
theorem isForwardMove_reindex {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : D.IsForwardMove τ D') (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsForwardMove τ (D'.reindex σ) := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨c, r, i, a, b, s, t, h, h1, h2⟩ := h
    refine ⟨c, r, σ.symm i, a, b, s, t, h.reindex σ, ?_, ?_⟩
    · rw [PlaneDiagram.reindex_symm_apply]
      exact h1
    · rw [PlaneDiagram.reindex_isOver_symm]
      exact h2
  · obtain ⟨c, r, i, j, a, b, a', b', p, q, h, h1, h2⟩ := h
    refine ⟨c, r, σ.symm i, σ.symm j, a, b, a', b', p, q, h.reindex σ, h1, ?_⟩
    rw [PlaneDiagram.reindex_symm_apply, PlaneDiagram.reindex_symm_apply]
    exact h2
  · obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h, h1, h2, h3⟩ := h
    refine ⟨c, r, σ.symm i, σ.symm j, σ.symm k, a, b, a', b', a'', b'', x, y, z, x', y', z',
      h.reindex σ, ?_, ?_, ?_⟩
    · rw [PlaneDiagram.reindex_symm_apply, PlaneDiagram.reindex_symm_apply]
      exact h1
    · rw [PlaneDiagram.reindex_symm_apply, PlaneDiagram.reindex_symm_apply]
      exact h2
    · rw [PlaneDiagram.reindex_symm_apply, PlaneDiagram.reindex_symm_apply]
      exact h3

/-- Equivalent diagrams stay equivalent when both are renumbered in the same way. -/
theorem NumberedReidemeisterEquivalentWithin.reindex
    (h : NumberedReidemeisterEquivalentWithin S D D') (σ : Equiv.Perm (Fin n)) :
    NumberedReidemeisterEquivalentWithin S (D.reindex σ) (D'.reindex σ) := by
  induction h with
  | rel E E' h =>
    refine Relation.EqvGen.rel _ _ (h.imp (fun h => h.reindex σ) ?_)
    rintro ⟨τ, hτ, h⟩
    exact ⟨τ, hτ, h.imp (fun h => isForwardMove_reindex h σ) fun h => isForwardMove_reindex h σ⟩
  | refl E => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **The relation that disregards the numbering**: two diagrams can be transformed into each other
by moves of the forms in `S` and arbitrary isotopies of the plane exactly if they are equivalent as
numbered diagrams after a renumbering of the first. -/
theorem orientedReidemeisterEquivalentWithin_iff_exists_reindex :
    D.OrientedReidemeisterEquivalentWithin S D' ↔
      ∃ σ : Equiv.Perm (Fin n), NumberedReidemeisterEquivalentWithin S (D.reindex σ) D' := by
  constructor
  · intro h
    induction h with
    | rel E E' h =>
      rcases h with ⟨σ, h⟩ | h
      · exact ⟨σ, Relation.EqvGen.rel _ _ (Or.inl h)⟩
      · exact ⟨1, Relation.EqvGen.rel _ _ (Or.inr h)⟩
    | refl E => exact ⟨1, Relation.EqvGen.refl _⟩
    | symm E E' _ ih =>
      obtain ⟨σ, h⟩ := ih
      refine ⟨σ.symm, ?_⟩
      have h1 := Relation.EqvGen.symm _ _ (h.reindex σ.symm)
      have h2 : (E.reindex σ).reindex σ.symm = E :=
        PlaneDiagram.ext (fun i t => by
          rw [PlaneDiagram.reindex_apply, PlaneDiagram.reindex_apply, Equiv.apply_symm_apply])
          fun i t => by
          rw [PlaneDiagram.reindex_isOver, PlaneDiagram.reindex_isOver, Equiv.apply_symm_apply]
      rwa [h2] at h1
    | trans E E' E'' _ _ ih ih' =>
      obtain ⟨σ, h⟩ := ih
      obtain ⟨τ, h'⟩ := ih'
      exact ⟨σ * τ, Relation.EqvGen.trans _ _ _ (h.reindex τ) h'⟩
  · rintro ⟨σ, h⟩
    refine (PlaneDiagram.planeIsotopic_reindex D σ).orientedReidemeisterEquivalentWithin.trans ?_
    exact Relation.EqvGen.mono
      (fun _ _ h => Or.imp_left PlaneDiagram.NumberedIsotopic.planeIsotopic h) _ _ h

/-- For knot diagrams there is only one numbering, and the two relations agree. -/
theorem numberedReidemeisterEquivalentWithin_iff_of_knot {K K' : PlaneDiagram 1} :
    NumberedReidemeisterEquivalentWithin S K K' ↔ K.OrientedReidemeisterEquivalentWithin S K' := by
  rw [orientedReidemeisterEquivalentWithin_iff_exists_reindex]
  constructor
  · exact fun h => ⟨1, h⟩
  · rintro ⟨σ, h⟩
    rwa [Subsingleton.elim σ 1] at h

/-! ### The links of the diagrams -/

open scoped Manifold in
/-- Equivalent diagrams are diagrams of the same links with numbered components. -/
theorem NumberedReidemeisterEquivalentWithin.isDiagramOf_iff
    (h : NumberedReidemeisterEquivalentWithin S D D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨τ, -, h⟩
    · exact ⟨fun hL => h.isDiagramOf hL, fun hL => h.symm.isDiagramOf hL⟩
    · rcases h with h | h
      · exact h.isReidemeisterMove.isDiagramOf_iff L
      · exact (h.isReidemeisterMove.isDiagramOf_iff L).symm
  | refl E => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open scoped Manifold in
/-- **Reidemeister's theorem with numbered components**: two diagrams of links are equivalent under
the moves of all oriented forms exactly if the links are isotopic, the `i`-th component to the
`i`-th component for every `i`; the third move with three positive crossings is not needed. -/
theorem numberedReidemeisterEquivalentWithin_iff_isotopic
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L')
    (hS : {Sum.inr (Sum.inr (true, true, true))}ᶜ ⊆ S) :
    NumberedReidemeisterEquivalentWithin S D D' ↔ L.IsotopicB L' := by
  constructor
  · exact fun h => ((h.isDiagramOf_iff L).1 hD).isotopic hD'
  · obtain ⟨M, hM, pM⟩ := hD
    obtain ⟨M', hM', pM'⟩ := hD'
    intro h
    have h1 : NumberedReidemeisterEquivalentWithin {Sum.inr (Sum.inr (true, true, true))}ᶜ D D' :=
      numberedEquivalentWithin_of_isotopic ((hM.symm.trans h).trans hM') pM pM'
    exact h1.mono hS

/-! ### A clasp and a separate circle -/

/-- A kink on the separate circle is added by a first move of one oriented form. -/
theorem exists_numberedReidemeisterEquivalentWithin_claspKinkPlane :
    ∃ κ : Bool × Bool, NumberedReidemeisterEquivalentWithin {Sum.inl κ} (claspKinkPlane false)
      (claspKinkPlane true) := by
  obtain ⟨κ, h⟩ := addsKink_claspKinkPlane.exists_isForwardMove
  exact ⟨κ, Relation.EqvGen.rel _ _ (Or.inr ⟨_, rfl, Or.inl h⟩)⟩

/-- Without first moves the parity of the number of crossings is kept. -/
theorem NumberedReidemeisterEquivalentWithin.crossingNumber_mod_two
    (hS : S ⊆ Set.range Sum.inr) (h : NumberedReidemeisterEquivalentWithin S D D') :
    D'.crossingNumber % 2 = D.crossingNumber % 2 := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨τ, hτ, h⟩
    · rw [h.crossingNumber_eq]
    · obtain ⟨κ | κ, rfl⟩ := hS hτ
      · rcases (PlaneDiagram.isOmega2_iff_exists_isOrientedMove.2 ⟨κ, h⟩).crossingNumber with e | e <;>
          omega
      · rw [(PlaneDiagram.isOmega3_iff_exists_isOrientedMove.2 ⟨κ, h⟩).crossingNumber_eq]
  | refl E => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- The kink on the separate circle is not added by second and third moves. -/
theorem not_numberedReidemeisterEquivalentWithin_claspKinkPlane (hS : S ⊆ Set.range Sum.inr) :
    ¬ NumberedReidemeisterEquivalentWithin S (claspKinkPlane false) (claspKinkPlane true) := by
  intro h
  have h1 := h.crossingNumber_mod_two hS
  have h2 := addsKink_claspKinkPlane.crossingNumber_eq
  omega

/-- For two different curves the parity of the number of points at which the first passes over the
second is an invariant, whatever moves are allowed. -/
theorem NumberedReidemeisterEquivalentWithin.ncard_overPoints_mod_two
    (h : NumberedReidemeisterEquivalentWithin S D D') {l m : Fin n} (hlm : l ≠ m) :
    (D'.overPoints l m).ncard % 2 = (D.overPoints l m).ncard % 2 := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨τ, -, h⟩
    · rw [h.ncard_overPoints]
    · exact (PlaneDiagram.isReidemeisterMove_iff_exists_isOrientedMove.2
        ⟨τ, h⟩).ncard_overPoints_mod_two hlm
  | refl E => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- In the clasp the finger, which has the number `2`, passes over the round circle, which has the
number `1`, exactly once. -/
theorem ncard_overPoints_claspKinkPlane (a : Bool) :
    ((claspKinkPlane a).overPoints 2 1).ncard = 1 := by
  have h : (claspKinkPlane a).overPoints 2 1 =
      (bigonDiagram true true false).overPoints 1 0 := by
    have e2 : claspKinkPlane a 2 = bigonDiagram true true false 1 :=
      PlaneDiagram.consKnot_succ _ _ _ _ 1
    have e1 : claspKinkPlane a 1 = bigonDiagram true true false 0 :=
      PlaneDiagram.consKnot_succ _ _ _ _ 0
    have o2 : ∀ t, (claspKinkPlane a).IsOver 2 t ↔ (bigonDiagram true true false).IsOver 1 t :=
      PlaneDiagram.consKnot_isOver_succ _ _ _ _ 1
    simp only [PlaneDiagram.overPoints, e1, e2, o2]
  rw [h, PlaneDiagram.overPoints_clasp, Set.ncard_singleton]

/-- The separate circle, which has the number `0`, passes over no other circle. -/
theorem overPoints_claspKinkPlane_zero (a : Bool) (i : Fin 2) :
    (claspKinkPlane a).overPoints 0 i.succ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨s, t, hs, ht, -⟩
  have e : claspKinkPlane a i.succ = bigonDiagram true true false i :=
    PlaneDiagram.consKnot_succ _ _ _ _ i
  rw [e] at ht
  exact kinkDiagram_add_ne_bigonDiagram a i s t (hs.trans ht.symm)

/-- **The numbering matters**: exchanging the numbers of the separate circle and of the finger of
the clasp gives a diagram that is not equivalent to the first one as a numbered diagram, whatever
moves are allowed, although the two are the same picture. -/
theorem not_numberedReidemeisterEquivalentWithin_reindex (a : Bool) :
    ¬ NumberedReidemeisterEquivalentWithin S (claspKinkPlane a)
        ((claspKinkPlane a).reindex (Equiv.swap 0 2)) ∧
      (claspKinkPlane a).OrientedReidemeisterEquivalentWithin S
        ((claspKinkPlane a).reindex (Equiv.swap 0 2)) := by
  refine ⟨fun h => ?_, (PlaneDiagram.planeIsotopic_reindex _ _).orientedReidemeisterEquivalentWithin⟩
  have h1 := h.ncard_overPoints_mod_two (l := 2) (m := 1) (by decide)
  have h2 : ((claspKinkPlane a).reindex (Equiv.swap 0 2)).overPoints 2 1 =
      (claspKinkPlane a).overPoints 0 (0 : Fin 2).succ := rfl
  rw [ncard_overPoints_claspKinkPlane, h2, overPoints_claspKinkPlane_zero, Set.ncard_empty] at h1
  omega

end Published.Diagram
