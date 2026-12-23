/-
Tests for the codes of plane diagrams with labelled curves.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Published.LinkDiagram.LabelledCode

namespace Published

namespace LinkDiagram

namespace LabelledCodeSanity

open Diagram Diagram.Example

variable {Λ : Type*} {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}

/-- The components of a code correspond to the curves of a plane diagram on which it is placed. -/
theorem exists_componentEquiv {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (h : P.IsMarking o D comp par) :
    ∃ e : P.Component ≃ Fin k, ∀ d, e (P.componentOf d) = comp d := by
  classical
  have hcard :
      Fintype.card (Fin P.loops) = Fintype.card {i : Fin k // ∀ t, D i t ∉ D.crossings} := by
    rw [Fintype.card_fin, h.2.2.2.2.2.2, Nat.card_eq_fintype_card]
  let g : Fin P.loops ≃ {i : Fin k // ∀ t, D i t ∉ D.crossings} := Fintype.equivOfCardEq hcard
  let f : P.Component → Fin k := Sum.elim
    (Quotient.lift comp fun d d' hr => h.comp_eq_of_rel hr) fun l => g l
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) hab
      · induction a using Quotient.inductionOn with
        | h d =>
          induction b using Quotient.inductionOn with
          | h d' => exact congrArg Sum.inl (Quotient.sound (h.rel_of_comp_eq hab))
      · induction a using Quotient.inductionOn with
        | h d =>
          have hd : comp d = g b := hab
          exact absurd (h.mem_crossings d) (by rw [hd]; exact (g b).2 _)
      · induction b using Quotient.inductionOn with
        | h d =>
          have hd : (g a : Fin k) = comp d := hab
          exact absurd (h.mem_crossings d) (by rw [← hd]; exact (g a).2 _)
      · exact congrArg Sum.inr (g.injective (Subtype.ext hab))
    · intro i
      by_cases hi : ∀ t, D i t ∉ D.crossings
      · exact ⟨Sum.inr (g.symm ⟨i, hi⟩), by simp [f]⟩
      · push Not at hi
        obtain ⟨t, ht⟩ := hi
        obtain ⟨d, hd⟩ := h.exists_comp_eq ht
        exact ⟨P.componentOf d, hd⟩
  exact ⟨Equiv.ofBijective f hf, fun d => rfl⟩

/-! ### Codes without labels -/

/-- With one label for all components, a labelled code of a plane diagram is a code of the
diagram. -/
theorem isLabelledCodeOf_unit_iff (c : P.Component → Unit) (l : Fin k → Unit) :
    IsLabelledCodeOf P o c D l ↔ P.Presents o D := by
  constructor
  · rintro ⟨e, par, -, h⟩
    exact ⟨_, par, h⟩
  · rintro ⟨comp, par, h⟩
    obtain ⟨e, he⟩ := exists_componentEquiv h
    obtain rfl : comp = fun d => e (P.componentOf d) := funext fun d => (he d).symm
    exact ⟨e, par, fun a => rfl, h⟩

/-- Every code of a plane diagram becomes a labelled code of the diagram with labelled curves,
with labels that are carried over from the curves to the components. -/
theorem exists_label_of_presents (h : P.Presents o D) (l : Fin k → Λ) :
    ∃ c : P.Component → Λ, IsLabelledCodeOf P o c D l := by
  obtain ⟨comp, par, h⟩ := h
  obtain ⟨e, he⟩ := exists_componentEquiv h
  obtain rfl : comp = fun d => e (P.componentOf d) := funext fun d => (he d).symm
  exact ⟨fun a => l (e a), e, par, fun a => rfl, h⟩

/-- Every plane diagram with labelled curves has a labelled code. -/
theorem exists_isLabelledCodeOf (D : PlaneDiagram k) (l : Fin k → Λ) :
    ∃ (P : PD) (o : P.Orientation) (c : P.Component → Λ), IsLabelledCodeOf P o c D l := by
  obtain ⟨P, o, h⟩ := PD.exists_presents D
  exact ⟨P, o, exists_label_of_presents h l⟩

/-! ### Labels -/

/-- Numbering the curves of a diagram numbers the components of its code. -/
theorem bijective_of_numbered {c : P.Component → Fin k} (h : IsLabelledCodeOf P o c D id) :
    Function.Bijective c := by
  obtain ⟨e, -, he, -⟩ := h
  rw [show c = e from funext fun a => (he a).symm]
  exact e.bijective

/-- Every label is carried by as many components of the code as curves of the diagram. -/
theorem card_label_eq {c : P.Component → Λ} {l : Fin k → Λ} (h : IsLabelledCodeOf P o c D l)
    (x : Λ) : Nat.card {a // c a = x} = Nat.card {i // l i = x} := by
  obtain ⟨e, -, he, -⟩ := h
  exact Nat.card_congr (e.subtypeEquiv fun a => by rw [he])

/-- The crossings at which a strand labelled `x` passes over a strand labelled `y` are as many in
the code as in the diagram. -/
theorem ncard_crossings_label {c : P.Component → Λ} {l : Fin k → Λ}
    (h : IsLabelledCodeOf P o c D l) (x y : Λ) :
    {q : P.Crossing | ∃ i, P.isOver (q, i) = true ∧ c (P.componentOf (q, i)) = x ∧
        c (P.componentOf (q, i + 1)) = y}.ncard =
      {p | ∃ i j s t, D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
        l i = x ∧ l j = y}.ncard := by
  obtain ⟨e, par, he, h⟩ := h
  have hover := h.isOver_iff
  have hpt := h.apply_dart_eq
  have hunder : ∀ q i, P.isOver (q, i) = true →
      ¬ D.IsOver (e (P.componentOf (q, i + 1))) (par (q, i + 1)) := fun q i hi hu => by
    have := (hover (q, i + 1)).2 hu
    rw [P.isOver_rot, hi] at this
    exact absurd this (by decide)
  rw [← (h.bijOn.injOn.mono (Set.subset_univ _)).ncard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨i, hi, hx, hy⟩, rfl⟩
    exact ⟨_, _, par (q, i), par (q, i + 1), hpt (q, i), hpt (q, i + 1), (hover (q, i)).1 hi,
      hunder q i hi, (he _).trans hx, (he _).trans hy⟩
  · rintro ⟨i, j, s, t, hs, ht, hi, hj, hx, hy⟩
    have hne := D.not_sameParam_of_over hi hj
    have hst : D i s = D j t := hs.trans ht.symm
    obtain ⟨q, -, hq⟩ := h.bijOn.surjOn (hs ▸ D.mem_crossings hst hne : p ∈ D.crossings)
    obtain ⟨m, hm⟩ : ∃ m, P.isOver (q, m) = true := by
      cases h0 : P.isOver (q, 0)
      · exact ⟨0 + 1, by rw [P.isOver_rot, h0]; rfl⟩
      · exact ⟨0, h0⟩
    have hq' : ∀ m, D (e (P.componentOf (q, m))) (par (q, m)) = p := fun m => (hpt (q, m)).trans hq
    refine ⟨q, ⟨m, hm, ?_, ?_⟩, hq⟩
    · rcases D.sameParam_or_sameParam hst ((hq' m).trans hs.symm) hne with h1 | h1
      · rw [← he, ← hx, h1.1]
      · exact absurd ((D.over_iff_of_sameParam h1).1 ((hover _).1 hm)) hj
    · rcases D.sameParam_or_sameParam hst ((hq' (m + 1)).trans hs.symm) hne with h1 | h1
      · exact absurd ((D.over_iff_of_sameParam h1).2 hi) (hunder q m hm)
      · rw [← he, ← hy, h1.1]

/-- Two labelled codes of one diagram with labelled curves differ by a relabelling of the crossings
and darts that carries the arcs, the over strands, the directions and the labels of the components
of one code to those of the other. -/
theorem exists_relabelling {P' : PD} {o' : P'.Orientation} {c : P.Component → Λ}
    {c' : P'.Component → Λ} {l : Fin k → Λ} (h : IsLabelledCodeOf P o c D l)
    (h' : IsLabelledCodeOf P' o' c' D l) :
    P.loops = P'.loops ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ q i, P'.edge (e q, i + r q) =
        (e (P.edge (q, i)).1, (P.edge (q, i)).2 + r (P.edge (q, i)).1)) ∧
      (∀ q i, P'.isOver (e q, i + r q) = P.isOver (q, i)) ∧
      (∀ q i, o'.out (e q, i + r q) = o.out (q, i)) ∧
      ∀ q i, c' (P'.componentOf (e q, i + r q)) = c (P.componentOf (q, i)) := by
  obtain ⟨f, par, hf, hm⟩ := h
  obtain ⟨f', par', hf', hm'⟩ := h'
  obtain ⟨hl, e, r, h1, h2, h3, h4⟩ := hm.exists_relabelling_sameParam hm'
  exact ⟨hl, e, r, h1, h2, h3, fun q i => by rw [← hf, ← hf', (h4 q i).1]⟩

/-! ### The Hopf link with labelled components -/

/-- The two circles of the diagram of the Hopf link, labelled `a` and `b`: at the first crossing
of the standard code the strand through the darts `0` and `2` belongs to the component labelled
`a` and the strand through `1` and `3`, which passes over, to the component labelled `b`; at the
second crossing it is the other way round. -/
theorem isLabelledCodeOf_hopf (a b : Λ) :
    ∃ c : hopfCode.Component → Λ,
      IsLabelledCodeOf hopfCode hopfCodeOrientation c hopfFlatPlane ![a, b] ∧
        c (hopfCode.componentOf ((0 : Fin 2), 0)) = a ∧
        c (hopfCode.componentOf ((0 : Fin 2), 1)) = b ∧
        c (hopfCode.componentOf ((1 : Fin 2), 0)) = b ∧
        c (hopfCode.componentOf ((1 : Fin 2), 1)) = a := by
  obtain ⟨e, he⟩ := exists_componentEquiv PD.isMarking_hopfCode_hopfFlatPlane
  have h := PD.isMarking_hopfCode_hopfFlatPlane
  rw [show HopfProjection.comp = fun d => e (hopfCode.componentOf d) from
    funext fun d => (he d).symm] at h
  exact ⟨fun x => ![a, b] (e x), ⟨e, _, fun x => rfl, h⟩, by simp [he, HopfProjection.comp],
    by simp [he, HopfProjection.comp], by simp [he, HopfProjection.comp],
    by simp [he, HopfProjection.comp]⟩

/-- A code of the Hopf link whose two components carry the same label does not describe the diagram
whose two curves carry different labels. -/
theorem not_isLabelledCodeOf_hopf {a b : Λ} (hab : a ≠ b) (x : Λ) :
    ¬ IsLabelledCodeOf hopfCode hopfCodeOrientation (fun _ => x) hopfFlatPlane ![a, b] := by
  rintro ⟨e, -, he, -⟩
  have h0 := he (e.symm 0)
  have h1 := he (e.symm 1)
  rw [Equiv.apply_symm_apply] at h0 h1
  exact hab (h0.trans h1.symm)

/-- Labels sit on the right components.  Two round circles in the plane cross at two points, and
the first circle passes over the second at both.  A code describes this diagram with the labels
`a` and `b` of the circles only if the component that passes over is labelled `a`: with the labels
exchanged the code describes it no more. -/
theorem isLabelledCodeOf_unlinked_circles {a b : Λ} (hab : a ≠ b) :
    ∃ (P : PD) (o : P.Orientation) (c c' : P.Component → Λ) (D : PlaneDiagram 2),
      (∀ i t, D i t = hopfFlatPlane i t) ∧ (∀ i t, D.IsOver i t → i = 0) ∧
      (∀ x, c x = a ∧ c' x = b ∨ c x = b ∧ c' x = a) ∧
      IsLabelledCodeOf P o c D ![a, b] ∧ ¬ IsLabelledCodeOf P o c' D ![a, b] := by
  obtain ⟨D, hD, -, hm⟩ := PD.isMarking_hopfCode_hopfFlatPlane.exists_crossingChange (0 : Fin 2)
  obtain ⟨e, he⟩ := exists_componentEquiv hm
  have hdart : ∀ d : Fin 2 × ZMod 4, (hopfCode.crossingChange (0 : Fin 2)).isOver d = true →
      HopfProjection.comp d = 0 := by
    rintro ⟨q, i⟩
    fin_cases q <;> fin_cases i <;> decide
  have hov : ∀ i t, D.IsOver i t → i = 0 := by
    intro i t hi
    obtain ⟨j, u, h1, h2⟩ := D.isOver_crossing hi
    obtain ⟨q, -, hq⟩ := hm.bijOn.surjOn (D.mem_crossings h1 h2)
    rcases D.sameParam_or_sameParam (hm.apply_eq q) hq.symm (hm.not_sameParam q) with h3 | h3
    · exact h3.1.trans (hdart _ ((hm.isOver_iff _).2 ((D.over_iff_of_sameParam h3).1 hi)))
    · exact h3.1.trans (hdart _ ((hm.isOver_iff _).2 ((D.over_iff_of_sameParam h3).1 hi)))
  have hm' := hm
  rw [show HopfProjection.comp = fun d => e ((hopfCode.crossingChange (0 : Fin 2)).componentOf d)
    from funext fun d => (he d).symm] at hm'
  refine ⟨_, _, fun x => ![a, b] (e x), fun x => ![b, a] (e x), D, hD, hov, fun x => ?_,
    ⟨e, _, fun x => rfl, hm'⟩, fun h => ?_⟩
  · have : ∀ i : Fin 2, ![a, b] i = a ∧ ![b, a] i = b ∨ ![a, b] i = b ∧ ![b, a] i = a :=
      Fin.forall_fin_two.2 ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    exact this (e x)
  · have h1 := ncard_crossings_label h b a
    rw [show {p | ∃ i j s t, D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
        ![a, b] i = b ∧ ![a, b] j = a} = ∅ from Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨i, j, s, t, -, -, hi, -, hb, -⟩ := hp
      rw [hov i s hi] at hb
      exact hab hb, Set.ncard_empty, Set.ncard_eq_zero] at h1
    refine (Set.eq_empty_iff_forall_notMem.1 h1 (1 : Fin 2)) ⟨1, rfl, ?_, ?_⟩
    · exact congrArg ![b, a] (he ((1 : Fin 2), 1))
    · exact congrArg ![b, a] (he ((1 : Fin 2), 1 + 1))

end LabelledCodeSanity

end LinkDiagram

end Published
