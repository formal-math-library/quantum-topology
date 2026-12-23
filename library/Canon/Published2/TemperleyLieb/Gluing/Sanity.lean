import Canon.Published2.TemperleyLieb.Gluing
import Canon.TemperleyLieb.Encircle
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Hom.Set

/-!
# Tests for the gluing of half-diagrams

Examples: the four gluings of the two half-diagrams on three points with one link are the two
generators on three strands and their two products.
Non-examples: with the two half-diagrams exchanged; two half-diagrams with different numbers of
defects have no gluing.
Properties: two half-diagrams have a gluing exactly when they have equally many defects, and then
only one; every Temperley–Lieb diagram is the gluing of exactly one pair of half-diagrams; its
mirror image is the gluing of the same two half-diagrams in the other order.
-/

namespace Published2.TemperleyLiebGluingSanity

open Published2.TemperleyLieb TemperleyLiebB

variable {m n : ℕ} {x : _root_.TemperleyLieb.HalfDiagram n} {y : _root_.TemperleyLieb.HalfDiagram m}
  {d d' : Diagram m n}

/-- The half-diagram on three points with a link between the first two. -/
def left : _root_.TemperleyLieb.HalfDiagram 3 :=
  ⟨![1, 0, 2], by decide, by decide, by decide⟩

/-- The half-diagram on three points with a link between the last two. -/
def right : _root_.TemperleyLieb.HalfDiagram 3 :=
  ⟨![0, 2, 1], by decide, by decide, by decide⟩

/-- A half-diagram glued to its own mirror image gives a generator. -/
theorem isGluing_generators :
    IsGluing left left (Diagram.cupCap 0 (by decide)) ∧
      IsGluing right right (Diagram.cupCap 1 (by decide)) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-- The first generator with the second one above it has the link of the second one at the top and
the link of the first one at the bottom, and not the other way round. -/
theorem isGluing_product :
    IsGluing right left
        ((Diagram.cupCap 0 (by decide) : Diagram 3 3).comp (Diagram.cupCap 1 (by decide))) ∧
      ¬ IsGluing left right
        ((Diagram.cupCap 0 (by decide) : Diagram 3 3).comp (Diagram.cupCap 1 (by decide))) :=
  ⟨⟨by decide, by decide⟩, fun h => absurd h.1 (by decide)⟩

/-- A link and two defects have no gluing. -/
theorem not_isGluing (d : Diagram 2 2) :
    ¬ IsGluing ⟨![1, 0], by decide, by decide, by decide⟩ ⟨![0, 1], by decide, by decide, by decide⟩
      d := by
  revert d
  unfold IsGluing
  decide

/-- The mirror image of a gluing is the gluing in the other order. -/
theorem isGluing_flip (h : IsGluing x y d) : IsGluing y x d.flip :=
  ⟨h.2, by rw [Diagram.flip_flip]; exact h.1⟩

/-- A linked point of the upper half-diagram is joined to the other end of its link. -/
theorem apply_inr_of_ne (h : IsGluing x y d) {j : Fin n} (hj : x.pair j ≠ j) :
    d.1 (Sum.inr j) = Sum.inr (x.pair j) := by
  rw [← h.1] at hj ⊢
  rcases hd : d.1 (Sum.inr j) with i | j'
  · exact absurd (topHalf_of_inl hd) hj
  · exact congrArg Sum.inr (topHalf_of_inr hd).symm

/-- A defect of the upper half-diagram is joined to a defect of the lower one. -/
theorem exists_apply_inr_of_eq (h : IsGluing x y d) {j : Fin n} (hj : x.pair j = j) :
    ∃ i : Fin m, y.pair i = i ∧ d.1 (Sum.inr j) = Sum.inl i := by
  rw [← h.1] at hj
  rcases hd : d.1 (Sum.inr j) with i | j'
  · refine ⟨i, ?_, rfl⟩
    rw [← h.2]
    have hi : d.1 (Sum.inl i) = Sum.inr j := by rw [← hd, d.2.1]
    exact topHalf_of_inl (f := d.flip.1) (i := j) (congrArg Sum.swap hi)
  · exact absurd (hd.trans (congrArg Sum.inr ((topHalf_of_inr hd).symm.trans hj))) (d.2.2.1 _)

/-- A gluing joins the defects of the two half-diagrams in their order. -/
theorem exists_orderIso (h : IsGluing x y d) :
    ∃ φ : {j // x.pair j = j} ≃o {i // y.pair i = i}, ∀ j, d.1 (Sum.inr j.1) = Sum.inl (φ j).1 := by
  choose f hf using fun j : {j // x.pair j = j} => exists_apply_inr_of_eq h j.2
  have hmono : StrictMono fun j : {j // x.pair j = j} =>
      (⟨f j, (hf j).1⟩ : {i // y.pair i = i}) := by
    intro j j' hj
    have hne : f j ≠ f j' := fun e => ne_of_lt hj (Subtype.ext (Sum.inr_injective (α := Fin m)
      ((d.2.1 _).symm.trans ((congrArg d.1 ((hf j).2.trans ((congrArg Sum.inl e).trans
        (hf j').2.symm))).trans (d.2.1 _)))))
    refine (lt_or_gt_of_ne hne).resolve_right fun hlt =>
      d.2.2.2 (Sum.inl (f j')) (Sum.inl (f j)) hlt ?_ ?_
    · rw [← (hf j').2, d.2.1]
      exact lt_of_lt_of_le (f j).2 (Nat.le_add_right m _)
    · rw [← (hf j').2, ← (hf j).2, d.2.1, d.2.1]
      have h1 : (j.1 : ℕ) < j'.1 := hj
      have h2 := j'.1.2
      change m + (n - 1 - j'.1) < m + (n - 1 - j.1)
      omega
  refine ⟨hmono.orderIsoOfSurjective _ fun i => ?_, fun j => (hf j).2⟩
  obtain ⟨j, hj, hij⟩ := exists_apply_inr_of_eq (isGluing_flip h) i.2
  have hi : d.1 (Sum.inl i.1) = Sum.inr j := (Sum.swap_swap _).symm.trans (congrArg Sum.swap hij)
  have hd : d.1 (Sum.inr j) = Sum.inl i.1 := by rw [← hi, d.2.1]
  exact ⟨⟨j, hj⟩, Subtype.ext (Sum.inl_injective ((hf ⟨j, hj⟩).2.symm.trans hd))⟩

/-- Two gluings of the same half-diagrams agree at the top points. -/
theorem apply_inr_eq {m n : ℕ} {x : _root_.TemperleyLieb.HalfDiagram n}
    {y : _root_.TemperleyLieb.HalfDiagram m} {d d' : Diagram m n} (h : IsGluing x y d)
    (h' : IsGluing x y d') (j : Fin n) : d.1 (Sum.inr j) = d'.1 (Sum.inr j) := by
  by_cases hj : x.pair j = j
  · obtain ⟨φ, hφ⟩ := exists_orderIso h
    obtain ⟨φ', hφ'⟩ := exists_orderIso h'
    rw [hφ ⟨j, hj⟩, hφ' ⟨j, hj⟩, Subsingleton.elim φ φ']
  · rw [apply_inr_of_ne h hj, apply_inr_of_ne h' hj]

/-- **Two half-diagrams have at most one gluing.** -/
theorem eq_of_isGluing (h : IsGluing x y d) (h' : IsGluing x y d') : d = d' :=
  Subtype.ext (funext fun w => match w with
    | Sum.inl i => Sum.swap_leftInverse.injective
      (apply_inr_eq (isGluing_flip h) (isGluing_flip h') i)
    | Sum.inr j => apply_inr_eq h h' j)

/-- **Every diagram is a gluing**: cut between its edges it leaves two half-diagrams. -/
theorem exists_isGluing (d : Diagram m n) :
    ∃ (x : _root_.TemperleyLieb.HalfDiagram n) (y : _root_.TemperleyLieb.HalfDiagram m),
      IsGluing x y d := by
  have h : ∀ {m n : ℕ} (d : Diagram m n), ∃ x : _root_.TemperleyLieb.HalfDiagram n,
      d.top = x.pair := fun d =>
    ⟨⟨d.top, topHalf_topHalf d.isPairing,
      fun i j hij hj => ⟨(d.2.topHalf_between rfl hij hj).1, (d.2.topHalf_between rfl hij hj).2.1⟩,
      fun i j hij hj => (d.2.topHalf_between rfl hij hj).2.2⟩, rfl⟩
  obtain ⟨x, hx⟩ := h d
  obtain ⟨y, hy⟩ := h d.flip
  exact ⟨x, y, hx, hy⟩

/-- **Two half-diagrams have a gluing exactly when they have equally many defects.** -/
theorem exists_isGluing_iff : (∃ d, IsGluing x y d) ↔ x.defects.card = y.defects.card := by
  have hx : Fintype.card {j // x.pair j = j} = x.defects.card := Fintype.card_subtype _
  have hy : Fintype.card {i // y.pair i = i} = y.defects.card := Fintype.card_subtype _
  refine ⟨fun ⟨d, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨φ, -⟩ := exists_orderIso h
    rw [← hx, ← hy, Fintype.card_congr φ.toEquiv]
  · let φ : {j // x.pair j = j} ≃o {i // y.pair i = i} :=
      (Fintype.orderIsoFinOfCardEq _ (hx.trans h)).symm.trans (Fintype.orderIsoFinOfCardEq _ hy)
    let f : Fin m ⊕ Fin n → Fin m ⊕ Fin n := Sum.elim
      (fun i => if hi : y.pair i = i then Sum.inr (φ.symm ⟨i, hi⟩).1 else Sum.inl (y.pair i))
      (fun j => if hj : x.pair j = j then Sum.inl (φ ⟨j, hj⟩).1 else Sum.inr (x.pair j))
    have f1 : ∀ i (hi : y.pair i = i), f (Sum.inl i) = Sum.inr (φ.symm ⟨i, hi⟩).1 :=
      fun i hi => dif_pos hi
    have f2 : ∀ i, y.pair i ≠ i → f (Sum.inl i) = Sum.inl (y.pair i) := fun i hi => dif_neg hi
    have f3 : ∀ j (hj : x.pair j = j), f (Sum.inr j) = Sum.inl (φ ⟨j, hj⟩).1 :=
      fun j hj => dif_pos hj
    have f4 : ∀ j, x.pair j ≠ j → f (Sum.inr j) = Sum.inr (x.pair j) := fun j hj => dif_neg hj
    have p1 : ∀ i : Fin m, boundaryPos (Sum.inl i : Fin m ⊕ Fin n) = i := fun _ => rfl
    have p2 : ∀ j : Fin n, boundaryPos (Sum.inr j : Fin m ⊕ Fin n) = m + (n - 1 - j) := fun _ => rfl
    have hf : IsDiagram f := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (i | j)
        · by_cases hi : y.pair i = i
          · rw [f1 i hi, f3 _ (φ.symm ⟨i, hi⟩).2]
            exact congrArg (fun z => Sum.inl z.1) (φ.apply_symm_apply ⟨i, hi⟩)
          · rw [f2 i hi, f2 _ (by rw [y.pair_pair]; exact Ne.symm hi), y.pair_pair]
        · by_cases hj : x.pair j = j
          · rw [f3 j hj, f1 _ (φ ⟨j, hj⟩).2]
            exact congrArg (fun z => Sum.inr z.1) (φ.symm_apply_apply ⟨j, hj⟩)
          · rw [f4 j hj, f4 _ (by rw [x.pair_pair]; exact Ne.symm hj), x.pair_pair]
      · rintro (i | j) h
        · by_cases hi : y.pair i = i
          · rw [f1 i hi] at h
            exact Sum.inr_ne_inl h
          · rw [f2 i hi] at h
            exact hi (Sum.inl_injective h)
        · by_cases hj : x.pair j = j
          · rw [f3 j hj] at h
            exact Sum.inl_ne_inr h
          · rw [f4 j hj] at h
            exact hj (Sum.inr_injective h)
      · rintro (i | j) (i' | j') h1 h2 h3
        · by_cases hi : y.pair i = i
          · rw [f1 i hi] at h2 h3
            by_cases hi' : y.pair i' = i'
            · have hlt : (φ.symm ⟨i, hi⟩).1 < (φ.symm ⟨i', hi'⟩).1 := φ.symm.strictMono h1
              rw [f1 i' hi', p2, p2] at h3
              omega
            · rw [f2 i' hi', p1, p2] at h3
              omega
          · rw [f2 i hi, p1, p1] at h2
            rw [f2 i hi, f2 i' (y.defect_exposed i i' h1 h2), p1, p1] at h3
            exact absurd h3 (not_lt_of_gt (y.noncrossing i i' h1 h2).2)
        · by_cases hi : y.pair i = i
          · rw [f1 i hi, p2, p2] at h2
            rw [f1 i hi, p2] at h3
            by_cases hj' : x.pair j' = j'
            · rw [f3 j' hj', p1] at h3
              omega
            · rw [f4 j' hj', p2] at h3
              refine x.defect_exposed (x.pair j') (φ.symm ⟨i, hi⟩).1 (Fin.lt_def.2 (by omega)) ?_
                (φ.symm ⟨i, hi⟩).2
              rw [x.pair_pair]
              exact Fin.lt_def.2 (by omega)
          · rw [f2 i hi, p1, p2] at h2
            omega
        · rw [p1, p2] at h1
          omega
        · rw [p2, p2] at h1
          by_cases hj : x.pair j = j
          · rw [f3 j hj, p1, p2] at h2
            omega
          · rw [f4 j hj, p2, p2] at h2
            have h4 : x.pair j < j' := Fin.lt_def.2 (by omega)
            have h5 : j' < x.pair (x.pair j) := by
              rw [x.pair_pair]
              exact Fin.lt_def.2 (by omega)
            rw [f4 j hj, f4 j' (x.defect_exposed _ j' h4 h5), p2, p2] at h3
            have h6 := Fin.lt_def.1 (x.noncrossing _ j' h4 h5).1
            omega
    refine ⟨⟨f, hf⟩, funext fun j => ?_, funext fun i => ?_⟩
    · by_cases hj : x.pair j = j
      · exact (topHalf_of_inl (f3 j hj)).trans hj.symm
      · exact topHalf_of_inr (f4 j hj)
    · by_cases hi : y.pair i = i
      · exact (topHalf_of_inl (f := flipPartner f) (congrArg Sum.swap (f1 i hi))).trans hi.symm
      · exact topHalf_of_inr (f := flipPartner f) (congrArg Sum.swap (f2 i hi))

end Published2.TemperleyLiebGluingSanity
