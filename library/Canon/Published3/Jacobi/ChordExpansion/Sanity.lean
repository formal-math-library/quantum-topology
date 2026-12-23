/-
Tests for the expansion of Jacobi diagrams into chord diagrams.
-/
import Canon.Published3.Jacobi.ChordExpansion
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.FurtherNotions.StuRelations

/-!
# Tests for the expansion of Jacobi diagrams into chord diagrams

* Every Jacobi diagram on a skeleton has an expansion, all terms of an expansion are chord diagrams,
  and the expansion of a diagram represents the same element of the space of Jacobi diagrams.
* The coefficients of the expansion of a chord diagram have the sum one, and those of every other
  diagram have the sum zero.
* Two expansions of a diagram on a circle are equal modulo the four-term relations.
* The tripod on a circle expands to the two chords side by side minus the two crossing chords; it
  does not expand to itself.
-/

noncomputable section

namespace Published3.Jacobi.ChordExpansionSanity

open _root_.Jacobi TangleDiagram Finsupp SmallDiagram

variable {S : Type} {circle : S → Bool} {D : TangleDiagram S} {x : TangleDiagram S →₀ ℤ}

/-- All terms of an expansion are chord diagrams. -/
theorem isEmpty_of_mem_support (h : IsChordExpansion circle D x) :
    ∀ E ∈ x.support, IsEmpty E.V := by
  classical
  induction h with
  | chord D h =>
    intro E hE
    rw [support_single _ one_ne_zero, Finset.mem_singleton] at hE
    exact hE ▸ h
  | equivalent _ _ ih => exact ih
  | stu _ _ _ _ ih ih' =>
    intro E hE
    rcases Finset.mem_union.mp (support_sub hE) with h | h
    exacts [ih E h, ih' E h]

/-- The expansion represents the same element as the diagram. -/
theorem of_eq_mk (h : IsChordExpansion circle D x) :
    TangleSpace.of ℤ (fun s => if circle s then SiteKind.circle else SiteKind.interval) D =
      TangleSpace.mk ℤ (fun s => if circle s then SiteKind.circle else SiteKind.interval) x := by
  induction h with
  | chord D h => rfl
  | equivalent h _ ih =>
    obtain ⟨f, g, r, hpair, hlegs⟩ := h
    exact (TangleSpace.of_eq_of_turnMap f g r hpair hlegs).trans ih
  | @stu D s _ _ _ _ _ _ hpq h _ _ ih ih' =>
    rw [map_sub, ← ih, ← ih', TangleSpace.of_stu D hpq (by cases circle s <;> simp) h]

/-- The sum of the coefficients of an expansion is one for a chord diagram, and zero for a diagram
with a trivalent vertex. -/
theorem sum_coeff (h : IsChordExpansion circle D x) :
    x.sum (fun _ c => c) = if Fintype.card D.V = 0 then 1 else 0 := by
  induction h with
  | chord D h => rw [sum_single_index rfl, if_pos (Fintype.card_eq_zero_iff.mpr h)]
  | equivalent h _ ih =>
    obtain ⟨f, -⟩ := h
    rw [ih, Fintype.card_congr f]
  | @stu D _ _ _ _ _ _ _ _ _ _ _ ih ih' =>
    have h' : Fintype.card (Option D.V) ≠ 0 := Fintype.card_ne_zero
    rw [sum_sub_index fun _ _ _ => rfl, ih, ih']
    exact (sub_self _).trans (if_neg h').symm

/-- A diagram in which the edge at the leg `p` ends at the vertex `v` has an expansion when the two
diagrams of the STU relation at `p` have one. -/
theorem exists_of_unfuse {p : D.L} {v : D.V} (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0))
    (ih : ∀ E : TangleDiagram S, Fintype.card E.V < Fintype.card D.V →
      ∃ x, IsChordExpansion circle E x) : ∃ x, IsChordExpansion circle D x := by
  have hc : Fintype.card {u : D.V // u ≠ v} < Fintype.card D.V :=
    Fintype.card_subtype_lt (x := v) (by simp)
  obtain ⟨s, hs⟩ := D.legs_cover p
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hs
  have hlegs : (D.unfuse p v h).legs s
      = l₁.flatMap (D.unfuseLegs p) ++ some p :: none :: l₂.flatMap (D.unfuseLegs p) := by
    change (D.legs s).flatMap (D.unfuseLegs p) = _
    rw [hl, List.flatMap_append, List.flatMap_cons]
    simp [unfuseLegs]
  obtain ⟨x, hx⟩ := ih (D.unfuse p v h) hc
  obtain ⟨y, hy⟩ := ih ((D.unfuse p v h).permLegs (Equiv.swap (some p) none)) hc
  exact ⟨x - y, .equivalent (FurtherNotions.Stu.equivalentAt_of_iso (unfuse_fuse_iso h))
    (.stu (Option.some_ne_none p) hlegs hx hy)⟩

/-- Every diagram has an expansion. -/
theorem exists_isChordExpansion (circle : S → Bool) (D : TangleDiagram S) :
    ∃ x, IsChordExpansion circle D x := by
  induction hn : Fintype.card D.V using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    subst hn
    rcases isEmpty_or_nonempty D.V with hD | ⟨⟨v⟩⟩
    · exact ⟨_, .chord D hD⟩
    obtain ⟨p, w, i, h⟩ := D.exists_leg_pair_inl v
    obtain ⟨l, hl⟩ := D.exists_turnPerm_eq fun _ => -i
    have hpair : ∀ z, (D.turn l).graph.pair (D.turnPerm l z) = D.turnPerm l (D.graph.pair z) :=
      Diagram.map_pair_apply (D.turnPerm l) D.graph
    have h0 : (D.turn l).graph.pair (Sum.inr p) = Sum.inl (w, 0) := by
      have h1 := hpair (Sum.inr p)
      rw [h, hl, hl] at h1
      exact h1.trans (congrArg (fun j => Sum.inl (w, j)) (add_neg_cancel i))
    obtain ⟨x, hx⟩ := exists_of_unfuse (D := D.turn l) (circle := circle) h0
      fun E hE => ih _ hE E rfl
    have he : D.Equivalent circle (D.turn l) := ⟨Equiv.refl _, Equiv.refl _, fun _ => -i,
      fun z => by have h1 := hpair z; rwa [hl, hl] at h1,
      fun s => SiteKind.SameLegs.of_eq _ (List.map_id _).symm⟩
    exact ⟨x, .equivalent (EquivalentAt.symm he) hx⟩

/-- Chord diagrams that are equal up to a renaming and a rotation of the circle have the same
expansions. -/
theorem isChordExpansion_of_iso {D E : TangleDiagram Unit} (hE : IsEmpty E.V)
    (h : Iso (fun _ => SiteKind.circle) E D) :
    IsChordExpansion (fun _ => true) D (single E 1) :=
  .equivalent (FurtherNotions.Stu.equivalentAt_of_iso h) (.chord E hE)

/-- The tripod on a circle expands to two chords side by side minus two crossing chords. -/
theorem isChordExpansion_tripod :
    IsChordExpansion (fun _ => true) tripod (single parallelChords 1 - single crossedChords 1) :=
  .equivalent (FurtherNotions.Stu.equivalentAt_of_iso TangleSpace.iso_fuse_nestedChords_tripod)
    (.stu (s := ()) (l₁ := []) (l₂ := ([2, 3] : List (Fin 4))) _ rfl
      (isChordExpansion_of_iso (inferInstanceAs (IsEmpty Empty))
        TangleSpace.iso_parallelChords_nestedChords)
      (.equivalent (EquivalentAt.symm (FurtherNotions.Stu.equivalentAt_of_iso
        TangleSpace.iso_permLegs_nestedChords_crossedChords))
          (.chord crossedChords (inferInstanceAs (IsEmpty Empty)))))

/-- The tripod does not expand to itself, as it is no chord diagram. -/
theorem not_isChordExpansion_tripod :
    ¬ IsChordExpansion (fun _ => true) tripod (single tripod 1) := fun h =>
  (isEmpty_of_mem_support h tripod (by simp)).false ()

/-- The coefficients of an expansion of the tripod have the sum zero. -/
theorem sum_coeff_tripod : ∀ x : TangleDiagram Unit →₀ ℤ,
    IsChordExpansion (fun _ => true) tripod x → x.sum (fun _ c => c) = 0 :=
  fun _ h => sum_coeff h

/-- On a circle the expansion represents the same closed diagram. -/
theorem of_eq_mk_circle {D : TangleDiagram Unit} {x : TangleDiagram Unit →₀ ℤ}
    (h : IsChordExpansion (fun _ => true) D x) :
    TangleSpace.of ℤ (fun _ => SiteKind.circle) D = ClosedSpace.mk ℤ x := by
  simpa using! of_eq_mk h

/-- Every expansion of the tripod represents the same closed diagram as the tripod. -/
theorem of_tripod_eq_mk : ∀ x : TangleDiagram Unit →₀ ℤ, IsChordExpansion (fun _ => true) tripod x →
    TangleSpace.of ℤ (fun _ => SiteKind.circle) tripod = ClosedSpace.mk ℤ x :=
  fun _ => of_eq_mk_circle

/-- Two expansions of a diagram on a circle are equal modulo the four-term relations: they come from
one element of the space of chord diagrams. -/
theorem existsUnique_chords {D : TangleDiagram Unit} {x y : TangleDiagram Unit →₀ ℤ}
    (hx : IsChordExpansion (fun _ => true) D x) (hy : IsChordExpansion (fun _ => true) D y) :
    ∃! c : ChordDiagram.Space ℤ 1, ofChordSpace ℤ c = ClosedSpace.mk ℤ x ∧
      ofChordSpace ℤ c = ClosedSpace.mk ℤ y := by
  obtain ⟨c, hc⟩ := (ofChordSpace_bijective ℤ).2 (ClosedSpace.mk ℤ x)
  have e := (of_eq_mk_circle hx).symm.trans (of_eq_mk_circle hy)
  exact ⟨c, ⟨hc, hc.trans e⟩, fun c' h => (ofChordSpace_bijective ℤ).1 (h.1.trans hc.symm)⟩

end Published3.Jacobi.ChordExpansionSanity

end
