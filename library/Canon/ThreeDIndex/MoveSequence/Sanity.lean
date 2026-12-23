/-
Tests of sequences of moves through 1-efficient triangulations.
-/
import Canon.ThreeDIndex.MoveSequence
import Canon.ThreeDIndex.CuspTriangulation.Sanity
import Canon.ThreeDIndex.NormalSurface.Sanity
import Canon.Lemmas.ThreeDIndex.MoveWitness
import Canon.Lemmas.ThreeDIndex.Relabelling

/-!
# Tests: sequences of moves

* The figure-eight triangulation is connected to the three tetrahedra that a 2–3 move makes from it
  on the same space, in both directions, and to the triangulations that renumber it evenly; a
  renumbering by odd permutations can be another triangulation.
* A triangulation that is not 1-efficient, or has no torus cusps, is connected to none, not to
  itself either.
* Among the 1-efficient triangulations with torus cusps connection is an equivalence relation, and
  each of the four moves connects.
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra.MoveSequenceSanity

open IdealExamples IndexExamples

/-- A renumbering is a relabelling. -/
theorem isRelabelling_relabel {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (e : Perm T.Tet) (σ : T.Tet → Perm (Fin 4)) (hσ : ∀ t, Perm.sign (σ t) = 1) :
    T.IsRelabelling (T.relabel e σ) := by
  refine ⟨e, σ, hσ, fun t a => ?_⟩
  have h : (T.relabel e σ).side.symm (e t, σ t a) = T.side.symm (t, a) := by
    show T.side.symm ((T.relabelVertex e σ).symm (T.relabelVertex e σ (t, a))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · unfold neighbourSide
    rw [h]
    rfl
  · unfold gluingPerm neighbourSide
    rw [h]
    obtain ⟨⟨f, b⟩, hx⟩ := T.side.surjective (t, a)
    obtain rfl : (T.side (f, b)).1 = t := congrArg Prod.fst hx
    obtain rfl : (T.side (f, b)).2 = a := congrArg Prod.snd hx
    cases b <;> simp [Equiv.symm_apply_apply, Perm.mul_def, Perm.inv_def, Equiv.trans_assoc]

/-! ### Triangulations of the figure-eight knot complement -/

/-- An even renumbering of the two tetrahedra and their vertices. -/
abbrev renumbered (t : Bool) : Perm (Fin 4) :=
  if t then swap 0 1 * swap 1 2 else swap 0 1 * swap 2 3

theorem isMoveConnected_figureEight_relabel (e : Perm Bool) (σ : Bool → Perm (Fin 4))
    (hσ : ∀ t, Perm.sign (σ t) = 1) : figureEight.IsMoveConnected (figureEight.relabel e σ) :=
  have h := CuspTriangulationSanity.isTorusCusped_figureEight
  have h' := NormalSurfaceSanity.isOneEfficient_figureEight
  ⟨⟨h, h'⟩, .single ⟨⟨h, h'⟩, ⟨h.relabel hσ, h.isOneEfficient_relabel h' hσ⟩,
    .inl (isRelabelling_relabel _ _ _ hσ)⟩⟩

/-- The figure-eight triangulation is connected to another triangulation of the same space. -/
theorem exists_ne_isMoveConnected_figureEight :
    ∃ T, figureEight.IsMoveConnected T ∧ T ≠ figureEight := by
  refine ⟨figureEight.relabel (swap false true) renumbered,
    isMoveConnected_figureEight_relabel _ _ (by decide), fun h => ?_⟩
  have h0 : ∃ f, figureEight.perm f = figureEightPerm 0 := ⟨(0 : Fin 4), rfl⟩
  revert h0
  rw [← h]
  decide

/-- Two and three tetrahedra on one space are connected by a 2–3 move and back by a 3–2 move. -/
theorem isMoveConnected_figureEightThree :
    figureEight.IsMoveConnected MoveWitness.figureEightThreeHere ∧
      MoveWitness.figureEightThreeHere.IsMoveConnected figureEight :=
  have h : figureEight.IsTorusCusped ∧ figureEight.IsOneEfficient :=
    ⟨MoveWitness.isTorusCusped_figureEight, MoveWitness.isOneEfficient_figureEight⟩
  have h' : MoveWitness.figureEightThreeHere.IsTorusCusped ∧
      MoveWitness.figureEightThreeHere.IsOneEfficient :=
    ⟨MoveWitness.isTorusCusped_three, MoveWitness.isOneEfficient_three⟩
  ⟨⟨h, .single ⟨h, h', .inr (.inl MoveWitness.nonempty_moveHere)⟩⟩,
    h', .single ⟨h', h, .inr (.inr (.inl MoveWitness.nonempty_moveHere))⟩⟩

/-- One tetrahedron glued to itself is not an even renumbering of its mirror image. -/
theorem not_isRelabelling_mirror :
    ¬foldedTetrahedron.IsRelabelling (foldedTetrahedron.relabel 1 fun _ => swap 0 1) := by
  unfold IsRelabelling neighbourSide gluingPerm
  decide +kernel

/-! ### What is connected to nothing -/

/-- The sequence begins and ends in 1-efficient triangulations with torus cusps. -/
theorem efficient_of_isMoveConnected {M : Type} [TopologicalSpace M] {T T' : GluedTetrahedra M}
    (h : T.IsMoveConnected T') :
    (T.IsTorusCusped ∧ T.IsOneEfficient) ∧ (T'.IsTorusCusped ∧ T'.IsOneEfficient) := by
  obtain ⟨h₀, h⟩ := h
  induction h with
  | refl => exact ⟨h₀, h₀⟩
  | tail _ h _ => exact ⟨h₀, h.2.1⟩

/-- The twisted double, which is not 1-efficient, is connected to none, not to itself either. -/
theorem not_isMoveConnected_twistedDouble :
    (∀ T, ¬twistedDouble.IsMoveConnected T) ∧ ¬twistedDouble.IsMoveConnected twistedDouble := by
  refine ⟨fun T h => ?_, fun h => ?_⟩ <;>
    exact absurd (efficient_of_isMoveConnected h).1.2
      NormalSurfaceSanity.not_isOneEfficient_twistedDouble

/-- The closed pseudomanifold of the same gluing. -/
abbrev closedFigureEight :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => False) where
  Tet := Bool
  Face := Fin 4
  side := figureEightSide
  perm := figureEightPerm
  perm_apex _ := rfl
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Without ideal vertices a triangulation is connected to none. -/
theorem not_isMoveConnected_closedFigureEight (T) : ¬closedFigureEight.IsMoveConnected T :=
  fun h => (efficient_of_isMoveConnected h).1.1.1.1 false 0

/-! ### Laws -/

/-- Each of the four moves connects, in either direction. -/
theorem isMoveConnected_of_move {M : Type} [TopologicalSpace M] {T T' : GluedTetrahedra M}
    (h : T.IsTorusCusped ∧ T.IsOneEfficient) (h' : T'.IsTorusCusped ∧ T'.IsOneEfficient)
    (m : Nonempty (TwoThreeMove T T') ∨ Nonempty (ZeroTwoMove T T')) :
    T.IsMoveConnected T' ∧ T'.IsMoveConnected T :=
  ⟨⟨h, .single ⟨h, h', m.elim (fun m => .inr (.inl m)) fun m => .inr (.inr (.inr (.inl m)))⟩⟩,
    h', .single ⟨h', h, m.elim (fun m => .inr (.inr (.inl m)))
      fun m => .inr (.inr (.inr (.inr m)))⟩⟩

/-- Relabelling is symmetric. -/
theorem isRelabelling_symm {M : Type} [TopologicalSpace M] {T T' : GluedTetrahedra M}
    (h : T.IsRelabelling T') : T'.IsRelabelling T := by
  obtain ⟨e, σ, hσ, h⟩ := h
  refine ⟨e.symm, fun t => (σ (e.symm t))⁻¹, fun t => by simp [hσ], fun t a => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective t
  obtain ⟨a, rfl⟩ := (σ t).surjective a
  simp [(h t a).1, (h t a).2, mul_assoc]

/-- A sequence of steps runs backwards too. -/
theorem steps_symm {M : Type} [TopologicalSpace M] {T T' : GluedTetrahedra M}
    (h : Relation.ReflTransGen IsMoveStep T T') : Relation.ReflTransGen IsMoveStep T' T := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine .head ⟨h.2.1, h.1, ?_⟩ ih
    rcases h.2.2 with h | h | h | h | h
    exacts [.inl (isRelabelling_symm h), .inr (.inr (.inl h)), .inr (.inl h),
      .inr (.inr (.inr (.inr h))), .inr (.inr (.inr (.inl h)))]

/-- Among the 1-efficient triangulations with torus cusps connection is an equivalence
relation. -/
theorem equivalence_isMoveConnected (M : Type) [TopologicalSpace M] :
    Equivalence fun T T' : {T : GluedTetrahedra M // T.IsTorusCusped ∧ T.IsOneEfficient} =>
      T.1.IsMoveConnected T'.1 :=
  ⟨fun T => ⟨T.2, .refl⟩, fun {_ T'} h => ⟨T'.2, steps_symm h.2⟩,
    fun h h' => ⟨h.1, h.2.trans h'.2⟩⟩

end TuraevViro.GluedTetrahedra.MoveSequenceSanity

end
