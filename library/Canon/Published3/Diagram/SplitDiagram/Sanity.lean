/-
Tests of `Published3.SplitDiagram`: a diagram is split with the parts `X` and `Y` exactly when it is
the split union of `X` and `Y` up to relabelling; crossings, components and writhe add up; the
crossingless diagram of the unlink with two components is split into two circles, and the standard
diagram of the Hopf link is not split into two diagrams with crossings.
-/
import Canon.Published3.Diagram.SplitDiagram
import Canon.Published3.Diagram.SplitUnion.Sanity
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Homfly.Examples

namespace Published3.SplitDiagramSanity

open Diagram LinkPoly.HomflyExample

variable {U X Y : Σ D : PD, D.Orientation}

/-- A bijection of the darts of two codes that respects the cyclic order turns the four darts of a
crossing by one angle. -/
theorem apply_eq_of_rot {D D' : PD} (f : D.Dart ≃ D'.Dart) (h : ∀ d, D'.rot (f d) = f (D.rot d))
    (c : D.Crossing) (i : ZMod 4) : f (c, i) = ((f (c, 0)).1, i + (f (c, 0)).2) := by
  have key : ∀ n : ℕ, f (c, (n : ZMod 4)) = ((f (c, 0)).1, (n : ZMod 4) + (f (c, 0)).2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : f (c, (n : ZMod 4) + 1) = ((f (c, n)).1, (f (c, n)).2 + 1) := (h (c, n)).symm
      rw [Nat.cast_succ, h1, ih]
      exact Prod.ext rfl (add_right_comm _ _ _)
  simpa using key i.val

/-- A bijection of the darts of two codes that respects the cyclic order gives a bijection of the
crossings and a rotation of the labels at each of them. -/
theorem exists_crossing_of_rot {D D' : PD} (f : D.Dart ≃ D'.Dart)
    (h : ∀ d, D'.rot (f d) = f (D.rot d)) :
    ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
      ∀ d, f d = (e d.1, d.2 + r d.1) := by
  have h' : ∀ d, D.rot (f.symm d) = f.symm (D'.rot d) := fun d => by
    rw [← f.apply_eq_iff_eq, ← h, f.apply_symm_apply, f.apply_symm_apply]
  have key : ∀ {D D' : PD} (f : D.Dart ≃ D'.Dart) (_ : ∀ d, D'.rot (f d) = f (D.rot d)) c,
      (f.symm ((f (c, 0)).1, 0)).1 = c := fun {D D'} f h c => by
    have h1 := apply_eq_of_rot f h c (-(f (c, 0)).2)
    rw [neg_add_cancel] at h1
    rw [← h1, f.symm_apply_apply]
  exact ⟨⟨fun c => (f (c, 0)).1, fun c => (f.symm (c, 0)).1, key f h, key f.symm h'⟩,
    fun c => (f (c, 0)).2, fun d => apply_eq_of_rot f h d.1 d.2⟩

/-- **Characterisation.**  The diagram `U` is split with the parts `X` and `Y` if and only if it is
the split union of `X` and `Y` up to relabelling, with the directions of all strands and circles. -/
theorem nonempty_iff (U X Y : Σ D : PD, D.Orientation) :
    Nonempty (SplitDiagram U X Y) ↔
      (orientedSplitUnion X Y).1.IsoCarrying U.1 (orientedSplitUnion X Y).2.out U.2.out ∧
        ∃ e : Fin X.1.loops ⊕ Fin Y.1.loops ≃ Fin U.1.loops,
          ∀ k, U.2.loopDir (e k) = Sum.elim X.2.loopDir Y.2.loopDir k := by
  have V := SplitDiagram.union X Y
  constructor
  · rintro ⟨S⟩
    have hV : ∀ d, V.dart (V.dart.symm d) = d := V.dart.apply_symm_apply
    obtain ⟨e, r, hf⟩ := exists_crossing_of_rot (V.dart.symm.trans S.dart) fun d => by
      obtain ⟨x, rfl⟩ := V.dart.surjective d
      simp only [Equiv.trans_apply, V.rot_dart, Equiv.symm_apply_apply, S.rot_dart]
    have hl : (orientedSplitUnion X Y).1.loops = U.1.loops := by
      simpa using Fintype.card_congr (V.circle.symm.trans S.circle)
    refine ⟨⟨hl, e, r, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩, S.circle, S.loopDir_circle⟩
    · obtain ⟨x, hx⟩ := V.dart.surjective (c, i)
      rw [← hf (c, i), ← hf, ← hx]
      simp only [Equiv.trans_apply, V.edge_dart, Equiv.symm_apply_apply, S.edge_dart]
    · obtain ⟨x, hx⟩ := V.dart.surjective (c, i)
      rw [← hf (c, i), ← hx]
      simp only [Equiv.trans_apply, V.isOver_dart, Equiv.symm_apply_apply, S.isOver_dart]
    · obtain ⟨x, hx⟩ := V.dart.surjective (c, i)
      rw [← hf (c, i), ← hx]
      simp only [Equiv.trans_apply, V.out_dart, Equiv.symm_apply_apply, S.out_dart]
  · rintro ⟨⟨hl, e, r, he, ho, hd⟩, k, hk⟩
    have h : (orientedSplitUnion X Y).1.IsIsoVia U.1 e r := ⟨hl, he, ho⟩
    exact ⟨{
      dart := V.dart.trans h.dartEquiv
      circle := k
      rot_dart := fun d => by
        simp only [Equiv.trans_apply, h.rot_dartEquiv, V.rot_dart]
      edge_dart := fun d => by
        simp only [Equiv.trans_apply, h.edge_dartEquiv, V.edge_dart]
      isOver_dart := fun d => by
        simp only [Equiv.trans_apply, h.isOver_dartEquiv, V.isOver_dart]
      out_dart := fun d => (hd (V.dart d).1 (V.dart d).2).trans (V.out_dart d)
      loopDir_circle := hk }⟩

/-- The components of a split diagram are those of its parts, and its writhe is the sum of their
writhes. -/
theorem numComponentsB_eq_and_writhe_eq (S : SplitDiagram U X Y) :
    U.1.numComponentsB = X.1.numComponentsB + Y.1.numComponentsB ∧
      U.1.writhe U.2 = X.1.writhe X.2 + Y.1.writhe Y.2 := by
  obtain ⟨⟨hl, e, r, he, ho, hd⟩, -⟩ := (nonempty_iff U X Y).1 ⟨S⟩
  have h : (orientedSplitUnion X Y).1.IsIsoVia U.1 e r := ⟨hl, he, ho⟩
  have hout : (h.mapOrientation (orientedSplitUnion X Y).2).out = U.2.out := funext fun d => by
    obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
    exact (h.mapOrientation_out _ d).trans (hd d.1 d.2).symm
  refine ⟨h.numComponents_eq.symm.trans SplitUnionSanity.numComponents_splitUnion, ?_⟩
  rw [← SplitUnionSanity.writhe_orientedSplitUnion, ← h.writhe_mapOrientation]
  simp only [PD.writhe, PD.sign, hout]

/-- In the split union of `X` and `Y` the crossings and the circles of `X` come first and those of
`Y` follow; the ends at a crossing keep their labels. -/
theorem union_dart_and_circle (X Y : Σ D : PD, D.Orientation) :
    (∀ c i, (((SplitDiagram.union X Y).dart (.inl (c, i))).1 : ℕ) = c ∧
      ((SplitDiagram.union X Y).dart (.inl (c, i))).2 = i) ∧
    (∀ c i, (((SplitDiagram.union X Y).dart (.inr (c, i))).1 : ℕ) = X.1.numCrossings + c ∧
      ((SplitDiagram.union X Y).dart (.inr (c, i))).2 = i) ∧
    (∀ k, ((SplitDiagram.union X Y).circle (.inl k) : ℕ) = k) ∧
    ∀ k, ((SplitDiagram.union X Y).circle (.inr k) : ℕ) = X.1.loops + k :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- In the split union of two copies of a diagram the crossings of the first copy come first. -/
theorem union_self_dart (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) (i : ZMod 4) :
    (((SplitDiagram.union X X).dart (.inl (c, i))).1 : ℕ) = c :=
  ((union_dart_and_circle X X).1 c i).1

/-- Example.  Two circles beside each other are split into the two circles. -/
theorem nonempty_loops : Nonempty (SplitDiagram ⟨loops 2, loopsO 2⟩ ⟨loops 1, loopsO 1⟩
    ⟨loops 1, loopsO 1⟩) := by
  refine (nonempty_iff _ _ _).2 ⟨⟨rfl, Equiv.refl _, fun _ => 0, fun c => c.elim0,
    fun c => c.elim0, fun c => c.elim0⟩, finSumFinEquiv, ?_⟩
  rintro (k | k) <;> rfl

/-- Non-example.  The standard diagram of the Hopf link is not split into two diagrams with
crossings. -/
theorem isEmpty_hopf (X Y : Σ D : PD, D.Orientation) (o : hopf.Orientation)
    (hX : 0 < X.1.numCrossings) (hY : 0 < Y.1.numCrossings) :
    IsEmpty (SplitDiagram ⟨hopf, o⟩ X Y) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨⟨hl, e, r, he, ho, -⟩, -⟩ := (nonempty_iff _ X Y).1 ⟨S⟩
  exact SplitUnionSanity.not_iso_hopf X.1 Y.1 hX hY ⟨hl, e, r, he, ho⟩

end Published3.SplitDiagramSanity
