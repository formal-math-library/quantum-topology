import Canon.BarNatan.OrientedTangle.Sanity
import Canon.Published3.VirtualTangle.Oriented.Sanity
import Canon.Published3.VirtualTangle.Strand

/-!
# Tests for the strand and the kinks

* A diagram with two ends and neither crossings nor closed curves is a strand, directed upwards or
  downwards.
* The crossing of a kink has the sign prescribed, and the strand meets it first on the level
  prescribed.  The four kinks are different diagrams.
* The kinks are planar, and the first Reidemeister move removes each of them.
-/

namespace Published3.OrientedVirtualTangleDiagram.StrandSanity

open BarNatan

/-! ### The strand -/

/-- The strand joins the two ends, and it comes in at the lower one iff it is directed upwards. -/
theorem strand_ends (up : Bool) :
    (strand up).arcs.pair (Sum.inl 0) = Sum.inl 1 ∧ (strand up).start (Sum.inl 0) = up :=
  ⟨rfl, rfl⟩

/-- A diagram with two ends and without crossings and closed curves is a strand. -/
theorem exists_isIso_strand (D : OrientedVirtualTangleDiagram 2) (hc : D.numCrossings = 0)
    (hl : D.arcs.loops = 0) : ∃ up, IsIso D (strand up) := by
  obtain ⟨⟨n, A, o⟩, start, h1, h2⟩ := D
  obtain rfl : n = 0 := hc
  have hA : ∀ q, A.pair (Sum.inl q) = Sum.inl q.rev := fun q => by
    rcases h : A.pair (Sum.inl q) with r | x
    · refine congrArg Sum.inl ?_
      have hr : r ≠ q := fun h' => A.pair_ne (Sum.inl q) (by rw [h, h'])
      clear h
      revert q r
      decide
    · exact x.1.elim0
  refine ⟨start (Sum.inl 0), hl, Equiv.refl _, fun _ => 0, ?_, fun c => c.elim0, ?_⟩
  · rintro (q | x)
    · change Sum.inl q.rev = TangleDiagram.relabel _ _ (A.pair (Sum.inl q))
      rw [hA]
      rfl
    · exact x.1.elim0
  · rintro (q | x)
    · change ![start (Sum.inl 0), !start (Sum.inl 0)] q = start (Sum.inl q)
      have h := h1 (Sum.inl 0)
      rw [hA] at h
      revert q
      exact Fin.forall_fin_two.2 ⟨rfl, h.symm⟩
    · exact x.1.elim0

/-- The two directions of the strand are different diagrams. -/
theorem isIso_strand_iff : ∀ a b, IsIso (strand a) (strand b) ↔ a = b := by
  decide

/-- The strand is the one of the planar theory. -/
theorem ofPlanar_strand (up : Bool) :
    IsIso (Sanity.ofPlanar (OrientedTangleDiagram.strand up)) (strand up) := by
  revert up
  decide

/-! ### The kinks -/

/-- The sign of the crossing. -/
theorem sign_kink : ∀ p o c, sign (kink p o) c = if p = true then 1 else -1 := by
  decide

/-- The strand first arrives at a dart of the over strand iff it first passes over. -/
theorem first_pass_kink : ∀ (p o : Bool) (c : Fin (kink p o).numCrossings) (d : Fin 4),
    (kink p o).arcs.pair (Sum.inl 0) = Sum.inr ⟨c, d⟩ →
      ((kink p o).oddOver c = decide (d = 1 ∨ d = 3) ↔ o = true) := by
  decide

/-- The four kinks are different diagrams, and none of them is a strand without crossings. -/
theorem isIso_kink_iff :
    (∀ p o p' o', IsIso (kink p o) (kink p' o') ↔ p = p' ∧ o = o') ∧
      ∀ p o a, ¬ IsIso (kink p o) (strand a) := by
  decide

/-- The kinks can be drawn without virtual crossings. -/
theorem isDrawable_kink : ∀ p o, (kink p o).arcs.IsDrawable := by
  decide

/-- The first Reidemeister move, in a disk without virtual crossings, removes each of the four
kinks. -/
theorem exists_rMove_kink (p o : Bool) :
    ∃ T T' : OrientedTangleDiagram [true, false], OrientedTangleDiagram.RMove T T' ∧
      IsIso (Sanity.ofPlanar T) (kink p o) ∧ IsIso (Sanity.ofPlanar T') (strand true) := by
  by_cases h : p = o
  · subst h
    refine ⟨OrientedTangleDiagram.kink (!p) true, OrientedTangleDiagram.strand true, .r1 _ _, ?_,
      ofPlanar_strand true⟩
    revert p
    decide
  · refine ⟨OrientedTangleDiagramSanity.kinkLeft p, OrientedTangleDiagram.strand true,
      (OrientedTangleSanity.rMove_kinkLeft p).1, ?_, ofPlanar_strand true⟩
    revert p o
    decide

end Published3.OrientedVirtualTangleDiagram.StrandSanity
