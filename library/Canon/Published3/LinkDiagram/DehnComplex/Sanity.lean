/-
Tests for the Dehn complex of a link diagram.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Links3.Topology.SquareComplex
import Canon.Published3.LinkDiagram.DehnComplex

/-!
# Tests for the Dehn complex

* The square at a crossing has a corner for each of the four strands there; the corner joins the two
  regions beside the strand, at the lower vertex for the overcrossing strand.
* For a checkerboard colouring it is a VH-complex.
* For a prime alternating diagram it is nonpositively curved; for the square knot it is not.
-/

namespace Published3.LinkDiagram.DehnComplexSanity

open Diagram LinkPoly

variable {D : PD}

/-- The boundary of the square at a crossing passes the four strands there in turn: below the ends
of the overcrossing strand, at the lower vertex, and above those of the undercrossing strand, at the
upper vertex. -/
theorem ends_side_eq (D : PD) (c : D.Crossing) (i : ZMod 4) :
    (dehnComplex D).ends ((dehnComplex D).side c i).1 ((dehnComplex D).side c i).2 =
      !D.isOver (c, i) :=
  rfl

/-- The corners of the squares are the ends of the arcs at the crossings.  The corner at the end `d`
joins the edges of the two regions beside the arc, at the lower vertex if the strand passes over,
and at the upper vertex if it passes under. -/
theorem isLink_iff (D : PD) (c : D.Crossing) (i : ZMod 4) (a b : Region D × Bool) :
    (dehnComplex D).link.IsLink (c, i - 1) a b ↔
      s(a, b) = s((regionAt D (c, i), !D.isOver (c, i)),
        (regionAt D (D.edge (c, i)), !D.isOver (c, i))) := by
  have h1 : D.isOver (c, i) = !D.isOver (c, i - 1) := by
    rw [← D.isOver_rot, sub_add_cancel]
  have h2 : regionAt D (c, i + 1) = regionAt D (D.edge (c, i)) := by
    refine regionAt_eq_iff.2 (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
    rw [zpow_one, PD.nextCorner_edge]
    rfl
  show s(a, b) = s((regionAt D (c, i - 1 + 1), !!D.isOver (c, i - 1)),
    (regionAt D (c, i - 1 + 1 + 1), !D.isOver (c, i - 1 + 1))) ↔ _
  rw [sub_add_cancel, h1, Bool.not_not, h2]

/-- For a checkerboard colouring of the regions, black and white regions alternate around every
square. -/
theorem isVH (χ : D.Dart → Bool) (hχ : D.IsCheckerboardColouring χ) :
    (dehnComplex D).IsVH fun r => ∃ d, regionAt D d = r ∧ χ d = true := by
  have key : ∀ d, (∃ e, regionAt D e = regionAt D d ∧ χ e = true) ↔ χ d = true := by
    refine fun d => ⟨?_, fun h => ⟨d, rfl, h⟩⟩
    rintro ⟨e, he, h⟩
    rw [← h]
    exact CombinatorialMapB.eq_of_sameCycle hχ.1 (regionAt_eq_iff.1 he).symm
  refine SquareComplex.isVH_iff.2 fun c i => ?_
  show (∃ e, regionAt D e = regionAt D (c, i + 1) ∧ χ e = true) ↔
    ¬ ∃ e, regionAt D e = regionAt D (c, i + 1 + 1) ∧ χ e = true
  rw [key, key]
  have h : χ (c, i + 1 + 1) = !χ (c, i + 1) := D.checkerboard_rot hχ.1 hχ.2 (c, i + 1)
  rw [h]
  cases χ (c, i + 1) <;> simp

/-- The Dehn complex of a prime alternating diagram is nonpositively curved. -/
theorem isNonpositivelyCurved (hp : D.IsPrime) (ha : D.IsAlternating) :
    (dehnComplex D).IsNonpositivelyCurved := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  refine (isVH χ ⟨h1, h2⟩).isNonpositivelyCurved_iff.2 ?_
  have key : ∀ d e : D.Dart, s((regionAt D d, !D.isOver d), (regionAt D (D.edge d), !D.isOver d)) =
      s((regionAt D e, !D.isOver e), (regionAt D (D.edge e), !D.isOver e)) → d = e := by
    intro d e h
    simp only [Sym2.eq_iff, Prod.mk.injEq, regionAt_eq_iff] at h
    rcases h with ⟨⟨h3, -⟩, h4, -⟩ | ⟨⟨h3, h5⟩, h4, -⟩
    · exact (hp.2 d e h3 h4).symm
    · have := hp.2 d (D.edge e) h3 (by rwa [D.edge_edge])
      rw [← this, ha] at h5
      cases D.isOver e <;> simp at h5
  rintro ⟨c, i⟩ ⟨c', i'⟩ a b h h'
  rw [← add_sub_cancel_right i 1, isLink_iff] at h
  rw [← add_sub_cancel_right i' 1, isLink_iff] at h'
  have := key _ _ (h.symm.trans h')
  simpa [Prod.ext_iff] using this

/-- The standard diagram of the granny knot: two left-handed trefoils side by side. -/
def granny : PD :=
  HomflyExample.trefoilLeft.connectSum (⟨0, by decide⟩, 0) HomflyExample.trefoilLeft
    (⟨0, by decide⟩, 0)

/-- This diagram is alternating but not prime, and its Dehn complex is not nonpositively curved. -/
theorem not_isNonpositivelyCurved_granny :
    granny.IsAlternating ∧ ¬ (dehnComplex granny).IsNonpositivelyCurved := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := (isLink_iff granny ⟨0, by decide⟩ 0 _ _).2 rfl
  have h2 := h.1 _ _ _ _ h1 ((isLink_iff granny ⟨3, by decide⟩ 0 _ _).2 (by decide +kernel))
  exact absurd h2 (by decide)

end Published3.LinkDiagram.DehnComplexSanity
