/-
Tests of the regions of a link diagram.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Homfly.Examples
import Canon.LinkPoly.ConwayPotential
import Canon.Published3.LinkDiagram.Region

/-!
# Tests of the regions of a link diagram

* Their number is given by Euler's formula; the trefoil has five regions, three of them with two
  corners and two with three, the diagram of the unknot with one crossing has three regions, and the
  one without crossings has two.
* A crossing is an isthmus when two of its four corners lie in one region.
* A checkerboard colouring is a colouring of the regions in which the regions on the two sides of
  an arc differ; so these are always two regions.
* The faces in the state sum of the Conway potential function are these regions.
-/

namespace Published3.LinkDiagram.RegionSanity

open Diagram LinkPoly

variable {D : PD}

/-- The regions with corners are counted by `Diagram.PD.numFaces`, and each component without
crossings has two sides. -/
theorem card_region (D : PD) : Fintype.card (Region D) = D.numFaces + 2 * D.loops := by
  have h : Fintype.card (Quotient (regionSetoid D)) = D.numFaces := by
    rw [← Nat.card_eq_fintype_card]
    exact (Diagram.numCycles_eq_natCard D.nextCorner).symm
  change Fintype.card (Quotient (regionSetoid D) ⊕ Fin D.loops × Bool) = _
  rw [Fintype.card_sum, h, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Euler's formula: a diagram in one piece has two regions more than crossings. -/
theorem card_region_eq (D : PD) :
    Fintype.card (Region D) = D.numCrossings + 2 * (D.numPieces + D.loops) := by
  rw [card_region, D.numFaces_eq, mul_add, add_assoc]

/-- A circle without crossings has two regions, its inside and its outside. -/
theorem card_region_loops : Fintype.card (Region (HomflyExample.loops 1)) = 2 := by
  rw [card_region]
  decide

/-- The sides of the circles without crossings are different regions. -/
theorem loopSide_eq_iff {j k : Fin D.loops} {s t : Bool} :
    loopSide D j s = loopSide D k t ↔ j = k ∧ s = t :=
  Sum.inr_injective.eq_iff.trans Prod.mk_inj

/-- The standard diagram of the trefoil has five regions. -/
theorem card_region_trefoilLeft : Fintype.card (Region HomflyExample.trefoilLeft) = 5 := by
  rw [card_region]
  decide

/-- Each crossing of the trefoil has two corners in regions with two corners, which are named by
its over darts, and two in regions with three corners. -/
theorem card_corners_trefoilLeft (d : HomflyExample.trefoilLeft.Dart) :
    (Finset.univ.filter fun e => regionAt HomflyExample.trefoilLeft e =
      regionAt HomflyExample.trefoilLeft d).card =
        if HomflyExample.trefoilLeft.isOver d then 2 else 3 := by
  simp only [regionAt_eq_iff]
  revert d
  decide

/-- The diagram of the unknot with one crossing has three regions: two of the opposite corners lie
in one region, and the two others are the only corners of their regions. -/
theorem kinkPos_regionAt (i j : ZMod 4) :
    regionAt HomflyExample.kinkPos ((0 : Fin 1), i) =
        regionAt HomflyExample.kinkPos ((0 : Fin 1), j) ↔
      i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  rw [regionAt_eq_iff]
  revert i j
  decide

/-- A crossing is an isthmus when two of its corners lie in one region. -/
theorem isIsthmus_iff (c : D.Crossing) :
    D.IsIsthmus c ↔ ∃ i j, i ≠ j ∧ regionAt D (c, i) = regionAt D (c, j) := by
  simp only [regionAt_eq_iff, PD.IsIsthmus]

/-- A checkerboard colouring is a colouring of the regions in which the regions on the two sides
of an arc have different colours. -/
theorem isCheckerboardColouring_iff (χ : D.Dart → Bool) :
    D.IsCheckerboardColouring χ ↔ ∃ f : Region D → Bool, (∀ d, χ d = f (regionAt D d)) ∧
      ∀ d, f (regionAt D (D.edge d)) ≠ f (regionAt D d) := by
  constructor
  · intro h
    refine ⟨Sum.elim (Quotient.lift χ fun d e hde => CombinatorialMapB.eq_of_sameCycle h.1 hde)
      Prod.snd, fun d => rfl, fun d => ?_⟩
    change χ (D.edge d) ≠ χ d
    rw [h.2]
    cases χ d <;> decide
  · rintro ⟨f, hf, hne⟩
    refine ⟨fun d => ?_, fun d => ?_⟩
    · rw [hf, hf, regionAt_eq_iff.2]
      exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
    · have h := hne d
      rw [hf, hf]
      revert h
      cases f (regionAt D (D.edge d)) <;> cases f (regionAt D d) <;> decide

/-- The two sides of an arc lie in different regions. -/
theorem regionAt_edge_ne (d : D.Dart) : regionAt D (D.edge d) ≠ regionAt D d := fun h => by
  obtain ⟨χ, h1, h2⟩ := PD.IsPlanar.exists_checkerboard D.isPlanar
  obtain ⟨f, -, hf⟩ := (isCheckerboardColouring_iff χ).1 ⟨h1, h2⟩
  exact hf d (by rw [h])

/-- The faces met in the state sum of the Conway potential function are the regions. -/
theorem sameFace_iff (d e : D.Dart) : SameFace D d e ↔ regionAt D d = regionAt D e :=
  regionAt_eq_iff.symm

end Published3.LinkDiagram.RegionSanity
