/-
Tests for necklace diagrams.
-/
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Export.ClosureLinking
import Canon.Lemmas.Knot.FramingRealisation
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Published3.Braid.NecklaceBraid.Sanity
import Canon.Published3.Knot.NecklaceDiagram

/-!
# Tests for necklace diagrams

* There is a necklace with any given framings, and its framings are determined.
* Neighbouring rings of the necklace of four rings have the linking numbers of their clasps, and
  the axis is unlinked from every ring.
* The necklace of two rings is a closure of the braid of the Borromean rings or its inverse.
-/

namespace Published3.FramedLink.NecklaceDiagramSanity

open Braid

variable {m : ℕ} {ε δ : ℤ} {a : Fin (2 * m + 1) → ℤ}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (2 * m + 1)}

/-- There is a necklace with any given framings. -/
theorem exists_isNecklaceDiagram (m : ℕ) (ε δ : ℤ) (a : Fin (2 * m + 1) → ℤ) :
    ∃ L, IsNecklaceDiagram m ε δ a L := by
  obtain ⟨x, hx⟩ := BraidGroup.mk_surjective (2 * m + 1) (necklaceBraid m ε δ)
  rw [← FreeGroup.mk_toWord (x := x)] at hx
  have hw : strandPerm x.toWord = 1 := by
    rw [strandPerm_eq_toPerm_inv, hx, PureBraidGroup.mem_iff.mp
      (NecklaceBraid.Sanity.necklaceBraid_mem m ε δ), inv_one]
  have hf := Export.existsUnique_sameCycle_of_eq_one hw Function.bijective_id
  obtain ⟨K, hK, -, ha⟩ := Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber
    (ClosedBraid.closedBraid x.toWord id hf) a
  exact ⟨K, ⟨x.toWord, hx, ClosedBraid.closedBraid x.toWord id hf,
    ClosedBraid.isClosedBraidFrom_closedBraid _ _ hf, hK ▸ .refl _⟩, ha⟩

/-- A necklace of two rings whose axis has self-linking number `1` and whose first ring has
self-linking number `2`. -/
theorem exists_framing_one_two : ∃ L, IsNecklaceDiagram 1 1 1 ![1, 2, 0] L ∧
    (L.component 0).IsSelfLinkingNumber 1 ∧ (L.component 1).IsSelfLinkingNumber 2 := by
  obtain ⟨L, h⟩ := exists_isNecklaceDiagram 1 1 1 ![1, 2, 0]
  exact ⟨L, h, h.2 0, h.2 1⟩

/-- A framed link with the framings of a necklace that is isotopic to it as a link is a necklace. -/
theorem isNecklaceDiagram_of_isotopicB (h : IsNecklaceDiagram m ε δ a L)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (2 * m + 1)}
    (hK : L.toLink.IsotopicB K.toLink) (ha : ∀ i, (K.component i).IsSelfLinkingNumber (a i)) :
    IsNecklaceDiagram m ε δ a K := by
  obtain ⟨⟨w, hw, L', hL', hiso⟩, -⟩ := h
  exact ⟨⟨w, hw, L', hL', hiso.trans hK⟩, ha⟩

/-- The framing integers of a necklace are determined. -/
theorem framing_unique {b : Fin (2 * m + 1) → ℤ} (h : IsNecklaceDiagram m ε δ a L)
    (h' : IsNecklaceDiagram m ε δ b L) : a = b :=
  funext fun i => Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique (h.2 i) (h'.2 i)

/-- The linking numbers of a necklace can be read off any word of the necklace braid. -/
theorem linkingNumber_eq (h : IsNecklaceDiagram m ε δ a L)
    {w : List (Fin (2 * m + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (2 * m + 1) (FreeGroup.mk w) = necklaceBraid m ε δ) {i j : Fin (2 * m + 1)}
    (hij : i ≠ j) : L.linkingNumber i j = ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w i) (ReshetikhinTuraev.Component.mk w j) := by
  obtain ⟨⟨w', hw', L', hL', hiso⟩, -⟩ := h
  rw [← Export.linkingMatrix_mk_congr (hw'.trans hw.symm) i j]
  exact (hiso.linkingNumber_eq i j).symm.trans
    (ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' hij)

/-- A word of the necklace of four rings. -/
theorem mk_necklaceWord : BraidGroup.mk 5 (FreeGroup.mk
    [(1, true), (1, true), (3, true), (3, true), (2, false), (2, false), (0, true), (0, true),
      (3, true), (2, true), (1, false), (1, false), (2, false), (3, false), (0, false),
      (0, false)]) = necklaceBraid 2 1 1 := by
  have h01 : PureBraidGroup.A (0 : Fin 5) 1 = BraidGroup.σ (0 : Fin (5 - 1)) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 5) 0
  have h12 : PureBraidGroup.A (1 : Fin 5) 2 = BraidGroup.σ (1 : Fin (5 - 1)) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 5) 1
  have h23 : PureBraidGroup.A (2 : Fin 5) 3 = BraidGroup.σ (2 : Fin (5 - 1)) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 5) 2
  have h34 : PureBraidGroup.A (3 : Fin 5) 4 = BraidGroup.σ (3 : Fin (5 - 1)) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 5) 3
  have h13 : PureBraidGroup.A (1 : Fin 5) 3 = _ :=
    PureBraidGroup.A_succ_right (n := 5) (s := 1) (t := 2) (by decide) (by decide)
  have h14 : PureBraidGroup.A (1 : Fin 5) 4 = _ :=
    PureBraidGroup.A_succ_right (n := 5) (s := 1) (t := 3) (by decide) (by decide)
  rw [NecklaceBraid.Sanity.necklaceBraid_two, h14, h13, h01, h12, h23, h34]
  simp only [BraidGroup.mk_mk_cons_true, BraidGroup.mk_mk_cons_false, BraidGroup.mk_mk_nil]
  change _ = _ * _ * _ * (_ * (BraidGroup.σ (3 : Fin (5 - 1)) * (BraidGroup.σ (2 : Fin (5 - 1)) *
    _ * (BraidGroup.σ (2 : Fin (5 - 1)))⁻¹) * (BraidGroup.σ (3 : Fin (5 - 1)))⁻¹) ^ (-1 : ℤ) * _)
  simp only [zpow_neg, zpow_one, sq]
  group

/-- In the necklace of four rings the neighbouring rings have the linking numbers `1`, `-1`, `1` and
`-1`, opposite rings are unlinked, and the axis is unlinked from every ring. -/
theorem linkingNumber_four {a : Fin 5 → ℤ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 5}
    (h : IsNecklaceDiagram 2 1 1 a L) :
    L.linkingNumber 1 2 = 1 ∧ L.linkingNumber 2 3 = -1 ∧ L.linkingNumber 3 4 = 1 ∧
      L.linkingNumber 1 4 = -1 ∧ L.linkingNumber 1 3 = 0 ∧ L.linkingNumber 2 4 = 0 ∧
      L.linkingNumber 0 1 = 0 ∧ L.linkingNumber 0 2 = 0 ∧ L.linkingNumber 0 3 = 0 ∧
      L.linkingNumber 0 4 = 0 := by
  have key {i j : Fin 5} (hij : i ≠ j) := linkingNumber_eq h mk_necklaceWord hij
  refine ⟨(key ?_).trans ?_, (key ?_).trans ?_, (key ?_).trans ?_, (key ?_).trans ?_,
    (key ?_).trans ?_, (key ?_).trans ?_, (key ?_).trans ?_, (key ?_).trans ?_, (key ?_).trans ?_,
    (key ?_).trans ?_⟩ <;> decide

/-- A necklace of two rings is the closure of the inverse of the braid of the Borromean rings. -/
theorem isClosure_borromean {a : Fin 3 → ℤ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 3}
    (h : IsNecklaceDiagram 1 1 1 a L) : IsClosure (brunnianBraid 1)⁻¹ L.toLink := by
  obtain ⟨⟨w, hw, L', hL', hiso⟩, -⟩ := h
  exact ⟨w, L', hw.trans NecklaceBraid.Sanity.necklaceBraid_borromean, ⟨_, hL'⟩, hiso⟩

end Published3.FramedLink.NecklaceDiagramSanity
