import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequality
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.Spots

/-!
# The equality stratum of the key inequality

A signing in which no segment changes its sign, as in the case of equality of the key inequality,
has the same sign along each strand. So its negative segments are the segments of some of the
closed strands: they form a colouring below the given one with no place on the boundary, whose
exponent counts the negative places, and flipping them moves the coordinates by minus twice those
of that colouring. Conversely each set of closed strands is the negative set of such a signing.

## Main definitions

* `Canon.TriangleGluing.negativeSegments`: the segments at a corner that go out negative.
* `Canon.TriangleGluing.IsNegativeSpot`: the negative places as spots.

## Main results

* `Canon.TriangleGluing.IsSigning.edgeSum_negativeSegments`
* `Canon.TriangleGluing.IsSigning.clusterExchangeMatrix_mulVec_negative`
* `Canon.TriangleGluing.IsSigning.isNegativeSpot_otherEnd`
* `Canon.TriangleGluing.exists_isSigning_of_glueSpot`
* `Canon.TriangleGluing.exists_isSigning_of_invariant`
-/

noncomputable section

open Finset Matrix

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}
  {M : F × Fin 3 → ℕ → Prop}

open scoped Classical in
/-- The number of segments at a corner that go out negative. -/
def negativeSegments (c : F × Fin 3 → ℕ) (M : F × Fin 3 → ℕ → Prop) (l : F × Fin 3) : ℕ :=
  ((range (c l)).filter (M l)).card

/-- A spot is negative in a signing, whose places are counted from the other end of the side. -/
def IsNegativeSpot (M : F × Fin 3 → ℕ → Prop) (q : Spot c) : Prop :=
  M q.1 (sideCount c q.1 - 1 - q.2)

/-- The spot where a segment goes out is negative with its place. -/
theorem isNegativeSpot_strandEnd_false (p : Strand c) :
    IsNegativeSpot M (strandEnd c (p, false)) ↔ M p.1 p.2 := by
  obtain ⟨l, j⟩ := p
  have := j.2
  simp only [IsNegativeSpot, strandEnd, cond_false, sideCount]
  rw [show c l + c (prevSide l) - 1 - (c l + c (prevSide l) - 1 - (j : ℕ)) = j by omega]

/-- The spot where a segment comes in is negative with its place. -/
theorem isNegativeSpot_strandEnd_true (p : Strand c) :
    IsNegativeSpot M (strandEnd c (p, true)) ↔
      M (nextSide p.1) (sideCount c (nextSide p.1) - 1 - p.2) := Iff.rfl

namespace IsSigning

variable (hM : G.IsSigning c M) (hc : G.IsCornerData fun l => (c l : ℤ))
  (hu : ∀ l, ∀ j < c l, M l j → M (nextSide l) (sideCount c (nextSide l) - 1 - j))
include hM

/-- A spot on the boundary is positive. -/
theorem not_isNegativeSpot {q : Spot c} (hq : G.IsBoundarySide q.1) : ¬IsNegativeSpot M q :=
  hM.boundary _ hq _ (by have := q.2.2; simp only [sideCount]; omega)

include hc in
/-- Glued spots have one sign. -/
theorem isNegativeSpot_glueSpot (q : Spot c) :
    IsNegativeSpot M (glueSpot hc q) ↔ IsNegativeSpot M q := by
  by_cases h : G.glueSide q.1 = q.1
  · rw [glueSpot, if_pos h]
  have hglue := hM.glue q.1 _ (G.nextCorner_prevSide (side_glueSide q.1) h)
  rw [nextSide_prevSide] at hglue
  have := q.2.2
  have hrow := card_spot_glueSide hc q.1
  rw [IsNegativeSpot, IsNegativeSpot, glueSpot_val hc h, glueSpot_fst,
    hglue (sideCount c q.1 - 1 - q.2) (by simp only [sideCount]; omega)]
  simp only [sideCount, hrow]
  rw [show c q.1 + c (prevSide q.1) - 1 - (c q.1 + c (prevSide q.1) - (q.2 + 1)) = q.2 by omega,
    show c q.1 + c (prevSide q.1) - 1 - (c q.1 + c (prevSide q.1) - 1 - q.2) = q.2 by omega]

include hu

/-- In the case of equality both ends of a segment have one sign. -/
theorem isNegativeSpot_otherEnd (q : Spot c) :
    IsNegativeSpot M (otherEnd c q) ↔ IsNegativeSpot M q := by
  obtain ⟨⟨⟨l, j⟩, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd]
  cases b <;> simp only [Bool.not_false, Bool.not_true, isNegativeSpot_strandEnd_false,
    isNegativeSpot_strandEnd_true]
  · exact ⟨hM.out_of_in l j j.2, hu l j j.2⟩
  · exact ⟨hu l j j.2, hM.out_of_in l j j.2⟩

open scoped Classical in
/-- In the case of equality the negative places of a side are those of its negative segments. -/
theorem card_negative_eq_negativeSegments (h : F × Fin 3) :
    ((range (sideCount c h)).filter (M h)).card = sideCount (negativeSegments c M) h := by
  rw [card_negative]
  show _ = negativeSegments c M h + negativeSegments c M (prevSide h)
  rw [negativeSegments, negativeSegments]
  congr 2
  refine filter_congr fun j hj => ?_
  have hj := mem_range.1 hj
  have h₁ := hM.out_of_in (prevSide h) j hj
  have h₂ := hu (prevSide h) j hj
  rw [nextSide_prevSide] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The negative segments keep away from the boundary. -/
theorem sideCount_negativeSegments_eq_zero {h : F × Fin 3} (hh : G.IsBoundarySide h) :
    sideCount (negativeSegments c M) h = 0 := by
  classical
  rw [← hM.card_negative_eq_negativeSegments hu, card_eq_zero, filter_eq_empty_iff]
  exact fun p hp => hM.boundary h hh p (mem_range.1 hp)

include hc

/-- The negative segments form a colouring. -/
theorem isCornerData_negativeSegments :
    G.IsCornerData fun l => (negativeSegments c M l : ℤ) := fun a b e => by
  classical
  have := hM.card_negative_eq_of_side_eq hc e
  rw [hM.card_negative_eq_negativeSegments hu, hM.card_negative_eq_negativeSegments hu] at this
  simp only [sideCount] at this ⊢
  omega

variable (k : E → ℕ)

open scoped Classical in
/-- In the case of equality the negative places on the edges are the exponent of the negative
segments. -/
theorem edgeSum_negativeSegments
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) (e : E) :
    G.edgeSum (fun l => (negativeSegments c M l : ℤ)) e = k e := by
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  rw [edgeSum_side (hM.isCornerData_negativeSegments hc hu), hk,
    hM.card_negative_eq_negativeSegments hu, sideCount]
  push_cast
  rfl

open scoped Classical in
/-- **A flip of closed strands.** In the case of equality the exchange matrix takes the degree to
minus twice the coordinates of the negative segments. -/
theorem clusterExchangeMatrix_mulVec_negative [Fintype E] [Fintype F]
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) (e : E) :
    (G.clusterExchangeMatrix *ᵥ fun j => (k j : ℤ)) e =
      -2 * G.edgeCoordinate (G.edgeSum fun l => (negativeSegments c M l : ℤ)) e := by
  have hx := hM.edgeSum_negativeSegments hc hu k hk
  have hzero : ∀ i, G.IsBoundaryEdge i → (k i : ℤ) = 0 := fun i hi => by
    obtain ⟨h, rfl⟩ := G.exists_side_eq i
    rw [hk, hM.card_negative_eq_negativeSegments hu,
      hM.sideCount_negativeSegments_eq_zero hu hi, Nat.cast_zero]
  rw [neg_mul, G.two_mul_edgeCoordinate
    (isBalanced_edgeSum (hM.isCornerData_negativeSegments hc hu)), funext hx]
  rw [show (if G.IsBoundaryEdge e then (k e : ℤ) else 0) = 0 by
    split_ifs with he <;> simp [*], add_zero]
  simp only [mulVec, dotProduct, clusterExchangeMatrix, neg_mul, sum_neg_distrib]
  rw [sum_coe_sort G.interiorEdges fun i => G.skewAdjacency e i * (k i : ℤ),
    sum_subset (subset_univ G.interiorEdges) fun i _ hi => ?_]
  rw [hzero i ((G.ncard_incidences i).resolve_right fun h2 => hi (by
    simp only [interiorEdges, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsInteriorEdge]
    exact h2)), mul_zero]

end IsSigning

/-- **Spots as negative places.** A set of spots invariant across edges, off the boundary and with
the far end of each strand whose near end it has, is the negative set of a signing. -/
theorem exists_isSigning_of_glueSpot [Finite F] (hc : G.IsCornerData fun l => (c l : ℤ))
    (P : Spot c → Prop) (hglue : ∀ q, P (glueSpot hc q) ↔ P q)
    (hb : ∀ q, G.IsBoundarySide q.1 → ¬P q)
    (hout : ∀ p, P (strandEnd c (p, true)) → P (strandEnd c (p, false))) :
    ∃ M : F × Fin 3 → ℕ → Prop, G.IsSigning c M ∧ ∀ q, IsNegativeSpot M q ↔ P q := by
  let M : F × Fin 3 → ℕ → Prop := fun h p => ∃ hp : p < sideCount c h,
    P ⟨h, ⟨sideCount c h - 1 - p, by simp only [sideCount] at hp ⊢; omega⟩⟩
  have hspot : ∀ q : Spot c, IsNegativeSpot M q ↔ P q := fun q => by
    have := q.2.2
    have hq : (⟨q.1, ⟨sideCount c q.1 - 1 - (sideCount c q.1 - 1 - q.2),
        by simp only [sideCount]; omega⟩⟩ : Spot c) = q := Spot.ext rfl (by
      simp only [sideCount]; omega)
    refine ⟨fun ⟨_, h⟩ => hq ▸ h, fun h => ⟨by simp only [sideCount]; omega, ?_⟩⟩
    rwa [hq]
  refine ⟨M, ⟨fun a d had p hp => ?_, fun h hh p _ hMp => hb _ hh hMp.2, fun l j hj h => ?_⟩,
    hspot⟩
  swap
  · exact (isNegativeSpot_strandEnd_false ⟨l, ⟨j, hj⟩⟩).1
      ((hspot _).2 (hout _ ((hspot _).1 ((isNegativeSpot_strandEnd_true ⟨l, ⟨j, hj⟩⟩).2 h))))
  have hside : G.glueSide a = nextSide d := glueSide_eq_of_side_eq had.2 had.1
  have hne : G.glueSide a ≠ a := fun e => had.2 (hside.symm.trans e)
  have hrow := card_spot_glueSide hc a
  rw [hside] at hrow
  let q : Spot c :=
    ⟨a, ⟨sideCount c a - 1 - p, by simp only [sideCount] at hp ⊢; omega⟩⟩
  have hq : (glueSpot hc q).2 = p := by
    rw [glueSpot_val hc hne]
    show c a + c (prevSide a) - (sideCount c a - 1 - p + 1) = p
    simp only [sideCount] at hp ⊢
    omega
  have h₁ : M a p ↔ IsNegativeSpot M q := by
    simp only [IsNegativeSpot, q]
    rw [show sideCount c a - 1 - (sideCount c a - 1 - p) = p by omega]
  rw [h₁, hspot, ← hglue, ← hspot, IsNegativeSpot, hq, glueSpot_fst, hside,
    show sideCount c (nextSide d) = sideCount c a by simp only [sideCount, hrow]]

/-- **Closed strands as negative sets.** A set of spots invariant under going along strands and
across edges, off the boundary, is the negative set of a signing that changes no sign. -/
theorem exists_isSigning_of_invariant [Finite F] (hc : G.IsCornerData fun l => (c l : ℤ))
    (P : Spot c → Prop) (hother : ∀ q, P (otherEnd c q) ↔ P q)
    (hglue : ∀ q, P (glueSpot hc q) ↔ P q) (hb : ∀ q, G.IsBoundarySide q.1 → ¬P q) :
    ∃ M : F × Fin 3 → ℕ → Prop, G.IsSigning c M ∧
      (∀ l, ∀ j < c l, M l j → M (nextSide l) (sideCount c (nextSide l) - 1 - j)) ∧
      ∀ q, IsNegativeSpot M q ↔ P q := by
  have hends : ∀ p, P (strandEnd c (p, false)) ↔ P (strandEnd c (p, true)) := fun p => by
    rw [← hother, otherEnd_strandEnd]
    rfl
  obtain ⟨M, hM, hspot⟩ := exists_isSigning_of_glueSpot hc P hglue hb fun p => (hends p).2
  refine ⟨M, hM, fun l j hj h => ?_, hspot⟩
  exact (isNegativeSpot_strandEnd_true ⟨l, ⟨j, hj⟩⟩).1
    ((hspot _).2 ((hends _).1 ((hspot _).1 ((isNegativeSpot_strandEnd_false ⟨l, ⟨j, hj⟩⟩).2 h))))

end Canon.TriangleGluing
