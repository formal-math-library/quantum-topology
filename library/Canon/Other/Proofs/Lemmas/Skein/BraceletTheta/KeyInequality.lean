import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryStates
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors

/-!
# The key inequality for signings

Pair the coordinates of the exponent of a coloured gluing with the numbers of negative places of
a signing on the edges. The result is never positive, and it vanishes exactly when no segment
changes its sign, so that every strand has one sign.

The proof weighs each place by its position, measured from the middle of its side. The two sides
of an edge weigh a negative place oppositely, so these weights add up to nothing; what remains is
a positive weight for each segment that goes out negative without having come in so.

The same holds when only a dominating choice of negative places, with as many on each side and
at higher positions, has no segment coming in negative and going out positive.

## Main definitions

* `Canon.TriangleGluing.IsDominatedSigning`

## Main results

* `Canon.TriangleGluing.two_mul_sum_edgeCoordinate_mul_add`
* `Canon.TriangleGluing.IsDominatedSigning.sum_edgeCoordinate_mul_negative_nonpos`
* `Canon.TriangleGluing.IsDominatedSigning.eq_of_sum_eq_zero`
* `Canon.TriangleGluing.IsSigning.card_negative_eq_of_side_eq`
-/

noncomputable section

open Finset

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}
  {M M' : F × Fin 3 → ℕ → Prop}

open scoped Classical in
/-- Twice the pairing of the coordinates with the numbers of negative places, with their centred
positions added, gives a weight for each segment, by the signs with which it goes in and out. -/
theorem two_mul_sum_edgeCoordinate_mul_add [Fintype F] [Fintype E]
    (hc : G.IsCornerData fun k => (c k : ℤ)) (k : E → ℕ)
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card)
    (hk0 : ∀ h, G.IsBoundarySide h → k (G.side h.1 h.2) = 0) :
    (2 * ∑ e, G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) e * k e) +
        ∑ h : F × Fin 3, ∑ q ∈ range (sideCount c h),
          (if M h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) =
      ∑ l : F × Fin 3, ∑ j ∈ range (c l), (2 * ((c l : ℤ) - j) - 1) *
        ((if M (nextSide l) (sideCount c (nextSide l) - 1 - j) then 1 else 0) -
          if M l j then 1 else 0) := by
  set x := G.edgeSum fun l => (c l : ℤ) with hx
  have hbal : G.IsBalanced x := isBalanced_edgeSum hc
  -- the coordinates seen from the sides
  have h1 : 2 * ∑ e, G.edgeCoordinate x e * k e = ∑ h : F × Fin 3,
      ((c (prevSide h) : ℤ) - c h) * ((range (sideCount c h)).filter (M h)).card := by
    rw [mul_sum, ← sum_fiberwise univ (fun h : F × Fin 3 => G.side h.1 h.2)
      (fun h => ((c (prevSide h) : ℤ) - c h) * ((range (sideCount c h)).filter (M h)).card)]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, G.two_mul_edgeCoordinate hbal, add_mul]
    have hzero : ((if G.IsBoundaryEdge e then x e else 0) * (k e : ℤ)) = 0 := by
      split_ifs with hb
      · obtain ⟨a, rfl⟩ := G.exists_side_eq e
        rw [hk0 a hb]
        simp
      · simp
    rw [hzero, add_zero, G.skewAdjacency_mulVec hbal, sum_mul]
    refine sum_congr rfl fun h hh => ?_
    rw [hx, corner_edgeSum hc, corner_edgeSum hc, ← hk h, (mem_filter.1 hh).2]
  -- add the centred weights, split each side at the vertex of its corner
  have h2 : ∀ h : F × Fin 3,
      (((c (prevSide h) : ℤ) - c h) * ((range (sideCount c h)).filter (M h)).card +
        ∑ q ∈ range (sideCount c h), if M h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) =
      (∑ j ∈ range (c (prevSide h)), (2 * ((c (prevSide h) : ℤ) - j) - 1) *
          (if M h (sideCount c h - 1 - j) then 1 else 0)) -
        ∑ j ∈ range (c h), (2 * ((c h : ℤ) - j) - 1) * (if M h j then 1 else 0) := fun h => by
    rw [show (((range (sideCount c h)).filter (M h)).card : ℤ) =
      ∑ q ∈ range (sideCount c h), if M h q then (1 : ℤ) else 0 by rw [sum_boole],
      mul_sum, ← sum_add_distrib]
    unfold sideCount
    rw [sum_range_add, ← sum_range_reflect (n := c (prevSide h)), eq_sub_iff_add_eq,
      add_right_comm, ← sum_add_distrib, sum_eq_zero, zero_add]
    swap
    · intro j hj
      split_ifs <;> push_cast <;> ring
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show c h + (c (prevSide h) - 1 - j) = c h + c (prevSide h) - 1 - j by omega]
    split_ifs <;> push_cast <;> omega
  let r : Equiv.Perm (F × Fin 3) := ⟨nextSide, prevSide, prevSide_nextSide, nextSide_prevSide⟩
  have h3 := sum_congr (s₁ := (univ : Finset (F × Fin 3))) rfl fun h _ => h2 h
  rw [sum_add_distrib, sum_sub_distrib] at h3
  rw [h1, h3]
  simp only [mul_sub, sum_sub_distrib]
  refine congrArg₂ _ ?_ rfl
  rw [← Equiv.sum_comp r]
  exact sum_congr rfl fun l _ => by simp only [r, Equiv.coe_fn_mk, prevSide_nextSide]

open scoped Classical in
/-- The negative places `M` agree across edges and are absent on the boundary; the places `M'`
have as many on each side, in higher positions unless they are the same, and no segment comes in
negative and goes out positive in `M'`. -/
structure IsDominatedSigning (G : TriangleGluing E F) (c : F × Fin 3 → ℕ)
    (M M' : F × Fin 3 → ℕ → Prop) : Prop where
  glue : ∀ k d, G.NextCorner k d → ∀ p < sideCount c k,
    (M k p ↔ M (nextSide d) (sideCount c k - 1 - p))
  boundary : ∀ h, G.IsBoundarySide h → ∀ p < sideCount c h, ¬M h p
  out_of_in : ∀ k, ∀ j < c k, M' (nextSide k) (sideCount c (nextSide k) - 1 - j) → M' k j
  card_eq : ∀ h, ((range (sideCount c h)).filter (M' h)).card =
    ((range (sideCount c h)).filter (M h)).card
  sum_le : ∀ h, ∑ q ∈ (range (sideCount c h)).filter (M h), q ≤
    ∑ q ∈ (range (sideCount c h)).filter (M' h), q
  eq_of_sum_eq : ∀ h, ∑ q ∈ (range (sideCount c h)).filter (M h), q =
    ∑ q ∈ (range (sideCount c h)).filter (M' h), q → ∀ q < sideCount c h, (M h q ↔ M' h q)

/-- A signing dominates itself. -/
theorem IsSigning.isDominatedSigning (hM : G.IsSigning c M) : G.IsDominatedSigning c M M where
  glue := hM.glue
  boundary := hM.boundary
  out_of_in := hM.out_of_in
  card_eq _ := rfl
  sum_le _ := le_rfl
  eq_of_sum_eq _ _ _ _ := Iff.rfl

namespace IsDominatedSigning

variable (hM : G.IsDominatedSigning c M M') (hc : G.IsCornerData fun k => (c k : ℤ))
include hM hc

open scoped Classical in
/-- A weight that depends only on the place, summed over the negative places of a side, may be
summed over the places seen from the other side of the edge. -/
theorem sum_negative_eq_of_side_eq {a b : F × Fin 3} (he : G.side a.1 a.2 = G.side b.1 b.2)
    (hne : a ≠ b) (f : ℕ → ℤ) :
    (∑ q ∈ range (sideCount c b), if M b q then f q else 0) =
      ∑ q ∈ range (sideCount c a), if M a q then f (sideCount c a - 1 - q) else 0 := by
  have hT : sideCount c b = sideCount c a := by
    have := hc b a he.symm
    simp only [sideCount] at this ⊢
    omega
  have hglue := hM.glue a _ (G.nextCorner_prevSide he.symm hne.symm)
  rw [nextSide_prevSide] at hglue
  rw [hT, ← sum_range_reflect (fun q => if M b q then f q else 0)]
  exact sum_congr rfl fun q hq => if_congr (hglue q (mem_range.1 hq)).symm rfl rfl

open scoped Classical in
/-- The two sides of an edge have equally many negative places. -/
theorem card_negative_eq_of_side_eq {a b : F × Fin 3} (he : G.side a.1 a.2 = G.side b.1 b.2) :
    ((range (sideCount c b)).filter (M b)).card = ((range (sideCount c a)).filter (M a)).card := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  have := hM.sum_negative_eq_of_side_eq hc he hne fun _ => 1
  simpa [sum_boole] using this

variable [Fintype F]

open scoped Classical in
/-- The negative places, each weighed by its position from the middle of its side, weigh
nothing. -/
theorem sum_centred_negative [Fintype E] :
    ∑ h : F × Fin 3, ∑ q ∈ range (sideCount c h),
      (if M h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) = 0 := by
  rw [← sum_fiberwise univ (fun h : F × Fin 3 => G.side h.1 h.2)]
  refine sum_eq_zero fun e _ => ?_
  obtain ⟨a, rfl⟩ := G.exists_side_eq e
  by_cases hb : ∃ b, b ≠ a ∧ G.side b.1 b.2 = G.side a.1 a.2
  · obtain ⟨b, hba, hb⟩ := hb
    have hS : univ.filter (fun h => G.side h.1 h.2 = G.side a.1 a.2) = {a, b} :=
      Finset.ext fun h => by
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun hh => or_iff_not_imp_left.2 fun hha => G.eq_of_side_eq hh hb hha hba, ?_⟩
        rintro (rfl | rfl)
        exacts [rfl, hb]
    rw [hS, sum_pair hba.symm, hM.sum_negative_eq_of_side_eq hc hb.symm hba.symm,
      ← sum_add_distrib]
    refine sum_eq_zero fun q hq => ?_
    have hT : sideCount c b = sideCount c a := by
      have := hc b a hb
      simp only [sideCount] at this ⊢
      omega
    have := mem_range.1 hq
    rw [hT]
    split_ifs <;> omega
  · push Not at hb
    have hbd : G.IsBoundarySide a := Set.ncard_eq_one.2
      ⟨a, Set.ext fun h => ⟨fun hh => by_contra fun hne => hb h hne hh, fun hh => by rw [hh]; rfl⟩⟩
    refine sum_eq_zero fun h hh => ?_
    obtain rfl : h = a := by_contra fun hne => hb h hne (mem_filter.1 hh).2
    exact sum_eq_zero fun q hq => if_neg (hM.boundary h hbd q (mem_range.1 hq))

variable [Fintype E] (k : E → ℕ)

open scoped Classical in
omit hc [Fintype E] [Fintype F] in
/-- There are no negative places on a boundary edge. -/
theorem negative_eq_zero (hk : ∀ h, k (G.side h.1 h.2) =
    ((range (sideCount c h)).filter (M h)).card) (h : F × Fin 3) (hb : G.IsBoundarySide h) :
    k (G.side h.1 h.2) = 0 := by
  rw [hk h, filter_eq_empty_iff.2 fun q hq => hM.boundary h hb q (mem_range.1 hq), card_empty]

open scoped Classical in
omit hc [Fintype E] [Fintype F] in
/-- The weight of a segment is not positive, and vanishes exactly when the segment keeps its
sign. -/
theorem segment_weight {l : F × Fin 3} {j : ℕ} (hj : j < c l) :
    (2 * ((c l : ℤ) - j) - 1) *
        ((if M' (nextSide l) (sideCount c (nextSide l) - 1 - j) then 1 else 0) -
          if M' l j then 1 else 0) ≤ 0 ∧
      ((2 * ((c l : ℤ) - j) - 1) *
          ((if M' (nextSide l) (sideCount c (nextSide l) - 1 - j) then 1 else 0) -
            if M' l j then 1 else 0) = 0 ↔
        (M' l j → M' (nextSide l) (sideCount c (nextSide l) - 1 - j))) := by
  have hpos : (0 : ℤ) < 2 * ((c l : ℤ) - j) - 1 := by omega
  have := hM.out_of_in l j hj
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le ?_, ?_⟩
  · split_ifs <;> simp_all
  · rw [mul_eq_zero, or_iff_right hpos.ne']
    split_ifs <;> simp_all

open scoped Classical in
omit hc [Fintype E] [Fintype F] in
/-- The centred weight of the dominating places exceeds that of the negative ones by twice the
difference of their positions. -/
theorem centred_sub (h : F × Fin 3) :
    (∑ q ∈ range (sideCount c h), if M' h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) -
        ∑ q ∈ range (sideCount c h), (if M h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) =
      2 * ((∑ q ∈ (range (sideCount c h)).filter (M' h), (q : ℤ)) -
        ∑ q ∈ (range (sideCount c h)).filter (M h), (q : ℤ)) := by
  simp only [← sum_filter, sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, hM.card_eq h]
  ring

open scoped Classical in
/-- **Key inequality for dominated signings.** The coordinates of the exponent pair nonpositively
with the numbers of negative places, and vanish against them only if the places agree with the
dominating ones and no segment changes sign. -/
theorem sum_edgeCoordinate_mul_negative_nonpos_and
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) :
    ∑ e, G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) e * k e ≤ 0 ∧
      (∑ e, G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) e * k e = 0 ↔
        (∀ h, ∀ q < sideCount c h, (M h q ↔ M' h q)) ∧
          ∀ l, ∀ j < c l, M' l j → M' (nextSide l) (sideCount c (nextSide l) - 1 - j)) := by
  have hid := two_mul_sum_edgeCoordinate_mul_add (M := M') hc k
    (fun h => (hk h).trans (hM.card_eq h).symm) (hM.negative_eq_zero k hk)
  have hD : ∑ h : F × Fin 3, ∑ q ∈ range (sideCount c h),
      (if M' h q then 2 * (q : ℤ) + 1 - sideCount c h else 0) =
      ∑ h : F × Fin 3, 2 * ((∑ q ∈ (range (sideCount c h)).filter (M' h), (q : ℤ)) -
        ∑ q ∈ (range (sideCount c h)).filter (M h), (q : ℤ)) := by
    rw [← sum_congr rfl fun h _ => hM.centred_sub h, sum_sub_distrib, hM.sum_centred_negative hc,
      sub_zero]
  have hle : ∀ h : F × Fin 3, 0 ≤ 2 * ((∑ q ∈ (range (sideCount c h)).filter (M' h), (q : ℤ)) -
      ∑ q ∈ (range (sideCount c h)).filter (M h), (q : ℤ)) := fun h => by
    have := (Int.ofNat_le.2 (hM.sum_le h))
    push_cast at this
    omega
  have hD0 := sum_nonneg (s := (univ : Finset (F × Fin 3))) fun h _ => hle h
  have hW : ∀ l : F × Fin 3, ∀ j ∈ range (c l), (2 * ((c l : ℤ) - j) - 1) *
      ((if M' (nextSide l) (sideCount c (nextSide l) - 1 - j) then 1 else 0) -
        if M' l j then 1 else 0) ≤ 0 := fun l j hj => (hM.segment_weight (mem_range.1 hj)).1
  have hW0 := sum_nonpos (s := (univ : Finset (F × Fin 3))) fun l _ => sum_nonpos (hW l)
  rw [hD] at hid
  refine ⟨by omega, ⟨fun h0 => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · have hd := (sum_eq_zero_iff_of_nonneg fun h _ => hle h).1 (le_antisymm (by omega) hD0)
    have hw := (sum_eq_zero_iff_of_nonpos fun l _ => sum_nonpos (hW l)).1
      (le_antisymm hW0 (by omega))
    refine ⟨fun h => hM.eq_of_sum_eq h ?_, fun l j hj => ?_⟩
    · have := hd h (mem_univ _)
      refine Int.ofNat_inj.1 ?_
      push_cast
      omega
    · exact (hM.segment_weight hj).2.1
        ((sum_eq_zero_iff_of_nonpos (hW l)).1 (hw l (mem_univ _)) j (mem_range.2 hj))
  · have hd : ∑ h : F × Fin 3, 2 * ((∑ q ∈ (range (sideCount c h)).filter (M' h), (q : ℤ)) -
        ∑ q ∈ (range (sideCount c h)).filter (M h), (q : ℤ)) = 0 := sum_eq_zero fun h _ => by
      rw [filter_congr fun q hq => h1 h q (mem_range.1 hq), sub_self, mul_zero]
    have hw := sum_eq_zero (s := (univ : Finset (F × Fin 3))) fun l _ => sum_eq_zero fun j hj =>
      (hM.segment_weight (mem_range.1 hj)).2.2 (h2 l j (mem_range.1 hj))
    rw [hd, hw] at hid
    omega

open scoped Classical in
/-- **Key inequality.** The coordinates of the exponent pair nonpositively with the negative
places of a dominated signing. -/
theorem sum_edgeCoordinate_mul_negative_nonpos
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) :
    ∑ e, G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) e * k e ≤ 0 :=
  (hM.sum_edgeCoordinate_mul_negative_nonpos_and hc k hk).1

open scoped Classical in
/-- Where the pairing vanishes, the negative places are the dominating ones and no segment
changes sign. -/
theorem eq_of_sum_eq_zero
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card)
    (h0 : ∑ e, G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ)) e * k e = 0) :
    (∀ h, ∀ q < sideCount c h, (M h q ↔ M' h q)) ∧ G.IsSigning c M ∧
      ∀ l, ∀ j < c l, M l j → M (nextSide l) (sideCount c (nextSide l) - 1 - j) := by
  obtain ⟨hMM, hconst⟩ := (hM.sum_edgeCoordinate_mul_negative_nonpos_and hc k hk).2.1 h0
  have hout : ∀ l, ∀ j < c l, j < sideCount c l ∧
      sideCount c (nextSide l) - 1 - j < sideCount c (nextSide l) := fun l j hj => by
    rw [sideCount, sideCount_nextSide]
    omega
  refine ⟨hMM, ⟨hM.glue, hM.boundary, fun l j hj h => ?_⟩, fun l j hj h => ?_⟩
  · exact (hMM _ _ (hout l j hj).1).2 (hM.out_of_in l j hj ((hMM _ _ (hout l j hj).2).1 h))
  · exact (hMM _ _ (hout l j hj).2).2 (hconst l j hj ((hMM _ _ (hout l j hj).1).1 h))

end IsDominatedSigning

namespace IsSigning

variable (hM : G.IsSigning c M) (hc : G.IsCornerData fun k => (c k : ℤ))
include hM hc

open scoped Classical in
/-- The two sides of an edge have equally many negative places. -/
theorem card_negative_eq_of_side_eq {a b : F × Fin 3} (he : G.side a.1 a.2 = G.side b.1 b.2) :
    ((range (sideCount c b)).filter (M b)).card = ((range (sideCount c a)).filter (M a)).card :=
  hM.isDominatedSigning.card_negative_eq_of_side_eq hc he

end IsSigning

end Canon.TriangleGluing
