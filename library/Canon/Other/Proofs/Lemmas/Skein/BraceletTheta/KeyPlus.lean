import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.IsolatingState
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequalityPairing
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequalityStratum
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryPieces

/-!
# A degree below a flip of loops

Let a signing change no sign and let its negative strands, which are closed, contain every strand
parallel to one of them. Some signing has on each edge at most as many negative places and a degree
that pairs more with the exponent of the flip: it is negative along a stretch of one of the closed
strands between two turns at which all strands further out are negative.

So the pairing by which the key inequality bounds the degrees of a multicurve from above separates
the flip of loops from a smaller degree.

## Main results

* `Canon.TriangleGluing.IsSigning.exists_isSigning_sum_lt`
* `Canon.TriangleGluing.IsSigning.exists_isSigning_pairing_lt`
-/

noncomputable section

open Finset Matrix Function

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}
  {M : F × Fin 3 → ℕ → Prop}

open scoped Classical in
/-- The negative places of a side as spots. -/
theorem card_filter_isNegativeSpot [Fintype F] (M : F × Fin 3 → ℕ → Prop) (h : F × Fin 3) :
    ((univ : Finset (Spot c)).filter fun q => IsNegativeSpot M q ∧ q.1 = h).card =
      ((range (sideCount c h)).filter (M h)).card := by
  refine card_bij (fun q _ => sideCount c h - 1 - (q.2 : ℕ)) (fun q hq => ?_)
    (fun q hq q' hq' e => ?_) fun p hp => ?_
  · simp only [mem_filter, mem_univ, true_and, mem_range] at hq ⊢
    obtain ⟨hq, rfl⟩ := hq
    exact ⟨by have := q.2.2; simp only [sideCount]; omega, hq⟩
  · simp only [mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨-, rfl⟩ := hq
    refine Spot.ext hq'.2.symm ?_
    have := q.2.2
    have := q'.2.2
    have : c q'.1 + c (prevSide q'.1) = c q.1 + c (prevSide q.1) := by rw [hq'.2]
    simp only [sideCount] at e
    omega
  · simp only [mem_filter, mem_range] at hp
    have hlt : sideCount c h - 1 - p < c h + c (prevSide h) := by
      simp only [sideCount] at hp ⊢
      omega
    have e : sideCount c h - 1 - (sideCount c h - 1 - p) = p := by omega
    refine ⟨⟨h, ⟨sideCount c h - 1 - p, hlt⟩⟩, mem_filter.2 ⟨mem_univ _, ?_, rfl⟩, e⟩
    show M h (sideCount c h - 1 - (sideCount c h - 1 - p))
    rw [e]
    exact hp.2

namespace IsSigning

variable [Fintype E] [Fintype F] (hM : G.IsSigning c M) (hc : G.IsCornerData fun l => (c l : ℤ))
  (hu : ∀ l, ∀ j < c l, M l j → M (nextSide l) (sideCount c (nextSide l) - 1 - j))
  (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k)
  (hpar : ∀ p q : Spot c, IsNegativeSpot M q →
    (∀ i, ((strandStep hc)^[i] p).1 = ((strandStep hc)^[i] q).1) →
      IsNegativeSpot M p)
  (k : E → ℕ)
include hM hu hG hpar

open scoped Classical in
/-- **A state below a flip of loops.** If the negative strands of a signing that changes no sign
contain every strand parallel to one of them, some signing with at most as many negative places on
each edge pairs positively with the coordinates of the flipped exponent. -/
theorem exists_isSigning_sum_lt
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) (hk0 : k ≠ 0) :
    ∃ (S : F × Fin 3 → ℕ → Prop) (l : E → ℕ), G.IsSigning c S ∧
      (∀ h, l (G.side h.1 h.2) = ((range (sideCount c h)).filter (S h)).card) ∧
      (∀ e, l e ≤ k e) ∧
      0 < ∑ e, (G.edgeCoordinate (G.edgeSum fun i => (c i : ℤ)) e -
        2 * G.edgeCoordinate (G.edgeSum fun i => (negativeSegments c M i : ℤ)) e) * l e := by
  have hne : ∃ q : Spot c, IsNegativeSpot M q := by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hk0
    obtain ⟨h, rfl⟩ := G.exists_side_eq e
    rw [Pi.zero_apply, hk, ← card_filter_isNegativeSpot, ← Nat.pos_iff_ne_zero, card_pos] at he
    obtain ⟨q, hq⟩ := he
    exact ⟨q, (mem_filter.1 hq).2.1⟩
  obtain ⟨T, hT, hTout, hTpair⟩ := exists_isolatingState hc hG
    (fun q hq => (hM.isNegativeSpot_glueSpot hc q).2 hq)
    (fun q hq => (hM.isNegativeSpot_otherEnd hu q).2 hq)
    (fun q hq hb => hM.not_isNegativeSpot hb hq) hpar hne
  have hglue : ∀ q, glueSpot hc q ∈ T ↔ q ∈ T := fun q =>
    ⟨fun h => involutive_glueSpot hc q ▸ (hT _ h).2, fun h => (hT q h).2⟩
  obtain ⟨S, hS, hspot⟩ := exists_isSigning_of_glueSpot hc (· ∈ T) hglue
    (fun q hb h => hM.not_isNegativeSpot hb (hT q h).1) hTout
  let l : E → ℕ := fun e => ((range (sideCount c (G.exists_side_eq e).choose)).filter
    (S (G.exists_side_eq e).choose)).card
  have hl : ∀ h, l (G.side h.1 h.2) = ((range (sideCount c h)).filter (S h)).card := fun h =>
    hS.card_negative_eq_of_side_eq hc (G.exists_side_eq (G.side h.1 h.2)).choose_spec.symm
  have hlT : ∀ h, l (G.side h.1 h.2) = (T.filter fun q => q.1 = h).card := fun h => by
    rw [hl, ← card_filter_isNegativeSpot]
    refine congrArg card (Finset.ext fun q => ?_)
    simp [hspot]
  refine ⟨S, l, hS, hl, fun e => ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := G.exists_side_eq e
    rw [hlT, hk, ← card_filter_isNegativeSpot]
    exact card_le_card fun q hq => by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨(hT q hq.1).1, hq.2⟩
  -- the weights of the negative and of the other strands
  let f : Spot c → ℤ := fun q => if IsNegativeSpot M q then 1 else 0
  have hg : ∀ q, f (glueSpot hc q) = f q := fun q => by simp [f, hM.isNegativeSpot_glueSpot hc q]
  have ho : ∀ q, f (otherEnd c q) = f q := fun q => by simp [f, hM.isNegativeSpot_otherEnd hu q]
  have hneg := (hTpair f hg ho l hlT).2 (fun q => by simp only [f]; split_ifs <;> omega)
    fun q hq => by simp [f, hq]
  have hzero := (hTpair (fun q => 1 - f q) (fun q => by rw [hg]) (fun q => by rw [ho]) l hlT).1
    fun q hq => by simp [f, hq]
  have hw : weightCorner f = fun i => (negativeSegments c M i : ℤ) := funext fun i => by
    rw [weightCorner, negativeSegments, ← sum_boole, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [isNegativeSpot_strandEnd_true]
    exact ⟨hM.out_of_in i j j.2, hu i j j.2⟩
  have hadd : weightCorner f + weightCorner (fun q => 1 - f q) = fun i => (c i : ℤ) :=
    funext fun i => by simp [weightCorner]
  have hd := isCornerData_weightCorner hc hg ho
  have hd' := isCornerData_weightCorner hc (f := fun q => 1 - f q) (fun q => by rw [hg])
    fun q => by rw [ho]
  have hlin : ∀ e, G.edgeCoordinate (G.edgeSum fun i => (c i : ℤ)) e =
      G.edgeCoordinate (G.edgeSum (weightCorner f)) e +
        G.edgeCoordinate (G.edgeSum (weightCorner fun q => 1 - f q)) e := fun e => by
    have e₁ := G.two_mul_edgeCoordinate (isBalanced_edgeSum hd) e
    have e₂ := G.two_mul_edgeCoordinate (isBalanced_edgeSum hd') e
    have e₃ := G.two_mul_edgeCoordinate (isBalanced_edgeSum hc) e
    rw [show G.edgeSum (fun i => (c i : ℤ)) =
        G.edgeSum (weightCorner f) + G.edgeSum (weightCorner fun q => 1 - f q) by
      rw [← edgeSum_add, hadd]] at e₃ ⊢
    simp only [mulVec_add, Pi.add_apply] at e₃
    split_ifs at e₁ e₂ e₃ <;> omega
  simp only [hlin, ← hw, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  omega

open scoped Classical in
/-- **A degree below a flip of loops, in the seed.** In that case the degree of the flip has below
it the degree of a signing that pairs more with the exponent of the flip. -/
theorem exists_isSigning_pairing_lt
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card)
    (n : G.interiorEdges →₀ ℕ) (hn : ∀ j : G.interiorEdges, n j = k j) (hn0 : n ≠ 0) :
    ∃ (S : F × Fin 3 → ℕ → Prop) (l : E → ℕ) (κ : G.interiorEdges →₀ ℕ), G.IsSigning c S ∧
      (∀ h, l (G.side h.1 h.2) = ((range (sideCount c h)).filter (S h)).card) ∧
      (∀ j : G.interiorEdges, κ j = l j) ∧ κ ≤ n ∧
      QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n
          (G.edgeCoordinate (G.edgeSum fun i => (c i : ℤ)) +
            QuantumSeed.seriesExponent G.clusterExchangeMatrix n) <
        QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix κ
          (G.edgeCoordinate (G.edgeSum fun i => (c i : ℤ)) +
            QuantumSeed.seriesExponent G.clusterExchangeMatrix n) := by
  have hk0 : k ≠ 0 := fun h0 => hn0 (Finsupp.ext fun j => by simp [hn, h0])
  obtain ⟨S, l, hS, hl, hle, hlt⟩ := hM.exists_isSigning_sum_lt hc hu hG hpar k hk hk0
  let κ : G.interiorEdges →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => l j
  refine ⟨S, l, κ, hS, hl, fun _ => rfl, fun j => (hle j).trans (hn j).ge, ?_⟩
  have heq : QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n
      (G.edgeCoordinate (G.edgeSum fun i => (c i : ℤ))) = 0 :=
    (hM.isDominatedSigning.seriesPairing_edgeCoordinate_eq_zero_iff hc k hG hk n hn).2
      ⟨fun _ _ _ => Iff.rfl, hu⟩
  rw [QuantumSeed.seriesPairing_add_right, heq,
    QuantumSeed.seriesPairing_self _ _ (fun i j => by simp [orientationMatrix]),
    add_zero, seriesPairing_clusterExchangeMatrix hG]
  have hB : ∀ e, QuantumSeed.seriesExponent G.clusterExchangeMatrix n e =
      -2 * G.edgeCoordinate (G.edgeSum fun i => (negativeSegments c M i : ℤ)) e := fun e => by
    rw [← hM.clusterExchangeMatrix_mulVec_negative hc hu k hk e]
    simp only [QuantumSeed.seriesExponent, hn]
  refine mul_pos four_pos ?_
  change 0 < ∑ j : G.interiorEdges, _ * (l j : ℤ)
  rw [← hS.isDominatedSigning.sum_mul_negative l hl]
  convert hlt using 3 with e
  simp only [Pi.add_apply, hB]
  ring

end IsSigning

end Canon.TriangleGluing

end
