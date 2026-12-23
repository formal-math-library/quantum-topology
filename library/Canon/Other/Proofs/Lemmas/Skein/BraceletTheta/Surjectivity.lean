import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Assembly
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.Colouring
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.Realisation
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning

/-!
# Every exponent is that of a lamination with boundary curves of either sign

An exponent is that of corner numbers plus integers on the boundary edges. The corner numbers are
realised together with one boundary curve on every boundary edge in one diagram without crossings.
Grouped by isotopy, its curves form a lamination in which these boundary curves carry the integers.

## Main results

* `Canon.MarkedSurface.exists_lamination_sum_colourExponent_eq`
-/

noncomputable section

open Finset

namespace Canon

open IdealTriangulation TriangleGluing MarkedSurface

namespace MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {B : ShiftBoxes S}

/-- Integers on the curves of a crossingless diagram, none of whose curves with a non-zero integer
are isotopic and which are negative on boundary curves only, give a lamination. -/
theorem CurveDiagram.IsCrossingless.exists_lamination_of_signs (hb : S.BoundaryMarked)
    {G : CurveDiagram S} (hG : G.IsCrossingless)
    {c : Fin G.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hc : ∀ i, B.HasNormalColour T (G.single i) (c i)) (z : Fin G.numCurves → ℤ)
    (hsep : ∀ i j, z i ≠ 0 → z j ≠ 0 → (G.single i).IsIsotopic (G.single j) → i = j)
    (hneg : ∀ i, z i < 0 → (G.single i).IsBoundaryCurve) :
    ∃ (X : IntegerLamination S) (A : Finset (Fin X.numCurves))
      (d : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ),
      (∀ i ∈ A, (X.single i).IsBoundaryCurve) ∧ (∀ i, B.HasNormalColour T (X.single i) (d i)) ∧
      ∑ i, ((if i ∈ A then -1 else 1) * (X.weight i : ℤ)) • colourExponent T (d i) =
        ∑ i, z i • colourExponent T (c i) := by
  classical
  set U : Finset (Fin G.numCurves) := univ.filter fun i => z i ≠ 0 with hU
  set g := U.orderEmbOfFin rfl
  have hg : ∀ k, z (g k) ≠ 0 := fun k => (mem_filter.1 (U.orderEmbOfFin_mem rfl k)).2
  let X : IntegerLamination S :=
    { G.select g g.injective with
      isIrreducible := ⟨hG.select g.injective,
        fun k => ((hc (g k)).isIrreducible hb).2 ⟨0, Nat.one_pos⟩⟩
      weight := fun k => (z (g k)).natAbs
      weight_pos := fun k => Int.natAbs_pos.2 (hg k)
      not_isotopic := fun k l h hi => h (g.injective (hsep _ _ (hg k) (hg l) hi)) }
  refine ⟨X, univ.filter fun k : Fin U.card => z (g k) < 0, fun k => c (g k),
    fun k hk => hneg _ (mem_filter.1 hk).2, fun k => hc (g k), ?_⟩
  calc _ = ∑ k : Fin U.card, z (g k) • colourExponent T (c (g k)) := by
        refine sum_congr rfl fun k _ => congrArg (· • _) ?_
        show _ * ((z (g k)).natAbs : ℤ) = z (g k)
        rcases lt_or_gt_of_ne (hg k) with h | h
        · rw [if_pos (by exact mem_filter.2 ⟨mem_univ _, h⟩)]
          omega
        · rw [if_neg (by exact fun hk => (mem_filter.1 hk).2.not_gt h)]
          omega
    _ = ∑ i ∈ U, z i • colourExponent T (c i) := by
        conv_rhs => rw [← map_orderEmbOfFin_univ U rfl, sum_map]
        rfl
    _ = _ := sum_subset (subset_univ _) fun i _ hi => by
        rw [show z i = 0 by simpa [hU] using hi, zero_smul]

/-- **Every exponent is that of a lamination** with negative integers allowed on boundary curves. -/
theorem exists_lamination_sum_colourExponent_eq (hb : S.BoundaryMarked) (B : ShiftBoxes S)
    (T : IdealTriangulation S) (r : Fin T.numEdges → ℤ) :
    ∃ (X : IntegerLamination S) (A : Finset (Fin X.numCurves))
      (c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ),
      (∀ i ∈ A, (X.single i).IsBoundaryCurve) ∧ (∀ i, B.HasNormalColour T (X.single i) (c i)) ∧
      ∑ i, ((if i ∈ A then -1 else 1) * (X.weight i : ℤ)) • colourExponent T (c i) = r := by
  classical
  have hG := T.not_transGen_nextCorner hb
  obtain ⟨a, k, ha, hk, hzero, hr⟩ := T.gluing.exists_corners_add_boundary hG r
  obtain ⟨G, c, A, hcl, hc, hsum, hedge⟩ := T.exists_realisation hb B ha
  have hb' : ∀ e : {e // k e ≠ 0}, (T.edge e).IsBoundary := fun e =>
    (T.gluing_isBoundaryEdge_iff _).1 (hk e e.2)
  choose p hpA hpb hpe using fun e : {e // k e ≠ 0} => hedge e (hb' e)
  -- a representative of each class of the other curves
  let cls : Fin G.numCurves → Finset (Fin G.numCurves) := fun i =>
    Aᶜ.filter fun j => (G.single j).IsIsotopic (G.single i)
  let f : Fin G.numCurves → Fin G.numCurves := fun i =>
    if h : (cls i).Nonempty then (cls i).min' h else i
  have hself : ∀ {i}, i ∈ Aᶜ → i ∈ cls i := fun {i} hi => mem_filter.2 ⟨hi, .refl _⟩
  have hf : ∀ {i}, i ∈ Aᶜ → f i ∈ cls i := fun {i} hi => by
    simp only [f]
    split_ifs with h
    exacts [min'_mem _ h, absurd ⟨i, hself hi⟩ h]
  have hf_eq : ∀ {i j}, (G.single i).IsIsotopic (G.single j) → i ∈ Aᶜ → j ∈ Aᶜ → f i = f j :=
    fun {i j} h hi hj => by
      have e : cls i = cls j := filter_congr fun l _ =>
        ⟨fun hl => hl.trans _ _ _ h, fun hl => hl.trans _ _ _ (h.symm _ _)⟩
      simp only [f]
      split_ifs with h₁ h₂ h₂
      exacts [by simp only [e], absurd ⟨j, hself hj⟩ h₂, absurd ⟨i, hself hi⟩ h₁,
        absurd ⟨i, hself hi⟩ h₁]
  have hfc : ∀ {i}, i ∈ Aᶜ → c (f i) = c i := fun {i} hi =>
    (hc (f i)).eq_of_isIsotopic (hc i) (mem_filter.1 (hf hi)).2
  let z : Fin G.numCurves → ℤ := fun i =>
    if i ∈ A then ∑ e ∈ univ.filter (fun e => p e = i), k e.1
    else ((Aᶜ.filter fun j => f j = i).card : ℤ)
  have hzA : ∀ {i}, i ∈ A → z i ≠ 0 → ∃ e, p e = i := fun {i} hi hz => by
    simp only [z, if_pos hi] at hz
    obtain ⟨e, he, -⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact ⟨e, (mem_filter.1 he).2⟩
  have hzC : ∀ {i}, i ∉ A → z i ≠ 0 → ∃ j ∈ Aᶜ, f j = i := fun {i} hi hz => by
    simp only [z, if_neg hi, ne_eq, Nat.cast_eq_zero, card_eq_zero] at hz
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hz
    exact ⟨j, mem_filter.1 hj⟩
  have hmixed : ∀ {i} e, i ∈ Aᶜ → ¬(G.single i).IsIsotopic (G.single (p e)) := fun {i} e hi h => by
    obtain ⟨l, hl, hal⟩ := hzero e (hk e e.2)
    have hle : c i l ≤ 0 := hal ▸ hsum ▸ by
      rw [Finset.sum_apply]
      exact single_le_sum (f := fun j => c j l) (fun _ _ => Nat.zero_le _) hi
    rw [(hc i).eq_of_isIsotopic (hc (p e)) h, Nat.le_zero] at hle
    refine hl (Nat.cast_eq_zero (R := ℤ).1 ?_)
    rw [← T.gluing.corner_edgeVector hG e.1 l, ← hpe e, corner_edgeSum (hc _).isCornerData l, hle]
    rfl
  refine Exists.imp (fun X => Exists.imp fun A' => Exists.imp fun d h => ⟨h.1, h.2.1, ?_⟩)
    (hcl.exists_lamination_of_signs hb hc z (fun i j hi hj h => ?_) fun i hi => ?_)
  · refine h.2.2.trans (sum_colourExponent_eq hb z (fun i => (hc i).isCornerData) ?_)
    rw [← hr, ← hsum, ← sum_add_sum_compl A, add_comm]
    congr 1
    · have hadd : (T.gluing.edgeSum fun l => ((∑ i ∈ Aᶜ, c i) l : ℤ)) =
          ∑ i ∈ Aᶜ, T.gluing.edgeSum fun l => (c i l : ℤ) := by
        funext e
        simp only [Finset.sum_apply, TriangleGluing.edgeSum, Nat.cast_sum, Finset.sum_add_distrib]
      rw [hadd, ← sum_fiberwise_of_maps_to (g := f) (t := Aᶜ)
        (f := fun i => T.gluing.edgeSum fun l => (c i l : ℤ))
        fun i hi => mem_of_mem_filter _ (hf hi)]
      refine sum_congr rfl fun i hi => ?_
      simp only [z, if_neg (mem_compl.1 hi), natCast_zsmul]
      refine .trans (sum_const _).symm (sum_congr rfl fun j hj => ?_)
      obtain ⟨hj', rfl⟩ := mem_filter.1 hj
      rw [hfc hj']
    · rw [← sum_filter_of_ne (p := fun e => k e ≠ 0) (f := fun e => k e • T.gluing.edgeVector e)
        fun e _ he h => he (by rw [h, zero_smul]),
        sum_subtype (p := fun e => k e ≠ 0) _ (fun e => by simp)]
      rw [← sum_fiberwise_of_maps_to (g := p) (t := A) fun e _ => hpA e]
      refine sum_congr rfl fun i hi => ?_
      simp only [z, if_pos hi, sum_smul]
      exact sum_congr rfl fun e he => by rw [← hpe e, (mem_filter.1 he).2]
  · by_cases hiA : i ∈ A
    · obtain ⟨e, rfl⟩ := hzA hiA hi
      by_cases hjA : j ∈ A
      · obtain ⟨e', rfl⟩ := hzA hjA hj
        refine congrArg p (Subtype.ext ((T.gluing.edgeVector_linearIndependent hG).injective ?_))
        rw [← hpe e, ← hpe e', (hc _).eq_of_isIsotopic (hc _) h]
      · exact absurd (h.symm _ _) (hmixed e (mem_compl.2 hjA))
    · by_cases hjA : j ∈ A
      · obtain ⟨e', rfl⟩ := hzA hjA hj
        exact absurd h (hmixed e' (mem_compl.2 hiA))
      · obtain ⟨i', hi', rfl⟩ := hzC hiA hi
        obtain ⟨j', hj', rfl⟩ := hzC hjA hj
        exact hf_eq (((mem_filter.1 (hf hi')).2.symm _ _).trans _ _ _
          (h.trans _ _ _ (mem_filter.1 (hf hj')).2)) hi' hj'
  · have hiA : i ∈ A := by_contra fun hA => by
      simp only [z, if_neg hA] at hi
      omega
    obtain ⟨e, rfl⟩ := hzA hiA hi.ne
    exact hpb e

end MarkedSurface

end Canon

end
