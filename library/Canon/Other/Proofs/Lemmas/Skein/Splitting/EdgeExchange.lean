import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.StateSum
import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairExchange
import Canon.Other.Proofs.Lemmas.Skein.Splitting.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlideIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleRemoval

/-!
# Exchanging the heights of two strands next to an edge

In the stated skein algebra of an oriented surface, two strands in a slot whose heights at the edge
are in the wrong order are `A⁻¹` times the strands in the right order with the same sign at each
height plus `A` times the value of the cap with these signs times the strands turned back, `A = u²`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {u : Rˣ}

/-- The values of small arcs with all four pairs of signs, the higher first. -/
lemma StatedSkeinAlgebra.mk_capExtension_capValue {a b : ℤˣ} {β α : StatedTangle F}
    (h : IsCapExtension o a b β α) :
    mk o u α = (BigonSkeinAlgebra.capValue u a b : R) • mk o u β := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · simp [BigonSkeinAlgebra.capValue, mk_capExtension_self h]
  · simpa [BigonSkeinAlgebra.capValue] using mk_capExtension h
  · simpa [BigonSkeinAlgebra.capValue] using mk_capExtension_reversed (u := u) h
  · simp [BigonSkeinAlgebra.capValue, mk_capExtension_self h]

namespace Splitting

open Bigon (StripCurve coordSet graphCurve risingChords edgeChords turnedArc turnedArcs roundCapArcs
  IsGraphPair)
open StatedSkeinAlgebra (mk mk_congr mk_kauffman mk_capExtension_capValue)
open BigonSkeinAlgebra (capValue)

variable {bl bt : ℝ} {O : Outlet o} {α : StatedTangle F}

omit [T2Space F] in
/-- Near the far side two strands at their final positions with their final heights are final. -/
lemma eventually_graph {f g : Fin 2 → ℝ → ℝ} (h : IsGraphPair bl bt f g)
    (hg : ∀ i, ∀ t, 7 / 8 ≤ t → g i t = ![bl, bt] i) (i : Fin 2) :
    (graphCurve (f i) (g i)).coord =ᶠ[𝓝[Icc 0 1] 1]
      fun t => (t, ![-(1 / 4), 1 / 4] i, ![bl, bt] i) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin] with t h1 h2
  obtain ⟨e0, e1⟩ := h.position t ⟨lt_trans (by norm_num) h1, h2.2⟩
  simp only [StripCurve.coord, graphCurve, id_eq, hg i t (le_of_lt h1)]
  fin_cases i
  exacts [by simp [e0], by simp [e1]]

omit [T2Space F] in
/-- Two pairs of strands at the same final places are replacements of each other. -/
lemma isMove_graph (hne : bl ≠ bt) {f g f' g' : Fin 2 → ℝ → ℝ} (h : IsGraphPair bl bt f g)
    (h' : IsGraphPair bl bt f' g') (hg : ∀ i, ∀ t, 7 / 8 ≤ t → g i t = ![bl, bt] i)
    (hg' : ∀ i, ∀ t, 7 / 8 ≤ t → g' i t = ![bl, bt] i) :
    IsMove (fun i : Fin 0 => i.elim0) (fun i => graphCurve (f i) (g i))
      (fun i : Fin 0 => i.elim0) fun i => graphCurve (f' i) (g' i) := by
  refine ⟨.of_isPairPart (h.isPairPart hne), .of_isPairPart (h'.isPairPart hne),
    fun _ _ => rfl, fun i b hx => ?_⟩
  cases b
  · simp [graphCurve, endTime] at hx
  · exact (eventually_graph h' hg' i).trans (eventually_graph h hg i).symm

/-- At the end the profile that is late has reached its value. -/
lemma lateRamp_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : Bigon.lateRamp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Chords have their final heights at the end. -/
lemma pairChordHeight_of_ge {a b t : ℝ} (h : 7 / 8 ≤ t) : Bigon.pairChordHeight a b t = b := by
  rw [Bigon.pairChordHeight, lateRamp_of_ge h]; ring

/-- The crossed strands have their final heights at the end. -/
lemma crossingHeight_of_ge {t : ℝ} (h : 7 / 8 ≤ t) (i : Fin 2) :
    Bigon.crossingHeight bl bt i t = ![bl, bt] i := by
  have hp := Bigon.crossParam_gt (show 3 / 4 < t by linarith)
  have hy := Bigon.crossY_of_two_le (show 2 ≤ Bigon.crossParam t by linarith)
  fin_cases i <;> simp [Bigon.crossingHeight, Bigon.pairHeight, lateRamp_of_ge h,
    Bigon.bend_crossParam (show 3 / 4 < t by linarith), hy, Bigon.rightHeight] <;> ring

/-- The smoothed strands have their final heights at the end. -/
lemma splitHeight_of_ge {t : ℝ} (h : 7 / 8 ≤ t) (i : Fin 2) :
    Bigon.splitHeight bl bt i t = ![bl, bt] i := by
  have hp := Bigon.crossParam_gt (show 3 / 4 < t by linarith)
  have hs : Bigon.splitTop t = 1 / 4 := by
    rw [Bigon.splitTop_eq (by linarith [le_abs_self (Bigon.crossParam t)]),
      Bigon.crossY_of_two_le (by linarith)]
    norm_num
  fin_cases i <;> simp [Bigon.splitHeight, Bigon.pairHeight, lateRamp_of_ge h, hs,
    Bigon.rightHeight] <;> ring

namespace Outlet.IsFilled

/-- Strands crossed in height are isotopic to crossed strands. -/
theorem exists_crossing (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {ν μ : Fin 2 → ℤˣ} (h : O.IsFilled (fun i : Fin 0 => i.elim0) (risingChords bl bt) ν μ α) :
    ∃ α', O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (Bigon.crossingPosition i) (Bigon.crossingHeight bl bt i)) ν μ α' ∧
      α.IsIsotopic α' := by
  have hc := Bigon.isGraphPair_chords hl ht
    (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
    (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num)
  have hx := Bigon.isGraphPair_crossing (bl := bl) (bt := bt) hl ht
  refine exists_isotopic (isMove_graph hne hc hx (fun i t h' => ?_)
    fun i t h' => crossingHeight_of_ge h' i) (fun p hp => ?_) h
  · fin_cases i <;> simp [pairChordHeight_of_ge h']
  have e : Bigon.crossY (Bigon.crossParam 0) = -(1 / 4) :=
    Bigon.crossY_of_le_neg_two (by norm_num [Bigon.crossParam])
  have b : bend (Bigon.crossParam 0 ^ 2) = 0 :=
    Bigon.bend_sq_eq_zero (by norm_num [Bigon.crossParam])
  have hm := hc.mix hx hp
    (fun t h => .inr ⟨by norm_num [Bigon.pairChordHeight, Bigon.lateRamp_of_le h.2],
      Bigon.crossingHeight_zero_lt_one h.2⟩)
    (.inl ⟨by norm_num [Bigon.pairChordHeight, Bigon.isProfile_lateRamp.zero],
      by norm_num [Bigon.crossingHeight, Bigon.pairHeight_zero, e, b]⟩)
  convert IsSlotPart.of_isPairPart (hm.isPairPart hne) using 1
  funext i
  simp only [StripCurve.mix, graphCurve, StripCurve.mk.injEq]
  exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩

/-- The smoothing that keeps two strands is isotopic to two straight strands. -/
theorem exists_edgeChords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {ν μ : Fin 2 → ℤˣ} (h : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (Bigon.splitPosition i) (Bigon.splitHeight bl bt i)) ν μ α) :
    ∃ α', O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ν μ α' ∧
      α.IsIsotopic α' := by
  have hs := Bigon.isGraphPair_split (bl := bl) (bt := bt) hl ht
  have he := Bigon.isGraphPair_chords hl ht
    (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
    (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num)
  refine exists_isotopic (isMove_graph hne hs he (fun i t h' => splitHeight_of_ge h' i)
    fun i t h' => ?_) (fun p hp => ?_) h
  · fin_cases i <;> simp [pairChordHeight_of_ge h']
  have e : Bigon.splitTop 0 = 1 / 4 := by
    rw [Bigon.splitTop_eq (by norm_num [Bigon.crossParam]),
      Bigon.crossY_of_le_neg_two (by norm_num [Bigon.crossParam])]
    norm_num
  have hm := hs.mix he hp
    (fun t _ => .inl ⟨show -Bigon.splitTop t < Bigon.splitTop t by
      linarith [Bigon.splitTop_pos t], by simp⟩)
    (.inr ⟨by norm_num [Bigon.splitHeight, Bigon.pairHeight_zero, e],
      by norm_num [Bigon.pairChordHeight, Bigon.isProfile_lateRamp.zero]⟩)
  convert IsSlotPart.of_isPairPart (hm.isPairPart hne) using 1
  funext i
  simp only [StripCurve.mix, edgeChords, graphCurve, StripCurve.mk.injEq]
  exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩

/-- The cap of the smoothing that turns back is isotopic to a round cap. -/
theorem exists_roundCap (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {ν μ : Fin 2 → ℤˣ} (h : O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArcs bl bt) ν μ α) :
    ∃ α', O.IsFilled (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) ν μ α' ∧
      α.IsIsotopic α' := by
  refine exists_isotopic ⟨.of_isPairPart (Bigon.isPairPart_turned hl ht hne),
    .of_isPairPart (Bigon.isPairPart_roundCap hl ht hne), fun i b => ?_, fun i b hx => ?_⟩
    (fun p hp => .of_isPairPart (bl := bl) (bt := bt)
      (Bigon.isPairPart_mix_cap Bigon.isCap_smoothing Bigon.isCap_round hl ht hne hp)) h
  · fin_cases i
    · cases b <;> simp [roundCapArcs, turnedArcs, Bigon.uCurve, endTime, show (2 : ℝ) - 1 = 1 by
        norm_num, Bigon.isCap_round.shape.ends,
        (Bigon.isCap_smoothing (bl := bl) (bt := bt)).shape.ends]
    · rfl
  · fin_cases i
    · exfalso
      cases b <;> simp_all [turnedArcs, Bigon.uCurve, endTime, show (2 : ℝ) - 1 = 1 by norm_num,
        (Bigon.isCap_smoothing (bl := bl) (bt := bt)).shape.ends]
    · exact Eventually.of_forall fun _ => rfl

/-- Without the round cap the turnback remains. -/
theorem exists_turnback {ν μ : Fin 2 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) ν μ α) (ν' μ' : Fin 1 → ℤˣ) :
    ∃ β, O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArc bl bt) ν' μ' β := by
  set cap : Fin 1 → StripCurve := fun _ => Bigon.loneCap with hcap
  have hs : Bigon.IsStripTangle (fun i : Fin 0 => i.elim0) cap :=
    Bigon.isStripTangle_single Bigon.isArc_loneCap
  set C := O.point '' coordSet (fun i : Fin 0 => i.elim0) cap with hC
  have hlt : ∀ q ∈ coordSet (fun i : Fin 0 => i.elim0) cap, q.1 < 1 / 4 ∧ 0 ≤ q.1 ∧
      q.2.2 ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    obtain ⟨_, t, ht, rfl⟩ := Bigon.mem_coordSet_arcs.1 hq
    exact ⟨(Bigon.isCap_round.near _ (Bigon.two_mul_sub_one_mem ht)).1,
      (Bigon.isArc_loneCap.x_mem ht).1, Bigon.isArc_loneCap.height t ht⟩
  have hsplit : coordSet (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) =
      coordSet (fun i : Fin 0 => i.elim0) cap ∪
        coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt) := by
    ext q
    simp only [mem_union, Bigon.mem_coordSet_arcs, Fin.exists_fin_two, Fin.exists_fin_one]
    rfl
  have hout : ∀ q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt), O.point q ∉ C := by
    rintro q hq ⟨q', hq', e⟩
    obtain rfl := O.point_injOn (hlt q' hq').2.1
      (show 0 ≤ q.1 by linarith [Bigon.lt_of_mem_turnedArc hq]) e
    linarith [Bigon.lt_of_mem_turnedArc hq, (hlt q' hq').1]
  have hrest : ∀ p ∈ O.rest, p.proj ∉ C := fun p hp ⟨q, hq, e⟩ => O.avoids p hp
    (e ▸ ⟨q, ⟨⟨(hlt q hq).2.1, by linarith [(hlt q hq).1]⟩, (hlt q hq).2.2⟩, rfl⟩)
  obtain ⟨β, hβ, hβ'⟩ := α.exists_removal (O.isClosed_image_coordSet hs)
    (O.isOpen_image_point (1 / 4)) fun p hp => by
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, e⟩
        rcases h.cases hp with hr | ⟨q', hq', rfl⟩
        · exact absurd (e ▸ ⟨q, ⟨⟨hq1.1, by linarith [hq1.2]⟩, hq2⟩, rfl⟩) (O.avoids p hr)
        rw [hsplit] at hq'
        rcases hq' with hq' | hq'
        · exact ⟨q', hq', rfl⟩
        · obtain rfl := O.point_injOn hq1.1
            (show 0 ≤ q'.1 by linarith [Bigon.lt_of_mem_turnedArc hq']) e
          linarith [Bigon.lt_of_mem_turnedArc hq', hq1.2]
      · rintro ⟨q, hq, e⟩
        exact ⟨q, ⟨⟨(hlt q hq).2.1, (hlt q hq).1⟩, (hlt q hq).2.2⟩, e⟩
  refine ⟨β, ?_, ?_⟩
  · rw [hβ, h.support_eq, hsplit]
    ext p
    constructor
    · rintro ⟨hr | ⟨q, hq | hq, rfl⟩, hn⟩
      exacts [.inl hr, absurd ⟨q, hq, rfl⟩ hn, .inr ⟨q, hq, rfl⟩]
    · rintro (hr | ⟨q, hq, rfl⟩)
      exacts [⟨.inl hr, hrest p hr⟩, ⟨.inr ⟨q, .inr hq, rfl⟩, hout q hq⟩]
  · rw [hβ', h.statedEnds_eq, edgeEnds_turnedArc, image_empty, union_empty]
    ext e
    constructor
    · rintro ⟨hr | ⟨q, hq, rfl⟩, hn⟩
      · exact hr
      refine absurd ?_ hn
      obtain ⟨i, b, rfl, h0⟩ := exists_of_mem_edgeEnds hq
      fin_cases i
      · exact ⟨_, Bigon.mem_coordSet_arcs.2 ⟨0, endTime b, endTime_mem b, rfl⟩, rfl⟩
      · exfalso
        have := Bigon.turned_ge (2 * endTime b - 1)
        have h1 : Bigon.turnedX (2 * endTime b - 1) = 0 := h0
        linarith
    · exact fun hr => ⟨.inl hr, fun ⟨q, hq, e'⟩ => O.avoids_ends e hr
        (e' ▸ ⟨q, ⟨⟨(hlt q hq).2.1, by linarith [(hlt q hq).1]⟩, (hlt q hq).2.2⟩, rfl⟩)⟩

/-- Two strands in the wrong order are a combination of two in the right order and a turnback. -/
theorem exists_mk_risingChords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {l h μ μ' : ℤˣ}
    (hR : O.IsFilled (fun i : Fin 0 => i.elim0) (risingChords bl bt) ![l, h] ![μ, μ'] α) :
    ∃ β γ, O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![h, l] ![μ, μ'] β ∧
      O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArc bl bt) (fun _ => μ) (fun _ => μ') γ ∧
      StatedSkeinAlgebra.mk o u α = (↑(u ^ 2)⁻¹ : R) • StatedSkeinAlgebra.mk o u β +
        (((u ^ 2 : Rˣ) : R) * capValue u h l) • StatedSkeinAlgebra.mk o u γ := by
  obtain ⟨α', hα', iα⟩ := exists_crossing hl ht hne hR
  obtain ⟨αA, αB, hA, hB, hT⟩ := exists_isStatedKauffmanTriple l h μ μ' hα'
  obtain ⟨αC, hC, iA⟩ := exists_roundCap hl ht hne hA
  obtain ⟨γ, hγ⟩ := exists_turnback hC (fun _ => μ) fun _ => μ'
  obtain ⟨β, hβ, iB⟩ := exists_edgeChords hl ht hne hB
  refine ⟨β, γ, hβ, hγ, ?_⟩
  rw [mk_congr iα, mk_kauffman hT, mk_congr iA, mk_congr iB,
    mk_capExtension_capValue (isCapExtension hl ht h l μ μ' hγ hC), smul_smul, add_comm]

end Outlet.IsFilled

end Splitting

end Canon.Skein

end
