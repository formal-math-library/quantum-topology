import Canon.Other.Proofs.Lemmas.Skein.Bigon.EdgeMoves
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerChord
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerEdge
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerWindows
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Reordering
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcValue

/-!
# The corner arc with signs `+` has a left inverse

Below the corner arc with both signs `-` and higher end on the edge after the marked point the
corner arc with both signs `+` gives, by the exchange of signs at the edge before that point, a
multiple of a product with a bad arc and a trivial arc along the edge after it. So the product is
one in the reduced algebra.

## Main results

* `Canon.Skein.IsCornerChart.mk_chordArc_mul_cornerArc`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open Bigon (StripCurve chordCurve coordSet endSet edgeChords farArc lateRamp rightEnds
  isProfile_lateRamp IsChordData)
open BigonSkeinAlgebra (capValue)

/-- The positions of the two chords at a corner. -/
def pairPositions : Fin 2 → ℝ := ![-(1 / 4), 1 / 4]

/-- Their heights at the edge before the marked point. -/
def pairBefore : Fin 2 → ℝ := ![9 / 16, 7 / 16]

/-- Their heights at the edge after the marked point. -/
def pairAfter : Fin 2 → ℝ := ![7 / 8, 1 / 8]

lemma isChordData_pair : IsChordData pairPositions pairBefore pairAfter where
  left_mem i := by fin_cases i <;> norm_num [pairBefore]
  right_mem i := by fin_cases i <;> norm_num [pairAfter]
  left_inj i j e := by fin_cases i <;> fin_cases j <;> first | rfl | norm_num [pairBefore] at e
  right_inj i j e := by fin_cases i <;> fin_cases j <;> first | rfl | norm_num [pairAfter] at e
  separated i j hij :=
    .inl (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
               [pairPositions])

lemma isWedgeTangle_pair :
    IsWedgeTangle fun i => chordCurve lateRamp (pairPositions i) (pairBefore i) (pairAfter i) :=
  isWedgeTangle_chords isProfile_lateRamp isChordData_pair fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [pairBefore, pairAfter]

lemma edgeChords_eq : edgeChords (7 / 8) (1 / 8) =
    fun i => chordCurve lateRamp (pairPositions i) (pairBefore i) (pairAfter i) := by
  funext i
  fin_cases i <;> rfl

lemma farArc_ends : (farArc (7 / 8) (1 / 8) 0).coord 0 = (1, -(1 / 4), 7 / 8) ∧
    (farArc (7 / 8) (1 / 8) 0).coord 1 = (1, 1 / 4, 1 / 8) :=
  (Bigon.isTurn_far (bl := (7 / 8 : ℝ)) (bt := 1 / 8) (by norm_num) (by norm_num)).coord_ends

lemma isWedgeTangle_farArc : IsWedgeTangle (farArc (7 / 8) (1 / 8)) where
  isStripTangle :=
    (Bigon.isPairPart_farArc (by norm_num) (by norm_num) (by norm_num)).isStripTangle
  heights_ne := by
    have h₀ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) farArc_ends.1
    have h₁ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) farArc_ends.2
    simp only [StripCurve.coord] at h₀ h₁
    rintro ⟨i, c⟩ ⟨j, c'⟩ hne
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases c <;> cases c' <;>
      first | exact absurd rfl hne | norm_num [endTime, h₀, h₁]

/-- The shadow of the far turnback does not cross itself. -/
lemma farArc_injective {s t : ℝ}
    (hx : (farArc (7 / 8) (1 / 8) 0).x s = (farArc (7 / 8) (1 / 8) 0).x t)
    (hy : (farArc (7 / 8) (1 / 8) 0).y s = (farArc (7 / 8) (1 / 8) 0).y t) : s = t := by
  obtain ⟨k1, -⟩ := Bigon.farScale_bounds
  have hk : (0 : ℝ) < Bigon.farScale := by linarith
  simp only [farArc, Bigon.uCurve, Bigon.farX, Bigon.farY, div_left_inj'
      (by norm_num : (256 : ℝ) ≠ 0)]
    at hx hy
  set a := Bigon.farScale * (2 * s - 1) with ha
  set b := Bigon.farScale * (2 * t - 1) with hb
  have habs : ∀ x, Bigon.turnX |x| = Bigon.turnX x := fun x => by
    rcases abs_choice x with e | e <;> rw [e]
    exact Bigon.turnX_neg x
  have h : |a| = |b| := Bigon.strictMonoOn_turnX.injOn (mem_Ici.2 (abs_nonneg a))
    (mem_Ici.2 (abs_nonneg b))
    (by rw [habs, habs]; exact hx)
  have hab : a = b := by
    rw [mul_assoc, mul_assoc] at hy
    rcases abs_eq_abs.1 h with e | e
    · exact e
    rcases lt_trichotomy a 0 with h0 | h0 | h0
    · have h1 := turnWidth_neg (show 2 * a < 0 by linarith)
      have h2 := turnWidth_pos (show 0 < 2 * b by linarith)
      linarith
    · linarith
    · have h1 := turnWidth_pos (show 0 < 2 * a by linarith)
      have h2 := turnWidth_neg (show 2 * b < 0 by linarith)
      linarith
  have := mul_left_cancel₀ hk.ne' (hab : Bigon.farScale * _ = Bigon.farScale * _)
  linarith

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

/-- The framed point over the wedge of length `1/4` and with given coordinates. -/
abbrev pairFrame (q : ℝ × ℝ × ℝ) : FramedPoint S.punctured := hψ.wedgeFrame q (1 / 4)

lemma column_cornerWindow {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ halfBox) :
    column (hψ.cornerWindow ∘ halfPlanePoint) (1 / 2) (1 / 4) q =
      (hψ.wedgePoint (Bigon.edgePoint 1 q).1 (Bigon.edgePoint 1 q).2.1, (Bigon.edgePoint 1 q).2.2)
          := by
  have e : ∀ i, (halfPlanePoint q).1 i = (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) i := fun i =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) (val_halfPlanePoint hq.1)
  rw [Bigon.edgePoint_eq hq]
  refine Prod.ext ?_ rfl
  show hψ.cornerWindow (halfPlanePoint q) = _
  rw [hψ.cornerWindow_eq, e 0, e 1, windowX,
    Bigon.wideRamp_of_abs_le ((abs_lt.2 (abs_lt.1 (show |(!₂[q 0, q 1] :
      EuclideanSpace ℝ (Fin 2)) 0| < 1 by simpa using hq.2 0))).le.trans (by norm_num))]
  simp

lemma agreesInColumn_wedge {m : ℕ} {arc : Fin m → StripCurve} (h : IsWedgeTangle arc)
    {ν μ : Fin m → ℤˣ} {O : Set (ℝ × ℝ × ℝ)} {M : Set (EuclideanSpace ℝ (Fin 3))}
    {E : Set ((ℝ × ℝ × ℝ) × ℤˣ)} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    (he : ∀ q ∈ e, q.1 ∈ halfBox)
    (ht : coordSet (fun i : Fin 0 => i.elim0) arc = O ∪ Bigon.edgePoint 1 '' (M ∩ halfBox))
    (hE : endSet arc ν μ = E ∪ (fun q => (Bigon.edgePoint 1 q.1, q.2)) '' e) :
    AgreesInColumn (hψ.cornerWindow ∘ halfPlanePoint) halfBox (1 / 2) (1 / 4)
      (hψ.pairFrame '' O)
      ((fun e : (ℝ × ℝ × ℝ) × ℤˣ => ((hψ.wedgePoint e.1.1 e.1.2.1, e.1.2.2), e.2)) '' E) M e
      (hψ.wedgeStated h (by norm_num : (0 : ℝ) < 1 / 4) ν μ) := by
  constructor
  · rw [hψ.support_wedgeStated, ht, image_union, image_image, columnPiece]
    congr 1
    exact image_congr fun q hq => framedPoint_ext (hψ.column_cornerWindow hq.2).symm rfl
  · rw [hψ.statedEnds_wedgeStated, hE, image_union, image_image, columnEnds]
    congr 1
    exact image_congr fun q hq => Prod.ext (hψ.column_cornerWindow (he q hq)).symm rfl

/-- Two chords with both orders of signs before the marked point, and the turnback. -/
theorem isBoundaryTriple_pair (μ μ' : ℤˣ) :
    IsBoundaryTriple S.puncturedOrientation
      (hψ.wedgeStated isWedgeTangle_pair (by norm_num : (0 : ℝ) < 1 / 4) ![-1, 1] ![μ, μ'])
      (hψ.wedgeStated isWedgeTangle_pair (by norm_num : (0 : ℝ) < 1 / 4) ![1, -1] ![μ, μ'])
      (hψ.wedgeStated isWedgeTangle_farArc (by norm_num : (0 : ℝ) < 1 / 4) (fun _ => μ)
        fun _ => μ') := by
  have hl : (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set O := coordSet (fun i : Fin 0 => i.elim0) (edgeChords (7 / 8 : ℝ) (1 / 8)) \
    Bigon.edgePoint 1 '' halfBox with hO
  have hpair : coordSet (fun i : Fin 0 => i.elim0)
      (fun i => chordCurve lateRamp (pairPositions i) (pairBefore i) (pairAfter i)) =
      O ∪ Bigon.edgePoint 1 '' (strandsModel ∩ halfBox) := by
    rw [hO, ← edgeChords_eq]
    exact Bigon.coordSet_edgeChords
  have hmem : ∀ q ∈ O, q.1 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    (Bigon.mem_coordSet_edgeChords.1 hq.1).1
  refine ⟨hψ.cornerWindow, 1 / 2, 1 / 4, hψ.pairFrame '' O, _,
    hψ.isPositiveHalfPlaneChart_cornerWindow, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_,
    hψ.agreesInColumn_wedge (E := rightEnds (7 / 8) (1 / 8) μ μ') _ ?_ hpair ?_,
    hψ.agreesInColumn_wedge (E := rightEnds (7 / 8) (1 / 8) μ μ') _ ?_ hpair ?_,
    hψ.agreesInColumn_wedge (E := rightEnds (7 / 8) (1 / 8) μ μ') _ (by simp)
      Bigon.coordSet_farArc ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨x, hx, e⟩
    rw [hψ.column_cornerWindow hx] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨f₁, f₂⟩ := hψ.wedgePoint_inj ⟨(Bigon.inWindow_edgePoint (b := 1) hx).1.1,
      (Bigon.inWindow_edgePoint (b := 1) hx).1.2.trans (by norm_num)⟩ (hmem q hq) e₁
    exact hq.2 ⟨x, hx, Prod.ext f₁ (Prod.ext f₂ e₂)⟩
  · rintro _ ⟨q, hq, rfl⟩ hs
    have hb : (𝓡∂ 2).IsBoundaryPoint (hψ.wedgePoint q.1 q.2.1) :=
      connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ hs
    have hb' : (𝓡∂ 2).IsBoundaryPoint (hψ.wedgePoint q.1 q.2.1 : S.carrier) :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb
    rw [hψ.val_wedgePoint (hmem q hq), hψ.chart.isBoundaryPoint_iff, isBoundaryPoint_halfPlane,
      planeCoords_zero (wedgeX_nonneg (hmem q hq) _)] at hb'
    obtain ⟨hx, hy, hz⟩ := Bigon.mem_coordSet_edgeChords.1 hq.1
    rcases hx.1.eq_or_lt with e | h0
    · refine absurd ?_ hq.2
      obtain ⟨x, y, z⟩ := q
      simp only at e hy hz hx
      exact Bigon.mem_image_edgePoint_of_width hx.1 (by linarith) hy.le
        (hz.trans (Bigon.slantHeight_left (by linarith)))
    rcases hx.2.eq_or_lt with e | h1
    · show q.2.2 ∉ Ioo (1 / 2 - 1 / 4 : ℝ) (1 / 2 + 1 / 4)
      rw [hz, e, Bigon.slantHeight, isProfile_lateRamp.one]
      rcases (abs_eq (by norm_num)).1 hy with e' | e' <;>
        rw [e'] <;> norm_num [Bigon.rightHeight]
    · exact absurd hb' (wedgeX_pos ⟨h0, h1⟩ _).ne'
  · rintro q (rfl | rfl)
    exacts [Bigon.strandEnds_mem.1, Bigon.strandEnds_mem.2]
  · rw [Bigon.endSet_two, image_pair, Bigon.edgePoint_strandEnds.1, Bigon.edgePoint_strandEnds.2,
      rightEnds]
    ext q
    norm_num [StripCurve.coord, chordCurve, isProfile_lateRamp.zero, isProfile_lateRamp.one,
      pairPositions, pairBefore, pairAfter]
    tauto
  · rintro q (rfl | rfl)
    exacts [Bigon.strandEnds_mem.1, Bigon.strandEnds_mem.2]
  · rw [Bigon.endSet_two, image_pair, Bigon.edgePoint_strandEnds.1, Bigon.edgePoint_strandEnds.2,
      rightEnds]
    ext q
    norm_num [StripCurve.coord, chordCurve, isProfile_lateRamp.zero, isProfile_lateRamp.one,
      pairPositions, pairBefore, pairAfter]
    tauto
  · rw [Bigon.endSet_one, image_empty, union_empty, rightEnds, farArc_ends.1, farArc_ends.2]

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The turnback along the edge after the marked point is a scalar. -/
lemma mk_farArc :
    StatedSkeinAlgebra.mk S.puncturedOrientation u
        (hψ.wedgeStated isWedgeTangle_farArc (by norm_num : (0 : ℝ) < 1 / 4) (fun _ => -1)
          fun _ => 1) = (u : R) • 1 := by
  set α := hψ.wedgeStated isWedgeTangle_farArc (by norm_num : (0 : ℝ) < 1 / 4) (fun _ => -1)
    fun _ => 1
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, (farArc (7 / 8 : ℝ) (1 / 8) 0).x t ∈ Ioc (0 : ℝ) 1 :=
    fun t ht => ⟨by
      show 0 < Bigon.farX (2 * t - 1)
      rw [Bigon.farX]
      linarith [Bigon.half_le_turnX (Bigon.farScale * (2 * t - 1))],
      ((isWedgeTangle_farArc.isStripTangle.arcs 0).x_mem ht).2⟩
  have hα : α.toTangle.IsUprightArc := by
    refine ⟨rfl, rfl, fun _ t _ => ⟨1 / 4, by norm_num, rfl⟩, fun i s hs t ht e => ?_⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨hx, hy⟩ := hψ.wedgePoint_inj (Ioc_subset_Icc_self (hpos s hs))
      (Ioc_subset_Icc_self (hpos t ht)) e
    exact farArc_injective hx hy
  have hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range hψ.offEdgeChart := fun i t ht => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨v, -, hv⟩ := hψ.exists_offEdgeChart_eq (hpos t ht) _
    exact ⟨v, hv⟩
  have h₀ := farArc_ends.1
  have h₁ := farArc_ends.2
  simp only [StripCurve.coord, Prod.ext_iff] at h₀ h₁
  obtain ⟨va, hva, ha⟩ := hψ.exists_offEdgeChart_eq (hpos 0 (left_mem_Icc.2 zero_le_one))
    ((farArc (7 / 8 : ℝ) (1 / 8) 0).y 0)
  obtain ⟨vb, hvb, hb⟩ := hψ.exists_offEdgeChart_eq (hpos 1 (right_mem_Icc.2 zero_le_one))
    ((farArc (7 / 8 : ℝ) (1 / 8) 0).y 1)
  rw [StatedSkeinAlgebra.mk_uprightArc hψ.isPositiveHalfPlaneChart_offEdgeChart hα hr
    (p := ((0 : Fin 1), false)) (q := ((0 : Fin 1), true)) ?_ ha hb]
  · rw [hva, hvb, h₀.2.1, h₁.2.1, if_neg (by norm_num)]
    congr 1
    simp [α, capValue]
    rw [pow_succ' (u : R) 5, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  · show (farArc (7 / 8 : ℝ) (1 / 8) 0).z 1 < (farArc (7 / 8 : ℝ) (1 / 8) 0).z 0
    rw [h₀.2.2, h₁.2.2]
    norm_num

/-- A chord is an embedded diagram. -/
lemma isEmbeddedDiagram_chordArc (y : ℝ) {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1)
    (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha) (ε ε' : ℤˣ) :
    (hψ.chordArc y hhb hha hne ε ε').toTangle.IsEmbeddedDiagram := by
  refine ⟨fun i => i.elim0, fun _ _ _ => ⟨1, one_pos, rfl⟩, fun i => i.elim0, fun i => i.elim0,
    fun i j s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) i j, ?_⟩⟩
  exact (hψ.wedgePoint_inj hs ht e).1

/-- If the corner arc with signs `-`, `+` is zero, so is the one with its higher end after the
marked point. -/
lemma mk_chordArc_eq_zero_of_eq_zero
    (h0 : ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc (-1) 1) = 0) (y : ℝ) {hb ha : ℝ}
    (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1) (h : hb < ha) :
    ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc y hhb hha h.ne (-1) 1) = 0 := by
  have hC : ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc y hha hhb h.ne' (-1) 1) = 0 := by
    rw [← ReducedStatedSkeinAlgebra.mk_congr
      (hψ.isIsotopic_cornerArc_chordArc y hha hhb h (-1) 1)]
    exact h0
  set α := hψ.chordArc y hhb hha h.ne (-1) 1 with hα
  refine (α.exists_unit_mk_of_shadow_eq (u := u)
    (hψ.isEmbeddedDiagram_chordArc y hhb hha h.ne (-1) 1)
    (hψ.chordArc y hha hhb h.ne' (-1) 1).isTangleBand (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ => rfl) (fun _ _ _ => ⟨1, one_pos, rfl⟩) ?_).elim fun c e => ?_
  · rintro ⟨i, c⟩ ⟨j, d⟩ he hlt -
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hs := (Tangle.sameBoundaryEdge_iff_endComponent_eq _ _).2 he
    change (chordCurve lateRamp y hb ha).z (endTime c) <
      (chordCurve lateRamp y hb ha).z (endTime d) at hlt
    cases c <;> cases d
    · exact absurd hlt (lt_irrefl _)
    · refine .inr ⟨(hψ.hasMarkedCircle_wedgePoint y).of_sameBoundaryEdge hs.symm,
        .inr ⟨hψ.boundaryPrecedes_after_before y y hs.symm, rfl, rfl⟩⟩
    · exact absurd hlt
          (by simp [chordCurve, endTime, isProfile_lateRamp.zero, isProfile_lateRamp.one, h.le])
    · exact absurd hlt (lt_irrefl _)
  · have e' := congrArg (ReducedStatedSkeinAlgebra.quotientMap S u) e
    rw [map_smul] at e'
    change ReducedStatedSkeinAlgebra.mk S u α = (c : R) • ReducedStatedSkeinAlgebra.mk S u _ at e'
    rw [e']
    exact (congrArg ((c : R) • ·) hC).trans (smul_zero _)

/-- The chord with signs `-`, its higher end after the marked point, times the corner arc with
signs `+` is one, provided that the corner arc with signs `-`, `+` is zero. -/
theorem mk_chordArc_mul_cornerArc_of_eq_zero
    (h0 : ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc (-1) 1) = 0) (y : ℝ) {hb ha : ℝ}
    (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1) (h : hb < ha) :
    ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc y hhb hha h.ne (-1) (-1)) *
      ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc 1 1) = 1 := by
  have h4 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlt : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hW : IsWedgeTangle fun i : Fin 2 => chordCurve lateRamp (![-(1 / 4), 1 / 4] i)
      (![(1 / 4 : ℝ) / 2 + 1 / 2, 3 / 4 / 2] i) (![(3 / 4 : ℝ) / 2 + 1 / 2, 1 / 4 / 2] i) := by
    refine isWedgeTangle_chords isProfile_lateRamp ⟨fun i => ?_, fun i => ?_, fun i j e => ?_,
      fun i j e => ?_, fun i j hij => .inl ?_⟩ fun i j => ?_ <;>
      fin_cases i <;> try fin_cases j
    all_goals norm_num at *
  -- the product of chords with any signs, as chords at two radii
  have hstack : ∀ ε ε' δ δ' : ℤˣ,
      ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc (-(1 / 4)) h4 h34 hlt.ne ε ε') *
        ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc δ δ') =
      ReducedStatedSkeinAlgebra.mk S u (hψ.wedgeStated isWedgeTangle_pair
        (by norm_num : (0 : ℝ) < 1 / 4) ![ε', δ'] ![ε, δ]) := by
    intro ε ε' δ δ'
    rw [ReducedStatedSkeinAlgebra.mk_congr
        (hψ.isIsotopic_cornerArc_chordArc (1 / 4) h34 h4 hlt δ δ'),
      ReducedStatedSkeinAlgebra.mk_mul_mk]
    refine ReducedStatedSkeinAlgebra.mk_congr
      ((hψ.stack_chordArc_isIsotopic h4 h34 hlt.ne h34 h4 hlt.ne' ε ε' δ δ' hW).trans _ _ _
        (hψ.isIsotopic_chords isProfile_lateRamp hW isWedgeTangle_pair one_half_pos (by norm_num)
          _ _ ?_ isChordData_pair (fun i j => ?_) fun i j => ?_))
    · exact ⟨fun i => (hW.isStripTangle.arcs i).height 0 (left_mem_Icc.2 zero_le_one) |> fun h => by
          simpa [chordCurve, isProfile_lateRamp.zero] using h,
        fun i => (hW.isStripTangle.arcs i).height 1 (right_mem_Icc.2 zero_le_one) |> fun h => by
          simpa [chordCurve, isProfile_lateRamp.one] using h,
        fun i j e => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at e,
        fun i j e => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at e,
        fun i j hij => .inl (by fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | norm_num)⟩
    all_goals fin_cases i <;> fin_cases j <;> norm_num [pairBefore, pairAfter]
  have htriple := congrArg (ReducedStatedSkeinAlgebra.quotientMap S u)
    (StatedSkeinAlgebra.mk_boundaryTriple (u := u) (hψ.isBoundaryTriple_pair (-1) 1))
  rw [hψ.mk_farArc, map_add, map_smul, map_smul, map_smul, map_one] at htriple
  change ReducedStatedSkeinAlgebra.mk S u _ =
    (u : R) ^ 4 • ReducedStatedSkeinAlgebra.mk S u _ + _ at htriple
  rw [← hstack, ← hstack] at htriple
  rw [ReducedStatedSkeinAlgebra.mk_congr (hψ.isIsotopic_chordArc (y' := -(1 / 4)) hhb hha h.ne h4
    h34 hlt.ne (iff_of_true h hlt) (-1) (-1))]
  rw [show ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc (-(1 / 4)) h4 h34 hlt.ne (-1) 1) = 0 from
    ?_, zero_mul, smul_zero, zero_add, smul_smul, Units.inv_mul, one_smul] at htriple
  · exact htriple
  · exact hψ.mk_chordArc_eq_zero_of_eq_zero h0 _ h4 h34 hlt

/-- The chord with signs `-`, its higher end after the marked point, times the corner arc with
signs `+` is one, provided that the bad arc there is not trivial. -/
theorem mk_chordArc_mul_cornerArc (hbad : IsBadArc S (hψ.cornerArc (-1) 1)) (y : ℝ) {hb ha : ℝ}
    (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1) (h : hb < ha) :
    ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc y hhb hha h.ne (-1) (-1)) *
      ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc 1 1) = 1 :=
  hψ.mk_chordArc_mul_cornerArc_of_eq_zero (ReducedStatedSkeinAlgebra.mk_eq_zero S hbad) y hhb hha h

end IsCornerChart

end Canon.Skein

end
