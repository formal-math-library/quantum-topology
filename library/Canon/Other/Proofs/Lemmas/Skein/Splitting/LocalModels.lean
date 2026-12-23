import Canon.Other.Proofs.Lemmas.Skein.Bigon.EdgeMoves
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Charts
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Triple

/-!
# The relations among tangles that fill one outlet

The model configurations of two strands in a slot form a Kauffman triple, a cap extension and
a boundary triple, whatever lies outside the outlet.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet endSet crossLines crossPoint turnedArcs turnedArc
  roundCapArcs edgeChords farArc edgePoint)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {bl bt : ℝ}

/-- No end of a configuration on the edge. -/
lemma edgeEnds_eq_empty {m : ℕ} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ}
    (h : ∀ i b, (arc i).x (endTime b) ≠ 0) : edgeEnds arc ν μ = ∅ :=
  eq_empty_of_forall_notMem fun _ he =>
    let ⟨i, b, _, h0⟩ := exists_of_mem_edgeEnds he
    h i b h0

/-- A turnback from the right has no end on the edge. -/
lemma edgeEnds_turnedArc (ν μ : Fin 1 → ℤˣ) : edgeEnds (turnedArc bl bt) ν μ = ∅ :=
  edgeEnds_eq_empty fun _ b h => by
    have := Bigon.turned_ge (2 * endTime b - 1)
    simp only [turnedArc, Bigon.uCurve] at h
    linarith

namespace Outlet.IsFilled

variable {O : Outlet o} {α α' αA αB β : StatedTangle F}

/-- A crossed pair in an outlet has its two smoothings there, with which it forms a Kauffman
triple. -/
theorem exists_isStatedKauffmanTriple [T2Space F] (η η' μ μ' : ℤˣ)
    (h : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => Bigon.graphCurve (Bigon.crossingPosition i) (Bigon.crossingHeight bl bt i))
      ![η, η'] ![μ, μ'] α) :
    ∃ αA αB, O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArcs bl bt) ![η', μ] ![η, μ'] αA ∧
      O.IsFilled (fun i : Fin 0 => i.elim0)
        (fun i => Bigon.graphCurve (Bigon.splitPosition i) (Bigon.splitHeight bl bt i))
        ![η', η] ![μ, μ'] αB ∧
      IsStatedKauffmanTriple o α αA αB := by
  have hG := fun p (_ : p ∈ modelBox) =>
    O.column_window (c := 1 / 4) (m := 256) (a := -1) (b := Bigon.crossScale)
      (d := Bigon.crossScale) p
  have hψ : IsPositivePlaneChart o
      (O.window (1 / 4) 256 (-1) Bigon.crossScale Bigon.crossScale) := by
    refine O.isPositivePlaneChart_window (by norm_num) (by linarith [Bigon.crossScale_pos])
      fun s => ?_
    obtain ⟨a, b⟩ := abs_lt.1 (Bigon.abs_wideRamp_lt s)
    linarith
  have hK := O.isColumn (G := crossPoint) hG (fun p hp => Bigon.inWindow_crossPoint hp)
    (B := crossLines bl bt \ crossPoint '' modelBox)
    (fun q hq => hq.1.1.1) (fun p hp hq => hq.2 ⟨p, hp, rfl⟩)
  have hα := h.agreesInColumn hG (e := ∅)
    (D := {((0, -(1 / 4), 9 / 16), η'), ((0, 1 / 4, 7 / 16), η)}) (by simp)
    Bigon.coordSet_crossing ?_
  obtain ⟨αA, αB, hA, hB, hT⟩ := Canon.Skein.exists_smoothings hψ hK hα
  refine ⟨αA, αB, of_agreesInColumn hA hG (by simp) Bigon.coordSet_turned ?_,
    of_agreesInColumn hB hG (by simp) Bigon.coordSet_split ?_, hT⟩
  rotate_left 2
  all_goals rw [image_empty, union_empty, edgeEnds, Bigon.endSet_two]
  · have e0 : Bigon.crossY (Bigon.crossParam 0) = -(1 / 4) :=
      Bigon.crossY_of_le_neg_two (by norm_num [Bigon.crossParam])
    have b0 : bend (Bigon.crossParam 0 ^ 2) = 0 :=
      Bigon.bend_sq_eq_zero (by norm_num [Bigon.crossParam])
    ext q
    norm_num [StripCurve.coord, Bigon.graphCurve, Bigon.crossingPosition, Bigon.crossingHeight,
      Bigon.pairHeight_zero, e0, b0]
    aesop
  · have c0 : ∀ v : ℝ, |v| = 64 → smoothingWidth v = 64 :=
      fun v h => by
        rw [smoothingWidth_eq_abs (Bigon.bend_sq_eq_zero (by linarith)), h]
    have c1 : ∀ v : ℝ, |v| = 192 → smoothingWidth v = 192 :=
      fun v h => by
        rw [smoothingWidth_eq_abs (Bigon.bend_sq_eq_zero (by linarith)), h]
    have e0 : Bigon.capX (-1) = 0 ∧ Bigon.capX 1 = 0 := by
      constructor <;> rw [Bigon.capX, c0 _ (by norm_num)] <;> norm_num
    have e1 : Bigon.turnedX (-1) = 1 ∧ Bigon.turnedX 1 = 1 := by
      constructor <;> rw [Bigon.turnedX, c1 _ (by norm_num)] <;> norm_num
    have y0 : Bigon.capY (-1) = -(1 / 4) ∧ Bigon.capY 1 = 1 / 4 :=
      ⟨Bigon.crossY_of_le_neg_two (by norm_num), Bigon.crossY_of_two_le (by norm_num)⟩
    ext q
    norm_num [StripCurve.coord, turnedArcs, Bigon.uCurve, e0.1, e0.2, e1.1, e1.2, y0.1, y0.2,
      Bigon.pairHeight_zero]
    aesop
  · have e0 : Bigon.splitTop 0 = 1 / 4 := by
      rw [Bigon.splitTop_eq (by norm_num [Bigon.crossParam]),
        Bigon.crossY_of_le_neg_two (by norm_num [Bigon.crossParam])]
      norm_num
    ext q
    norm_num [StripCurve.coord, Bigon.graphCurve, Bigon.splitPosition, Bigon.splitHeight,
      Bigon.pairHeight_zero, e0]
    aesop

/-- A round cap at the edge is a small arc added there. -/
theorem isCapExtension (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (ε ε' μ μ' : ℤˣ) {ν₀ μ₀ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArc bl bt) ν₀ μ₀ β)
    (hα : O.IsFilled (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) ![ε, μ] ![ε', μ'] α) :
    IsCapExtension o ε ε' β α := by
  have hG := fun p (hp : p ∈ halfBox) => O.column_edgeWindow (m := 256) (b := 1 / 2) hp.1
  have hT : ∀ q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt), 0 < q.1 := fun q hq => by
    linarith [Bigon.lt_of_mem_turnedArc hq]
  refine ⟨O.edgeWindow 256 (1 / 2), O.center, O.size / 4,
    O.isPositiveHalfPlaneChart_edgeWindow (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  all_goals rw [h.support_eq]
  · refine O.isColumn (G := edgePoint (1 / 2)) hG (fun p hp => Bigon.inWindow_edgePoint hp)
      (fun q hq => (hT q hq).le) fun p hp hq => ?_
    have := Bigon.lt_of_mem_turnedArc hq
    rw [Bigon.edgePoint_eq hp] at this
    linarith [(abs_lt.1 (hp.2 0)).2]
  · rw [O.edgeWindow_origin]
    exact O.isHeightGap hT
  · rw [h.statedEnds_eq, edgeEnds_turnedArc]
    refine hα.agreesInColumn (G := edgePoint (1 / 2)) hG ?_ Bigon.coordSet_roundCap ?_
    · rintro q (rfl | rfl) <;> refine ⟨le_rfl, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num [capHighEnd, capLowEnd]
    · obtain ⟨e0, e1⟩ := (Bigon.isTurn_smoothing (bl := bl) (bt := bt) hl ht).coord_ends
      rw [edgeEnds, Bigon.endSet_two, empty_union, image_pair, Bigon.edgePoint_capEnds.1,
        Bigon.edgePoint_capEnds.2]
      simp only [roundCapArcs, turnedArc, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1]
      ext q
      norm_num [StripCurve.coord, Bigon.uCurve, Bigon.roundCapX, Bigon.roundCapY, Real.sin_neg]
      aesop

/-- Two chords, with both sign orders at the edge, and the turnback that replaces them. -/
theorem isBoundaryTriple_chords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (μ μ' : ℤˣ) {ν₀ μ₀ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![-1, 1] ![μ, μ'] α)
    (h' : O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![1, -1] ![μ, μ'] α')
    (hβ : O.IsFilled (fun i : Fin 0 => i.elim0) (farArc bl bt) ν₀ μ₀ β) :
    IsBoundaryTriple o α α' β := by
  have hG := fun p (hp : p ∈ halfBox) => O.column_edgeWindow (m := 256) (b := 1) hp.1
  have hB : ∀ q ∈ coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) \ edgePoint 1 '' halfBox,
      0 < q.1 := by
    rintro ⟨x, y, z⟩ hq
    obtain ⟨hx, hy, hz⟩ := Bigon.mem_coordSet_edgeChords.1 hq.1
    refine lt_of_le_of_ne hx.1 fun e => hq.2 ?_
    simp only at e hy hz hx
    exact Bigon.mem_image_edgePoint_of_width hx.1 (by linarith) hy.le
      (hz.trans (Bigon.slantHeight_left (by linarith)))
  refine ⟨O.edgeWindow 256 1, O.center, O.size / 4,
    O.rest ∪ O.frame ''
      (coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) \ edgePoint 1 '' halfBox),
    O.restEnds ∪ Prod.map O.point id '' ∅,
    O.isPositiveHalfPlaneChart_edgeWindow (by norm_num) one_pos,
    O.isColumn (G := edgePoint 1) hG (fun p hp => Bigon.inWindow_edgePoint hp)
      (fun q hq => (hB q hq).le) (fun p hp hq => hq.2 ⟨p, hp, rfl⟩),
    O.edgeWindow_origin ▸ O.isHeightGap hB,
    h.agreesInColumn (G := edgePoint 1) hG ?_ Bigon.coordSet_edgeChords ?_,
    h'.agreesInColumn (G := edgePoint 1) hG ?_ Bigon.coordSet_edgeChords ?_,
    hβ.agreesInColumn (G := edgePoint 1) hG (by simp) Bigon.coordSet_farArc ?_⟩
  iterate 2
    · rintro q (rfl | rfl)
      exacts [Bigon.strandEnds_mem.1, Bigon.strandEnds_mem.2]
    · rw [edgeEnds, Bigon.endSet_two, empty_union, image_pair, Bigon.edgePoint_strandEnds.1,
        Bigon.edgePoint_strandEnds.2]
      ext q
      norm_num [edgeChords, StripCurve.coord, Bigon.graphCurve, Bigon.pairChordHeight,
        Bigon.isProfile_lateRamp.zero, Bigon.isProfile_lateRamp.one]
      aesop
  · obtain ⟨e0, e1⟩ := (Bigon.isTurn_far (bl := bl) (bt := bt) hl ht).coord_ends
    rw [image_empty, union_empty, edgeEnds, Bigon.endSet_one]
    simp only [farArc, e0, e1]
    ext q
    simp
    aesop

end Outlet.IsFilled

end Canon.Skein.Splitting

end
