import Canon.Other.Proofs.Lemmas.Skein.Bigon.BlendTurn
import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeExchange

/-!
# Exchanging the signs of two strands next to an edge

Two strands in a slot whose heights at the edge are in the right order and whose signs there are
`-` above and `+` below are `u⁴` times the strands with the signs exchanged plus `u⁻¹` times the
strands turned back.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet risingChords edgeChords turnedArc farArc blendArc)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {u : Rˣ} {bl bt : ℝ} {O : Outlet o} {α α' β : StatedTangle F}

namespace Outlet.IsFilled

/-- The turnback of a smoothing is isotopic to the one that is the model near the edge. -/
theorem exists_farArc (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {ν μ : Fin 1 → ℤˣ} (h : O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArc bl bt) ν μ α) :
    ∃ α', O.IsFilled (fun i : Fin 0 => i.elim0) (farArc bl bt) ν μ α' ∧ α.IsIsotopic α' := by
  have hs := Bigon.isTurn_smoothing (bl := bl) (bt := bt) hl ht
  have hb := Bigon.isTurn_blend (bl := bl) (bt := bt) hl ht
  have hends : ∀ {ξ η ζ : ℝ → ℝ}, Bigon.IsTurn bl bt ξ η ζ → ∀ b,
      ξ (2 * endTime b - 1) = 1 := fun hT b => by
    cases b <;> norm_num [endTime, hT.shape.ends.1, hT.shape.ends.2]
  have hm : IsMove (fun i : Fin 0 => i.elim0) (turnedArc bl bt) (fun i : Fin 0 => i.elim0)
      (blendArc bl bt) := by
    refine ⟨.of_isPairPart (hs.isPairPart hne), .of_isPairPart (hb.isPairPart hne), fun i b => ?_,
      fun i b _ => ?_⟩
    · exact (hends hb b).trans (hends hs b).symm
    · obtain rfl := Subsingleton.elim i 0
      have hc : Continuous fun t : ℝ => |2 * t - 1| := by fun_prop
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show endTime b ∈ (fun t : ℝ => |2 * t - 1|) ⁻¹' Ioi (15 / 16) by
          cases b <;> norm_num [endTime]))] with t hτ
      exact Bigon.blendArc_coord_of_ge (le_of_lt hτ)
  obtain ⟨α', hα', hi⟩ := exists_isotopic hm
    (fun p hp => by
      convert IsSlotPart.of_isPairPart ((hs.mix hb hp).isPairPart hne) using 1
      funext i
      simp only [StripCurve.mix, turnedArc, blendArc, Bigon.uCurve]) h
  refine ⟨α', ⟨by rw [← Bigon.coordSet_blendArc hl ht]; exact hα'.support_eq, ?_⟩, hi⟩
  rw [hα'.statedEnds_eq, edgeEnds_eq_empty fun i b => ?_, edgeEnds_eq_empty fun i b => ?_]
  · exact ((hends (Bigon.isTurn_far hl ht) b).symm ▸ one_ne_zero :)
  · exact ((hends hb b).symm ▸ one_ne_zero :)

/-- Two strands with the signs `-` above and `+` below are a combination of the strands with the
signs exchanged and a turnback. -/
theorem exists_mk_edgeChords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    {μ μ' : ℤˣ} (h : O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![-1, 1] ![μ, μ'] α)
    (h' : O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![1, -1] ![μ, μ'] α') :
    ∃ γ, O.IsFilled (fun i : Fin 0 => i.elim0) (turnedArc bl bt) (fun _ => μ) (fun _ => μ') γ ∧
      StatedSkeinAlgebra.mk o u α = (u : R) ^ 4 • StatedSkeinAlgebra.mk o u α' +
        (↑u⁻¹ : R) • StatedSkeinAlgebra.mk o u γ := by
  have hm : IsMove (fun i : Fin 0 => i.elim0) (edgeChords bl bt) (fun i : Fin 0 => i.elim0)
      (risingChords bl bt) :=
    isMove_graph hne
      (Bigon.isGraphPair_chords hl ht (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
        (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num))
      (Bigon.isGraphPair_chords hl ht (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
        (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num))
      (fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e])
      fun i t e => by fin_cases i <;> simp [pairChordHeight_of_ge e]
  obtain ⟨-, γ, -, hγ, -⟩ := exists_mk_risingChords (u := u) hl ht hne (h.slid_isFilled hm)
  obtain ⟨β, hβ, hi⟩ := exists_farArc hl ht hne hγ
  refine ⟨γ, hγ, ?_⟩
  rw [StatedSkeinAlgebra.mk_boundaryTriple (isBoundaryTriple_chords hl ht μ μ' h h' hβ),
    StatedSkeinAlgebra.mk_congr hi]

end Outlet.IsFilled

end Canon.Skein.Splitting

end
