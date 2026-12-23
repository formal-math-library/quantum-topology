import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.KinkShadow
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Placement

/-!
# Vertical framing by kinks

A stated tangle with immersed shadow whose double points are finitely many and transversal is
isotopic to a regular one with the same signed ends: the turns of its framing about the vertical
one are traded for kinks.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- A stated tangle with immersed shadow and transversal, finitely many double points is isotopic
to a regular one with the same signed ends and the same points over a closed set that meets only
vertically framed components. -/
theorem HasImmersedShadow.exists_isRegular_isIsotopic_of_closed (hT : T.HasImmersedShadow)
    (o : ManifoldOrientation (𝓡∂ 2) F) (hfin : T.shadowCrossings.Finite)
    (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x) (σ : T.End → ℤˣ) {V : Set F}
    (hV : IsClosed V) (hvert : ∀ k, ∀ t ∈ times k, (T.compPath k t).proj.1 ∈ V →
      ∀ u ∈ times k, ∃ a > (0 : ℝ), (T.compPath k u).vector = (0, a)) :
    ∃ α : StatedTangle F, (⟨T, σ⟩ : StatedTangle F).IsIsotopic α ∧ α.toTangle.IsRegular ∧
      α.statedEnds = StatedTangle.statedEnds ⟨T, σ⟩ ∧
      ∀ y : F × ℝ, y.1 ∈ V → (y ∈ α.image ↔ y ∈ T.image) := by
  obtain ⟨ν, hν, hli, hper⟩ := hT.exists_normal o
  obtain ⟨n, hn0, hn⟩ := exists_isIsotopic_turned hν hli hper
  obtain ⟨δ, hδ, N, comp, s, time, χ, h, W, hs, hsum, hVd, hχ⟩ :=
    hT.exists_windows hfin htr hν hli n hV fun k t ht hk => hn0 k (hvert k t ht hk)
  have hreg := hT.isRegular_verticalized hfin htr hδ
  obtain ⟨hT₁, hiso⟩ := hn (windowAngle comp s time δ)
    (fun k => hsum k ▸ isAngle_windowAngle hδ W.lt.le k) (fun i => by
      refine exists_windowAngle_eq Finset.univ fun a _ _ => ?_
      have hr : round (0 - time a) = 0 ∨ round (0 - time a) = -1 := by
        obtain ⟨h1, h2⟩ := W.time_mem a
        obtain ⟨h3, h4⟩ := abs_le.1 (abs_sub_round (0 - time a))
        have l1 : ((-2 : ℤ) : ℝ) < round (0 - time a) := by push_cast; linarith [W.pos]
        have l2 : (round (0 - time a) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [W.pos]
        have := Int.cast_lt.1 l1
        have := Int.cast_lt.1 l2
        omega
      obtain ⟨h1, h2⟩ := W.time_mem a
      rw [LineKink.windowCoord, abs_div, abs_of_pos W.pos, le_div_iff₀ W.pos]
      rcases hr with e | e <;> rw [e] <;> push_cast
      · rw [abs_of_neg (by linarith [W.pos])]; linarith [W.pos]
      · rw [abs_of_pos (by linarith [W.pos])]; linarith [W.pos])
    δ hδ σ
  refine ⟨W.kinked hreg.isVertical σ, hiso.trans _ _ _ ((Relation.EqvGen.rel _ _
    (StatedTangle.isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun) hT₁
      (W.isTangle_splicedStrand hreg.isVertical LineKink.isLocalFamily_turned 0)
      (fun k t ht => splicedStrand_turned_eq hT hδ W hs hχ hper ht)
      fun e => e.elim).isotopyStep).trans _ _ _ (W.isIsotopic_kinked hreg.isVertical σ)),
    W.isRegular_kinked σ hreg, W.statedEnds_spliced hreg.isVertical
      LineKink.isLocalFamily_kinkRaise σ 0, fun y hy => ?_⟩
  rw [← hT.image_verticalized hδ]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rcases W.mem_image_kinked hreg.isVertical σ hk with ⟨a, u, -, rfl⟩ | ⟨hk, -⟩
    · exact absurd hy ((hVd a).notMem_of_mem_left (mem_range_self _))
    · exact hk
  · obtain ⟨c, t, ht, rfl⟩ := (mem_image_iff_strands _).1 hk
    refine (mem_image_iff_strands _).2 ⟨c, t, ht, ?_⟩
    erw [W.strands_kinked hreg.isVertical σ c t]
    rw [show splicedStrand (hT.verticalized hδ) comp time χ h δ LineKink.kinkRaise c (0, t) =
      (hT.verticalized hδ).strands c t from dif_neg fun ⟨a, ha, hlt⟩ => by
        subst ha
        rw [W.strands_eq_axis ht hlt] at hy
        exact (hVd a).notMem_of_mem_left (mem_range_self _) hy]

/-- A stated tangle with immersed shadow and transversal, finitely many double points is isotopic
to a regular one with the same signed ends. -/
theorem HasImmersedShadow.exists_isRegular_isIsotopic (hT : T.HasImmersedShadow)
    (o : ManifoldOrientation (𝓡∂ 2) F) (hfin : T.shadowCrossings.Finite)
    (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x) (σ : T.End → ℤˣ) :
    ∃ α : StatedTangle F, (⟨T, σ⟩ : StatedTangle F).IsIsotopic α ∧ α.toTangle.IsRegular ∧
      α.statedEnds = StatedTangle.statedEnds ⟨T, σ⟩ := by
  obtain ⟨α, h1, h2, h3, -⟩ := hT.exists_isRegular_isIsotopic_of_closed o hfin htr σ
    (V := ∅) isClosed_empty fun _ _ _ h => h.elim
  exact ⟨α, h1, h2, h3⟩

end Canon.Skein.Tangle

end
