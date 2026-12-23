import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube

/-!
# The unchanged graph in the cube of a column

A graph whose reading, moved, is a straight row in the column shows, seen through the column, the
diagram of vertical strands in the upper cube. So such a graph is itself among those that differ
only in the cube.

## Main results

* `Canon.SpaceRibbonGraph.exists_isDrawing_id_column`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SpaceRibbonGraph

open Skein Skein.RibbonTangle UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {G₀ G₁ : SpaceRibbonGraph r} {F : E3 → M} {Θ b : E3 → E3} {K : Set E3}
  {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) M}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- **The identity in the cube.** If the motion `b` carries the reading `G₀` of `T` by `F` onto a
straight row in the column and inverts `Θ` there, then `T` shows through `F ∘ Θ` in the upper cube
the diagram of vertical strands. -/
theorem exists_isDrawing_id_column (hF : InjOn F K)
    (hFd : ∀ z ∈ K, MDifferentiableAt (𝓡 3) (𝓡 3) F z) (hΘ : Differentiable ℝ Θ)
    (hΘK : ∀ z, Θ z ∈ K) (hb : Differentiable ℝ b) (hGK : G₀.1.image ⊆ K)
    (hmem : ∀ W ⊆ columnBox (-2) 5, ∀ z ∈ G₀.1.image, b z ∈ W ↔ z ∈ Θ '' W)
    (hgerm : ∀ z ∈ G₀.1.image, z ∈ Θ '' columnBox (-2) 5 → Θ ∘ b =ᶠ[𝓝 z] id)
    (hG₁ : RibbonPicture.ofGraph G₁.1 = (RibbonPicture.ofGraph G₀.1).map b)
    (hrow : IsStraightRow (RibbonPicture.ofGraph G₁.1) t x (-2) 5)
    (hT : (RibbonPicture.ofGraph G₀.1).map F = RibbonPicture.ofGraph T) :
    ∃ P, IsDrawing P (SlicedTangle.id t) ∧
      (RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' columnBox 2 4) =
        P.map (F ∘ Θ ∘ heightShift 3) := by
  set V : Set E3 := columnBox 2 4
  have hV : V ⊆ columnBox (-2) 5 := columnBox_subset (by norm_num) (by norm_num)
  set Q := (RibbonPicture.ofGraph G₀.1).restrict (Θ '' V)
  set R := (RibbonPicture.ofGraph G₁.1).restrict V
  have hrowV : IsStraightRow (RibbonPicture.ofGraph G₁.1) t x 2 4 :=
    hrow.mono (by norm_num) (by norm_num)
  have hR : R = Q.map b := by
    rw [show R = _ from congrArg (RibbonPicture.restrict · V) hG₁, RibbonPicture.restrict_map]
    exact congrArg _ (RibbonPicture.restrict_congr _ fun z hz =>
      hmem V hV z (RibbonPicture.points_ofGraph G₀.1 ▸ hz))
  have hcoupons : Q.coupons = ∅ := by
    have h : (Q.map b : SpacePicture _ _).coupons = ∅ := hR ▸ hrowV.coupons
    exact image_eq_empty.1 h
  have hQ : ∀ z ∈ Q.points, z ∈ G₀.1.image ∧ z ∈ Θ '' columnBox (-2) 5 := fun z hz => by
    refine ⟨RibbonPicture.points_ofGraph G₀.1 ▸ RibbonPicture.points_restrict_subset _ _ hz, ?_⟩
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · exact image_mono hV hd.2
    · simp [hcoupons] at hz
  have hTV : (RibbonPicture.ofGraph T).restrict ((F ∘ Θ) '' V) = Q.map F := by
    rw [← hT, RibbonPicture.restrict_map]
    refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
    rw [RibbonPicture.points_ofGraph] at hz
    refine ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, hF (hΘK u) (hGK hz) e⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, ?_⟩⟩
    exact congrArg F e
  have hsd : ∀ h : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (heightShift h) := fun h =>
    (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
  have hFΘ : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) (F ∘ Θ) z := fun z =>
    (hFd _ (hΘK z)).comp z (hΘ z).mdifferentiableAt
  refine ⟨R.map (heightShift (-3)), ?_, ?_⟩
  · have hP : R.map (heightShift (-3)) = (((RibbonPicture.ofGraph G₁.1).map (heightShift (-3)) :
        SpacePicture _ _)).restrict closedBox := by
      rw [RibbonPicture.restrict_map, closedBox_eq_columnBox, heightShift_preimage_columnBox]
      norm_num
      rfl
    rw [hP]
    refine ((hrowV.map_heightShift (-3)).mono (by norm_num) (by norm_num)).isDrawing_id ?_
    rw [← hP]
    exact (hrowV.isOfArcs (by norm_num)).map (contDiff_axisAffine _ _).contMDiff
      fun v w e => PiLp.ext fun i => by
        have := congrArg (fun z : E3 => z i) e
        fin_cases i <;> simpa [heightShift] using this
  · rw [hTV]
    have hPR : ((R.map (heightShift (-3)) : SpacePicture _ _).map (heightShift 3) :
        SpacePicture _ _) = R := by
      have := map_heightShift_heightShift R (-3)
      rwa [neg_neg] at this
    have hdirR : ∀ d ∈ (R.map (heightShift (-3)) : SpacePicture _ _).ribbons,
        d.direction.proj = d.framed.proj := by
      rintro _ ⟨d, hd, rfl⟩
      exact congrArg (heightShift (-3)) (RibbonPicture.direction_proj G₁.1 d hd.1)
    rw [← RibbonPicture.map_map_of_eventuallyEq (g := heightShift 3) (f := F ∘ Θ)
      (k := F ∘ Θ ∘ heightShift 3) hdirR (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z _ => hsd 3 z) (fun z _ => hFΘ _), hPR, hR,
      RibbonPicture.map_map_of_eventuallyEq (g := b) (f := F ∘ Θ) (k := F)
        (P := Q) (fun d (hd : d ∈ Q.ribbons) => RibbonPicture.direction_proj G₀.1 d hd.1)
        (fun z hz => (hgerm z (hQ z hz).1 (hQ z hz).2).mono fun y hy => congrArg F hy)
        (fun z _ => (hb z).mdifferentiableAt) (fun z _ => hFΘ _)]

end Canon.SpaceRibbonGraph

end
