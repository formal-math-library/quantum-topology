import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.TQFT.Bordism

/-!
# The two halves of a composite of bordisms

Each of two bordisms of surfaces goes smoothly into their composite, preserving orientation, also
along the common boundary.

## Main results

* `Canon.Bordism.contMDiff_gluing_inl`, `Canon.Bordism.contMDiff_gluing_inr`;
* `Canon.Bordism.isOrientationPreserving_gluing_inl`,
  `Canon.Bordism.isOrientationPreserving_gluing_inr`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

namespace Bordism

variable {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y) (W' : Bordism Y Z)

/-- The first bordism goes smoothly into the composite. -/
theorem contMDiff_gluing_inl :
    ContMDiff (collarModel 2) (collarModel 2) ∞ (W.gluing W').inl := fun w => by
  set G := W.gluing W'
  by_cases hw : w ∈ G.away₁
  · exact (G.isLocalDiffeomorphAt_inl hw).contMDiffAt
  · obtain ⟨y, rfl⟩ := not_not.1 hw
    refine (G.isLocalDiffeomorph₁ (y, 0)).contMDiffAt_comp_iff_o.1 ?_
    rw [show G.inl ∘ G.collar₁ = G.seam ∘ Prod.map id (fun s => -halfLineCoord s) from
      funext fun p => G.inl_collar₁ p.1 p.2]
    exact (G.isLocalDiffeomorph_seam.contMDiff.comp (contMDiff_id.prodMap
      ((contDiff_neg (n := ∞)).contMDiff.comp contMDiff_halfLineCoord))) _

/-- The first bordism goes into the composite preserving orientation, on its boundary too. -/
theorem isOrientationPreserving_gluing_inl :
    IsOrientationPreserving W.orientation (W.comp W').orientation (W.gluing W').inl := fun w => by
  set G := W.gluing W'
  by_cases hw : w ∈ G.away₁
  · exact G.preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ W')
      (hc₂ := W.isOrientationReversing_gluing₂ W') hw
  obtain ⟨y, rfl⟩ := not_not.1 hw
  have hG := W.contMDiff_gluing_inl W'
  have hflip : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : Y.carrier → Y.carrier) fun s : ℝ => -s) :=
    (Diffeomorph.refl (𝓡 2) Y.carrier ∞).isLocalDiffeomorph.prodMap
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph
  have hbij : ∀ p,
      Bijective (differential (collarModel 2) (collarModel 2) (G.inl ∘ G.collar₁) p) := fun p => by
    have h := PreservesOrientation.bijective
      (((isOrientationPreserving_id Y.orientation).prodMap isOrientationPreserving_halfLineCoord
        mdifferentiable_id (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))) p)
    have hd : MDifferentiableAt (collarModel 2) ((𝓡 2).prod 𝓘(ℝ))
        (Prod.map id halfLineCoord : Y.Collar → Y.carrier × ℝ) p :=
      mdifferentiableAt_id.prodMap
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)
    rw [show G.inl ∘ G.collar₁ = (G.seam ∘ Prod.map id fun s : ℝ => -s) ∘ Prod.map id halfLineCoord
        from funext fun q => G.inl_collar₁ q.1 q.2,
      differential_comp (((G.isLocalDiffeomorph_seam _).mdifferentiableAt (by simp)).comp _
        ((hflip _).mdifferentiableAt (by simp))) hd,
      differential_comp ((G.isLocalDiffeomorph_seam _).mdifferentiableAt (by simp))
        ((hflip _).mdifferentiableAt (by simp))]
    exact ((bijective_differential (G.isLocalDiffeomorph_seam _) (by simp)).comp
      (bijective_differential (hflip _) (by simp))).comp h
  have h1 : PreservesOrientationAt (-Y.collarOrientation) (W.comp W').orientation
      (G.inl ∘ G.collar₁) (y, halfLineMk 1) := by
    have ha : G.collar₁ (y, halfLineMk 1) ∈ G.away₁ := G.collar₁_mem_away₁ (by simp)
    exact (G.preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ W')
      (hc₂ := W.isOrientationReversing_gluing₂ W') ha).comp (W.isOrientationPreserving_gluing₁ W' _)
      ((G.isLocalDiffeomorphAt_inl ha).mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorph₁ _).mdifferentiableAt (by simp))
  have h0 : PreservesOrientationAt (-Y.collarOrientation) (W.comp W').orientation
      (G.inl ∘ G.collar₁) (y, 0) :=
    PreservesOrientationAt.of_isPreconnected (isPreconnected_fibre isPreconnected_univ y)
      (fun p _ => ((hG.comp G.isLocalDiffeomorph₁.contMDiff).of_le (by simp)) p)
      (fun p _ => hbij p) ⟨1, trivial, rfl⟩ h1
      ⟨0, trivial, Prod.ext rfl (halfLineMk_of_nonpos le_rfl)⟩
  exact PreservesOrientationAt.of_comp_right (f := G.collar₁)
    (W.isOrientationPreserving_gluing₁ W' _) h0 (hG.mdifferentiableAt (by simp))
    ((G.isLocalDiffeomorph₁ _).mdifferentiableAt (by simp))

/-- The second bordism goes smoothly into the composite. -/
theorem contMDiff_gluing_inr :
    ContMDiff (collarModel 2) (collarModel 2) ∞ (W.gluing W').inr := fun w => by
  set G := W.gluing W'
  by_cases hw : w ∈ G.away₂
  · exact (G.isLocalDiffeomorphAt_inr hw).contMDiffAt
  · obtain ⟨y, rfl⟩ := not_not.1 hw
    refine (G.isLocalDiffeomorph₂ (y, 0)).contMDiffAt_comp_iff_o.1 ?_
    rw [show G.inr ∘ G.collar₂ = G.seam ∘ Prod.map id halfLineCoord from
      funext fun p => G.inr_collar₂ p.1 p.2]
    exact (G.isLocalDiffeomorph_seam.contMDiff.comp
      (contMDiff_id.prodMap contMDiff_halfLineCoord)) _

/-- The second bordism goes into the composite preserving orientation, on its boundary too. -/
theorem isOrientationPreserving_gluing_inr :
    IsOrientationPreserving W'.orientation (W.comp W').orientation (W.gluing W').inr := fun w => by
  set G := W.gluing W'
  by_cases hw : w ∈ G.away₂
  · exact G.preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ W')
      (hc₂ := W.isOrientationReversing_gluing₂ W') hw
  obtain ⟨y, rfl⟩ := not_not.1 hw
  have hG := W.contMDiff_gluing_inr W'
  have hbij : ∀ p,
      Bijective (differential (collarModel 2) (collarModel 2) (G.inr ∘ G.collar₂) p) := fun p => by
    have h := PreservesOrientation.bijective
      (((isOrientationPreserving_id Y.orientation).prodMap isOrientationPreserving_halfLineCoord
        mdifferentiable_id (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))) p)
    have hd : MDifferentiableAt (collarModel 2) ((𝓡 2).prod 𝓘(ℝ))
        (Prod.map id halfLineCoord : Y.Collar → Y.carrier × ℝ) p :=
      mdifferentiableAt_id.prodMap
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)
    rw [show G.inr ∘ G.collar₂ = G.seam ∘ Prod.map id halfLineCoord
        from funext fun q => G.inr_collar₂ q.1 q.2,
      differential_comp ((G.isLocalDiffeomorph_seam _).mdifferentiableAt (by simp)) hd]
    exact (bijective_differential (G.isLocalDiffeomorph_seam _) (by simp)).comp h
  have h1 : PreservesOrientationAt Y.collarOrientation (W.comp W').orientation
      (G.inr ∘ G.collar₂) (y, halfLineMk 1) := by
    have ha : G.collar₂ (y, halfLineMk 1) ∈ G.away₂ := G.collar₂_mem_away₂ (by simp)
    exact (G.preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ W')
      (hc₂ := W.isOrientationReversing_gluing₂ W') ha).comp (W'.isOrientationPreserving_inCollar _)
      ((G.isLocalDiffeomorphAt_inr ha).mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorph₂ _).mdifferentiableAt (by simp))
  have h0 : PreservesOrientationAt Y.collarOrientation (W.comp W').orientation
      (G.inr ∘ G.collar₂) (y, 0) :=
    PreservesOrientationAt.of_isPreconnected (isPreconnected_fibre isPreconnected_univ y)
      (fun p _ => ((hG.comp G.isLocalDiffeomorph₂.contMDiff).of_le (by simp)) p)
      (fun p _ => hbij p) ⟨1, trivial, rfl⟩ h1
      ⟨0, trivial, Prod.ext rfl (halfLineMk_of_nonpos le_rfl)⟩
  exact PreservesOrientationAt.of_comp_right (f := G.collar₂)
    (W'.isOrientationPreserving_inCollar _) h0 (hG.mdifferentiableAt (by simp))
    ((G.isLocalDiffeomorph₂ _).mdifferentiableAt (by simp))

end Bordism

end Canon

end
