import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CollarGluing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong

/-!
# A composite in space

Two decorated cobordisms lie in space, meet only in their common surface, and their collars there
are the two sides of one smooth map of the surface times the line. Then their gluing along the
collars lies in space as the union of the two: by a positive smooth injective immersion extending
the two maps, along which its graph covers what the two graphs cover.

## Main results

* `Canon.DecoratedCobordism.IsCollarGluing.exists_inSpace`;
* `Canon.DecoratedCobordism.IsCollarGluing.picture_inSpace`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism.IsCollarGluing

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}
  {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U} {C : DecoratedCobordism S U}
  {φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
  {ι₁ : M₁.Carrier → EuclideanSpace ℝ (Fin 3)} {ι₂ : M₂.Carrier → EuclideanSpace ℝ (Fin 3)}

/-- A gluing along collars of two cobordisms in space that fit smoothly along their common
surface lies in space as their union. -/
theorem exists_inSpace (hC : IsCollarGluing M₁ M₂ C φ)
    (hι₁ : ContMDiff (collarModel 2) (𝓡 3) ∞ ι₁) (hi₁ : Injective ι₁)
    (hd₁ : ∀ p, Injective (differential (collarModel 2) (𝓡 3) ι₁ p))
    (ho₁ : IsOrientationPreserving M₁.bordism.orientation (standardOrientation 3) ι₁)
    (hι₂ : ContMDiff (collarModel 2) (𝓡 3) ∞ ι₂) (hi₂ : Injective ι₂)
    (hd₂ : ∀ p, Injective (differential (collarModel 2) (𝓡 3) ι₂ p))
    (ho₂ : IsOrientationPreserving M₂.bordism.orientation (standardOrientation 3) ι₂)
    (hmeet : ∀ p q, ι₁ p = ι₂ q → ∃ y, p = M₁.bordism.outFace y)
    {σ : T.surface.carrier × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ y, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ (y, 0))
    (hσ₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ι₁ (M₁.bordism.outCollar p) = σ (p.1, -halfLineCoord p.2))
    (hσ₂ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ι₂ (M₂.bordism.inCollar p) = σ (p.1, halfLineCoord p.2)) :
    ∃ ι : C.Carrier → EuclideanSpace ℝ (Fin 3),
      (∀ p, ι (φ ((M₁.bordism.gluing M₂.bordism).inl p)) = ι₁ p) ∧
      (∀ q, ι (φ ((M₁.bordism.gluing M₂.bordism).inr q)) = ι₂ q) ∧
      ContMDiff (collarModel 2) (𝓡 3) ∞ ι ∧ Injective ι ∧
      (∀ x, Injective (differential (collarModel 2) (𝓡 3) ι x)) ∧
      IsOrientationPreserving C.bordism.orientation (standardOrientation 3) ι ∧
      range ι = range ι₁ ∪ range ι₂ := by
  set G := M₁.bordism.gluing M₂.bordism
  have hface : ∀ y, ι₁ (G.collar₁ (y, 0)) = ι₂ (G.collar₂ (y, 0)) := fun y ↦ by
    show ι₁ (M₁.bordism.outCollar (y, 0)) = ι₂ (M₂.bordism.inCollar (y, 0))
    rw [(hσ₁ y).self_of_nhds, (hσ₂ y).self_of_nhds, halfLineCoord_zero, neg_zero]
  let d := G.desc ι₁ ι₂ hface
  -- near the seam the two maps are one
  have hseam : ∀ y, d ∘ G.seam =ᶠ[𝓝 (y, (0 : ℝ))] σ := fun y ↦ by
    have h0 : halfLineMk 0 = (0 : EuclideanHalfSpace 1) := halfLineMk_of_nonpos le_rfl
    have hpos : Tendsto (fun p : T.surface.carrier × ℝ ↦ (p.1, halfLineMk p.2)) (𝓝 (y, 0))
        (𝓝 (y, 0)) := by
      have h : Continuous fun p : T.surface.carrier × ℝ ↦ (p.1, halfLineMk p.2) :=
        continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)
      simpa only [h0] using h.tendsto (y, 0)
    have hneg : Tendsto (fun p : T.surface.carrier × ℝ ↦ (p.1, halfLineMk (-p.2))) (𝓝 (y, 0))
        (𝓝 (y, 0)) := by
      have h : Continuous fun p : T.surface.carrier × ℝ ↦ (p.1, halfLineMk (-p.2)) :=
        continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd.neg)
      simpa only [neg_zero, h0] using h.tendsto (y, 0)
    filter_upwards [hneg.eventually (hσ₁ y), hpos.eventually (hσ₂ y)] with p h₁ h₂
    rcases le_total p.2 0 with h | h
    · show d (G.seam p) = σ p
      rw [G.seam_of_nonpos h, show d (G.inl _) = ι₁ _ from rfl]
      refine h₁.trans ?_
      rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 h), neg_neg]
    · show d (G.seam p) = σ p
      rw [G.seam_of_nonneg h, show d (G.inr _) = ι₂ _ from rfl]
      refine h₂.trans ?_
      rw [halfLineCoord_mk, max_eq_left h]
  have hd : ContMDiff (collarModel 2) (𝓡 3) ∞ d := fun p ↦ by
    rcases CollarGluing.exists_away_or_zero G p with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).contMDiffAt_comp_iff_o.1 (hι₁ w)
    · exact (G.isLocalDiffeomorphAt_inr hw).contMDiffAt_comp_iff_o.1 (hι₂ w)
    · exact (G.isLocalDiffeomorph_seam (y, 0)).contMDiffAt_comp_iff_o.1
        ((hσ y).congr_of_eventuallyEq (hseam y))
  let ι := d ∘ φ.symm
  have hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι := hd.comp φ.symm.contMDiff
  have hl : ∀ p, ι (φ (G.inl p)) = ι₁ p := fun p ↦ congrArg d (φ.symm_apply_apply _)
  have hr : ∀ q, ι (φ (G.inr q)) = ι₂ q := fun q ↦ congrArg d (φ.symm_apply_apply _)
  have hel : ι ∘ (φ ∘ G.inl) = ι₁ := funext hl
  have her : ι ∘ (φ ∘ G.inr) = ι₂ := funext hr
  have hcases : ∀ x, (∃ p, φ (G.inl p) = x) ∨ ∃ q, φ (G.inr q) = x := fun x ↦
    (G.exists_inl_or_inr (φ.symm x)).imp
      (fun ⟨p, hp⟩ ↦ ⟨p, (congrArg φ hp).trans (φ.apply_symm_apply x)⟩)
      fun ⟨q, hq⟩ ↦ ⟨q, (congrArg φ hq).trans (φ.apply_symm_apply x)⟩
  have hmid : ∀ p q, ι₁ p = ι₂ q → φ (G.inl p) = φ (G.inr q) := fun p q h ↦ by
    obtain ⟨y, rfl⟩ := hmeet p q h
    obtain rfl : q = M₂.bordism.inFace y := hi₂ (h.symm.trans (hface y))
    exact congrArg φ (G.inl_collar_zero y)
  have hpos : IsOrientationPreserving C.bordism.orientation (standardOrientation 3) ι := by
    intro x
    rcases hcases x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact PreservesOrientationAt.of_comp_right (f := φ ∘ G.inl) (g := ι)
        (hC.isOrientationPreserving_left p)
        (hel.symm ▸ ho₁ p) (hι.mdifferentiableAt (by simp))
        ((contMDiff_left φ).mdifferentiableAt (by simp))
    · exact PreservesOrientationAt.of_comp_right (f := φ ∘ G.inr) (g := ι)
        (hC.isOrientationPreserving_right q)
        (her.symm ▸ ho₂ q) (hι.mdifferentiableAt (by simp))
        ((contMDiff_right φ).mdifferentiableAt (by simp))
  have himm : ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
      (j : M → C.Carrier) (a : M), MDifferentiableAt (collarModel 2) (collarModel 2) j a →
      Bijective (differential (collarModel 2) (collarModel 2) j a) →
      Injective (differential (collarModel 2) (𝓡 3) (ι ∘ j) a) →
      Injective (differential (collarModel 2) (𝓡 3) ι (j a)) :=
    fun M _ _ j a hj hb h u v e ↦ by
      obtain ⟨u, rfl⟩ := hb.2 u
      obtain ⟨v, rfl⟩ := hb.2 v
      rw [differential_comp (hι.mdifferentiableAt (by simp)) hj] at h
      exact congrArg _ (h e)
  refine ⟨ι, hl, hr, hι, fun a b h ↦ ?_, fun x ↦ ?_, hpos, ?_⟩
  · rcases hcases a with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hcases b with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrArg _ (congrArg _ (hi₁ ((hl p).symm.trans (h.trans (hl q)))))
    · exact hmid p q ((hl p).symm.trans (h.trans (hr q)))
    · exact (hmid q p ((hl q).symm.trans (h.symm.trans (hr p)))).symm
    · exact congrArg _ (congrArg _ (hi₂ ((hr p).symm.trans (h.trans (hr q)))))
  · rcases hcases x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact himm _ (φ ∘ G.inl) p ((contMDiff_left φ).mdifferentiableAt (by simp))
        (PreservesOrientation.bijective (hC.isOrientationPreserving_left p)) (hel.symm ▸ hd₁ p)
    · exact himm _ (φ ∘ G.inr) q ((contMDiff_right φ).mdifferentiableAt (by simp))
        (PreservesOrientation.bijective (hC.isOrientationPreserving_right q)) (her.symm ▸ hd₂ q)
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      rcases hcases x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      exacts [Or.inl ⟨p, (hl p).symm⟩, Or.inr ⟨q, (hr q).symm⟩]
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, hl p⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, hr q⟩

/-- Along a map of a gluing into space that extends the maps of the halves the graph covers what
the graphs of the halves cover. -/
theorem picture_inSpace (hC : IsCollarGluing M₁ M₂ C φ) {ι : C.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : MDifferentiable (collarModel 2) (𝓡 3) ι)
    (hl : ∀ p, ι (φ ((M₁.bordism.gluing M₂.bordism).inl p)) = ι₁ p)
    (hr : ∀ q, ι (φ ((M₁.bordism.gluing M₂.bordism).inr q)) = ι₂ q) :
    ι '' C.graph.image = ι₁ '' M₁.graph.image ∪ ι₂ '' M₂.graph.image ∧
      C.graph.couponsAlong ι = M₁.graph.couponsAlong ι₁ ∪ M₂.graph.couponsAlong ι₂ ∧
      C.graph.strandsAlong (𝓡 3) ι univ =
        M₁.graph.strandsAlong (𝓡 3) ι₁ univ ∪ M₂.graph.strandsAlong (𝓡 3) ι₂ univ := by
  obtain rfl : ι ∘ (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) = ι₁ := funext hl
  obtain rfl : ι ∘ (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) = ι₂ := funext hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [hC.image, image_union, image_image, comp_apply]
  · rw [show C.graph.couponsAlong ι = C.graph.couponsAlong (ι ∘ id) from rfl,
      EmbeddedRibbonGraph.couponsAlong_comp, hC.coupons, image_union,
      ← EmbeddedRibbonGraph.couponsAlong_comp, ← EmbeddedRibbonGraph.couponsAlong_comp]
  · rw [show C.graph.strandsAlong (𝓡 3) ι univ = C.graph.strandsAlong (𝓡 3) (ι ∘ id) univ from rfl,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨mdifferentiableAt_id, hι _⟩,
      hC.strands, image_union,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨(contMDiff_left φ).mdifferentiableAt (by simp), hι _⟩,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨(contMDiff_right φ).mdifferentiableAt (by simp), hι _⟩]

end Canon.DecoratedCobordism.IsCollarGluing

end
