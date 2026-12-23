/-
The exchange of a handle and a reversed handle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.BackForthFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Figure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.ExtendedDiscs

/-!
# The exchange square

Let two pairs of circles of a surface be glued in both orders, so that the gluing maps commute.
A reversed handle of the first pair followed by a handle of the second is then, up to the changes
of model, a handle of the second pair followed by a reversed handle of the first.

## Main results

* `BordismPresentation.ModularFunctor.IsCohandle.exchange`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open RibbonGraphB Metric Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X : SmoothModel U} {X₁ Y₁ : SmoothModel S₁}
  {X₂ Y₂ : SmoothModel S₂} {Y : SmoothModel T} {lU : U.index → C} {l₁ : S₁.index → C}
  {l₂ : S₂.index → C} {l : T.index → C} {V V' P P' : C}
  {E : RibbonDiagramB C (.of (V', false)) (.of (V, true))}
  {E' : RibbonDiagramB C (.of (P, true)) (.of (P', false))}
  {W₁ : DecoratedCobordism (Y₁.decorate l₁) (X.decorate lU)}
  {W₂ : DecoratedCobordism (X.decorate lU) (Y₂.decorate l₂)}
  {W₁₂ : DecoratedCobordism (X₁.decorate l₁) (Y.decorate l)}
  {W₂₁ : DecoratedCobordism (Y.decorate l) (X₂.decorate l₂)}

/-- **Exchange.**  A reversed handle followed by a handle of another pair is that handle followed
by that reversed handle. -/
theorem IsCohandle.exchange (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ U.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (hb : G₁.keep b₁ = b) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a) (hc : G₂.keep c₂ = c)
    (h₁ : IsCohandle G₁ X Y₁ E W₁) (h₂ : IsHandle G₂ X Y₂ E' W₂)
    (h₁₂ : IsHandle G₁₂ X₁ Y E' W₁₂) (h₂₁ : IsCohandle G₂₁ X₂ Y E W₂₁) :
    cylinderMor Y₁ X₁ (Morphism.id S₁) l₁ ≫
        Cob.homMk (S := (⟨X₁.decorate l₁⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W₁₂
            h₁₂.isAdmissible ≫
          Cob.homMk (T := ⟨X₂.decorate l₂⟩) W₂₁ h₂₁.isAdmissible =
      (Cob.homMk (S := (⟨Y₁.decorate l₁⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lU⟩) W₁
            h₁.isAdmissible ≫
          Cob.homMk (T := ⟨Y₂.decorate l₂⟩) W₂ h₂.isAdmissible) ≫
        cylinderMor Y₂ X₂ (Morphism.id S₂) l₂ := by
  obtain ⟨dS, A, hdS, hA⟩ := exists_cylinder_represents Y₁ X₁
    ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ (Morphism.id S₁).weight l₁
  obtain ⟨eS, B, heS, hB⟩ := exists_cylinder_represents Y₂ X₂
    ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ (Morphism.id S₂).weight l₂
  rw [cylinderMor_eq_homMk (Morphism.id S₁) l₁ rfl hdS hA,
    cylinderMor_eq_homMk (Morphism.id S₂) l₂ rfl heS hB]
  have ad₁ := h₁.isAdmissible
  have ad₂ := h₂.isAdmissible
  have ad₁₂ := h₁₂.isAdmissible
  have ad₂₁ := h₂₁.isAdmissible
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing W₁ W₂
  obtain ⟨Z', hZ'⟩ := DecoratedCobordism.exists_isGluing W₁₂ W₂₁
  refine (congrArg (fun M => Cob.homMk A hA.isAdmissible ≫ M)
    (Cob.homMk_comp ad₁₂ ad₂₁ (hZ'.isAdmissible ad₁₂ ad₂₁) hZ')).trans
    (Eq.trans ?_ (congrArg (fun M => M ≫ Cob.homMk B hB.isAdmissible)
      (Cob.homMk_comp ad₁ ad₂ (hZ.isAdmissible ad₁ ad₂) hZ)).symm)
  have hL := h₁.carriesLagrangians.isGluing h₂.carriesLagrangians hZ
  have hL' := h₁₂.carriesLagrangians.isGluing h₂₁.carriesLagrangians hZ'
  have hwZ := h₁.carriesLagrangians.weight_isGluing_left hZ
  have hwZ' := h₁₂.carriesLagrangians.weight_isGluing_left hZ'
  obtain ⟨hV, hV', hl₁, hw₁, p₁, hp₁, hfig₁⟩ := h₁
  obtain ⟨hP, hP', hl₂, hw₂, p₂, hp₂, hfig₂⟩ := h₂
  obtain ⟨hP₁, hP₁', hl₁₂, hw₁₂, q₁, hq₁, hfig₁₂⟩ := h₁₂
  obtain ⟨hV₂, hV₂', hl₂₁, hw₂₁, q₂, hq₂, hfig₂₁⟩ := h₂₁
  obtain ⟨k₁, k₂, hg, hsupp, hfst, hsnd, -⟩ := hZ
  obtain ⟨j₁, j₂, hg', hsupp', hfst', hsnd', -⟩ := hZ'
  obtain ⟨D, hD, hDe, hdisj⟩ := exists_extendedDiscs U
  have h : ExchangeData G₁ G₁₂ G₂ G₂₁ D (B₁ := BordismB.reverse W₁.toBordismB)
      (B₂ := W₂.toBordismB) (B₁₂ := W₁₂.toBordismB)
      (B₂₁ := BordismB.reverse W₂₁.toBordismB) k₁ k₂ j₁ j₂ p₁ p₂ q₁ q₂ (1 / 4) :=
    ⟨hD, hDe, hdisj, hkeep, hfun, hb, hd, ha, hc, isGluing_reverse_reverse_left hg,
      isGluing_reverse_reverse_right hg', hp₁, hp₂, hq₁, hq₂⟩
  obtain ⟨F, hF⟩ := h.exists_homeomorph
  have hfigZ := figure_backForth hkeep hb hd ha hc hV hV' hP hP' hp₁ hfig₁ hp₂ hfig₂ hg hsupp
    hfst hsnd
  have hfigZ' := figure_handle_cohandle hq₁ hfig₁₂ hq₂ hfig₂₁ hP₁ hP₁' hV₂ hV₂' hl₁₂ hl₂₁ hg'
    hsupp' hfst' hsnd'
  obtain ⟨hregF, hmapF⟩ := h.map_figure (F := F) hF
    (fun i p hp => regular_backForthLine hg hp₁ hp₂ i hp)
    (fun k p hp => regular_crossLine hg' hq₁ hq₂ k hp)
    (fun k => lU (G₁.keep (G₁₂.keep k))) E E' hfigZ
  refine homMk_square_of_homeomorph _ _ hL hL' hdS.preserves (hdS.image_marks l₁) heS.preserves
    (heS.image_marks l₂) F ?_ ?_ ?_ ?_ ?_ hA hB ?_
  · rw [SmoothModel.image_pt_marks]
    obtain ⟨δ, hδ, hnear⟩ := h.apply_inCollar hF
    refine hdS.isEndMatched (fun x => ?_) hp₁.radius_pos hp₁.radius_le hδ hnear
    obtain ⟨w, rfl⟩ := Y₁.homeo.surjective x
    show F (Z.toBordismB.inEnd (Y₁.homeo w)) = Z'.toBordismB.inEnd (X₁.homeo (Y₁.homeo.symm
      (Y₁.homeo w)))
    rw [Y₁.homeo.symm_apply_apply]
    exact h.apply_inEnd hF w
  · rw [SmoothModel.image_pt_marks]
    obtain ⟨δ, hδ, hnear⟩ := h.apply_outCollar hF
    refine heS.isEndMatched (fun x => ?_) hp₁.radius_pos hp₁.radius_le hδ hnear
    obtain ⟨w, rfl⟩ := Y₂.homeo.surjective x
    show F (Z.toBordismB.outEnd (Y₂.homeo w)) = Z'.toBordismB.outEnd (X₂.homeo (Y₂.homeo.symm
      (Y₂.homeo w)))
    rw [Y₂.homeo.symm_apply_apply]
    exact h.apply_outEnd hF w
  · intro x hx hi
    rcases hx with (hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
    · rw [CobordismGraph.iUnion_chart_image_support_eq] at hx
      exact hregF x hx
    all_goals
      refine absurd hi ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_)
      show _ ∈ (𝓡∂ (2 + 1)).boundary Z.toBordismB.carrier
      rw [← Z.toBordismB.range_boundaryMap]
      simp [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd]
  · rw [hmapF, hfigZ']
    refine congrArg (fun A : Set _ => (((A ∪ _) ∪ _, ∅) : BordismFigure C _) ⊔ _ ⊔ _)
      (iUnion_congr fun k => ?_)
    rw [(hl₁ _).trans (hl₁₂ k)]
    rfl
  · intro x hx
    rcases (hg.range_union ▸ mem_univ x : x ∈ range k₁ ∪ range k₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨y, hy⟩ := hp₁.exists_outEnd_mem_connectedComponent w
      exact disjoint_left.1 hx (hg.continuous_left.image_connectedComponent_subset w
        (mem_image_of_mem k₁ hy)) (Or.inl ⟨y, (hg.apply_inEnd y).symm⟩)
    · obtain ⟨y, hy⟩ := hp₂.exists_outEnd_mem_connectedComponent w
      exact disjoint_left.1 hx (hg.continuous_right.image_connectedComponent_subset w
        (mem_image_of_mem k₂ hy)) (Or.inr ⟨y, (hg.apply_outEnd y).symm⟩)
  · rw [hwZ, hwZ', hw₁, hw₂, hw₁₂, hw₂₁]
    rfl

end BordismPresentation.ModularFunctor

end
