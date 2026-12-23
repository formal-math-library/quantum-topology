import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalReparam

/-!
# Horizontal composites of cylinders

The cylinders over two composable bordisms glue to the cylinder over their composite, and so
mapping cylinders glue to mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d} (W : Bordism X Y) (V : Bordism Y Z)

/-- The map from the glued cylinders to the cylinder over the composite. -/
def cylinderGlueMap : ((refl W).hgluing (refl V)).Space → (W.gluing V).Space × Icc (0 : ℝ) 1 :=
  ((refl W).hgluing (refl V)).desc (fun p ↦ ((W.gluing V).inl p.1, p.2))
    (fun p ↦ ((W.gluing V).inr p.1, p.2))
    fun u ↦ Prod.ext ((W.gluing V).inl_collar_zero u.1) rfl

/-- Along the seam the map exchanges the height and the coordinate across the seam. -/
theorem cylinderGlueMap_seam (q : (Y.carrier × Icc (0 : ℝ) 1) × ℝ) :
    cylinderGlueMap W V (((refl W).hgluing (refl V)).seam q) =
      ((W.gluing V).seam (q.1.1, q.2), q.1.2) := by
  rcases le_total q.2 0 with h | h
  · rw [((refl W).hgluing (refl V)).seam_of_nonpos h]
    exact Prod.ext ((W.gluing V).seam_of_nonpos (p := (q.1.1, q.2)) h).symm rfl
  · rw [((refl W).hgluing (refl V)).seam_of_nonneg h]
    exact Prod.ext ((W.gluing V).seam_of_nonneg (p := (q.1.1, q.2)) h).symm rfl

/-- A point of the first cylinder off the common side lies over a point off the seam. -/
theorem mem_away₁_of_refl {p : W.carrier × Icc (0 : ℝ) 1}
    (hp : p ∈ ((refl W).hgluing (refl V)).away₁) : p.1 ∈ (W.gluing V).away₁ :=
  fun ⟨y, hy⟩ ↦ hp ⟨(y, p.2), Prod.ext hy rfl⟩

/-- A point of the second cylinder off the common side lies over a point off the seam. -/
theorem mem_away₂_of_refl {p : V.carrier × Icc (0 : ℝ) 1}
    (hp : p ∈ ((refl W).hgluing (refl V)).away₂) : p.1 ∈ (W.gluing V).away₂ :=
  fun ⟨y, hy⟩ ↦ hp ⟨(y, p.2), Prod.ext hy rfl⟩

/-- The map from the glued cylinders is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderGlueMap :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (cylinderGlueMap W V) := by
  intro z
  rcases ((refl W).hgluing (refl V)).exists_away_or_zero z with
    ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨u, rfl⟩
  · exact (((refl W).hgluing (refl V)).isLocalDiffeomorphAt_inl hp).of_comp_right
      (((W.gluing V).isLocalDiffeomorphAt_inl (mem_away₁_of_refl W V hp)).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph p.2))
  · exact (((refl W).hgluing (refl V)).isLocalDiffeomorphAt_inr hp).of_comp_right
      (((W.gluing V).isLocalDiffeomorphAt_inr (mem_away₂_of_refl W V hp)).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph p.2))
  · let S : ((Y.carrier × Icc (0 : ℝ) 1) × ℝ) ≃ₘ^∞⟮(collarModel d).prod 𝓘(ℝ),
        ((𝓡 d).prod 𝓘(ℝ)).prod (𝓡∂ 1)⟯ ((Y.carrier × ℝ) × Icc (0 : ℝ) 1) :=
      { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
        invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
          (contMDiff_snd.comp contMDiff_fst)
        contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
          (contMDiff_snd.comp contMDiff_fst) }
    exact (((refl W).hgluing (refl V)).isLocalDiffeomorph_seam (u, 0)).of_comp_right
      (IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (K := cornerModel d)
          (P := (W.gluing V).Space × Icc (0 : ℝ) 1) (S.isLocalDiffeomorph (u, 0))
          (((W.gluing V).isLocalDiffeomorph_seam (u.1, 0)).prodMap
            ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph u.2)))
        (Eventually.of_forall fun q ↦ cylinderGlueMap_seam W V q))

/-- The inverse map. -/
def cylinderGlueInv (p : (W.gluing V).Space × Icc (0 : ℝ) 1) :
    ((refl W).hgluing (refl V)).Space :=
  (W.gluing V).desc (fun w ↦ ((refl W).hgluing (refl V)).inl (w, p.2))
    (fun v ↦ ((refl W).hgluing (refl V)).inr (v, p.2))
    (fun y ↦ ((refl W).hgluing (refl V)).inl_collar_zero (y, p.2)) p.1

/-- The map from the glued cylinders is bijective. -/
theorem bijective_cylinderGlueMap : Bijective (cylinderGlueMap W V) := by
  refine ⟨LeftInverse.injective (g := cylinderGlueInv W V) fun z ↦ ?_,
    RightInverse.surjective (g := cylinderGlueInv W V) fun p ↦ ?_⟩
  · rcases ((refl W).hgluing (refl V)).exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rfl
  · obtain ⟨q, t⟩ := p
    rcases (W.gluing V).exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨v, rfl⟩ <;> rfl

/-- The cylinders over two bordisms glue to the cylinder over their composite. -/
theorem refl_hcomp_refl : IsEquivalent ((refl W).hcomp (refl V)) (refl (W.comp V)) := by
  have hF := isLocalDiffeomorph_cylinderGlueMap W V
  refine ⟨hF.diffeomorphOfBijective (bijective_cylinderGlueMap W V), ?_,
    fun q ↦ ?_, fun q ↦ ?_, fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
  · refine ((refl W).hgluing (refl V)).isOrientationPreserving_of_away
      (hc₁ := (refl W).isOrientationPreserving_outSide)
      (hc₂ := (refl V).isOrientationReversing_inSide) hF (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · exact PreservesOrientationAt.prodMap (I' := collarModel d) (f := (W.gluing V).inl) (g := id)
        ((W.gluing V).preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ V)
          (hc₂ := W.isOrientationReversing_gluing₂ V) (mem_away₁_of_refl W V hp))
        (preservesOrientationAt_id p.2)
        (((W.gluing V).isLocalDiffeomorphAt_inl
          (mem_away₁_of_refl W V hp)).mdifferentiableAt (by simp)) mdifferentiableAt_id
    · exact PreservesOrientationAt.prodMap (I' := collarModel d) (f := (W.gluing V).inr) (g := id)
        ((W.gluing V).preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ V)
          (hc₂ := W.isOrientationReversing_gluing₂ V) (mem_away₂_of_refl W V hp))
        (preservesOrientationAt_id p.2)
        (((W.gluing V).isLocalDiffeomorphAt_inr
          (mem_away₂_of_refl W V hp)).mdifferentiableAt (by simp)) mdifferentiableAt_id
  · filter_upwards [Bordism.eventually_halfLineCoord_lt q
      (show 0 < (botFace (refl W) (refl V)).width / 8 by
        linarith [(botFace (refl W) (refl V)).width_pos])] with p hp
    obtain ⟨b, s⟩ := p
    rcases (W.gluing V).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (cylinderGlueMap W V)
        ((botFace (refl W) (refl V)).collar_inl_of_le (a := w) hp.le)
    · exact congrArg (cylinderGlueMap W V)
        ((botFace (refl W) (refl V)).collar_inr_of_le (b := v) hp.le)
  · filter_upwards [Bordism.eventually_halfLineCoord_lt q
      (show 0 < (topFace (refl W) (refl V)).width / 8 by
        linarith [(topFace (refl W) (refl V)).width_pos])] with p hp
    obtain ⟨b, s⟩ := p
    rcases (W.gluing V).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (cylinderGlueMap W V)
        ((topFace (refl W) (refl V)).collar_inl_of_le (a := w) hp.le)
    · exact congrArg (cylinderGlueMap W V)
        ((topFace (refl W) (refl V)).collar_inr_of_le (b := v) hp.le)

variable {W V}

/-- Mapping cylinders glue to the mapping cylinder of the glued diffeomorphism. -/
theorem mappingCylinder_hcomp {W' : Bordism X Y} {V' : Bordism Y Z} (φ : Bordism.Iso W W')
    (ψ : Bordism.Iso V V') :
    IsEquivalent ((mappingCylinder_o φ).hcomp (mappingCylinder_o ψ))
      (mappingCylinder_o (φ.comp ψ)) :=
  ((hcomp_congr (mappingCylinder_eq_postcomp φ) (mappingCylinder_eq_postcomp ψ)).trans
    (hcomp_postcomp (refl W) (refl V) φ ψ)).trans
      ((postcomp_congr (φ.comp ψ) (refl_hcomp_refl W V)).trans
        (mappingCylinder_eq_postcomp (φ.comp ψ)).symm)

end Canon.CornerBordism
