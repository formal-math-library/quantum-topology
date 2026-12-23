import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.AbsorptionRight
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut

/-!
# The right unit is natural

The absorptions of the identity cylinder into a collar and into a shrunk collar differ only along
the lines of the collar, so they give the same morphism. With the absorption into the side over
the target this makes the right unit natural in bordisms with corners.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The two pieces of the line over `y` in the bordism with the cylinder glued to its target. -/
def rightUnitFibre (y : Y.carrier) : Set (outGluing W).Space :=
  (range fun r ↦ (outGluing W).inl (W.outCollar (y, r))) ∪
    range fun t ↦ (outGluing W).inr (y, t)

/-- The absorption of the cylinder keeps each line of the outgoing collar. -/
theorem rightUnit_symm_mem_rightUnitFibre (y : Y.carrier) (r : EuclideanHalfSpace 1) :
    (rightUnit W).toDiffeomorph.symm (W.outCollar (y, r)) ∈ rightUnitFibre W y := by
  rcases lt_or_ge (halfLineCoord r) 1 with hr | hr
  · exact Or.inr ⟨intervalFlip (intervalMk r),
      ((outGluing W).absorbMap_collar₁_of_lt_one rfl (y := y) hr).symm⟩
  · exact Or.inl ⟨halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)),
      ((outGluing W).absorbMap_collar₁_of_one_le rfl (y := y) hr).symm⟩

/-- Off the collar the absorption of the cylinder is the inclusion. -/
theorem rightUnit_symm_of_notMem {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (rightUnit W).toDiffeomorph.symm w = (outGluing W).inl w :=
  ((outGluing W).isCylinderGluing_inl rfl).absorbMap_eq_left hw

/-- The unit diffeomorphism carries each line of the glued bordism into the collar line below it. -/
theorem rightUnit_mem_line {y : Y.carrier} {z : (outGluing W).Space}
    (hz : z ∈ rightUnitFibre W y) :
    ∃ r, W.outCollar (y, r) = (rightUnit W).toDiffeomorph z := by
  obtain ⟨w, rfl⟩ := (rightUnit W).toDiffeomorph.symm.surjective z
  by_cases hw : w ∈ range W.outCollar
  · obtain ⟨⟨y', r⟩, rfl⟩ := hw
    obtain rfl : y = y' := by
      have hinj := W.isOpenEmbedding_outCollar.injective
      rcases hz with ⟨s, hs⟩ | ⟨t, ht⟩ <;>
        rcases rightUnit_symm_mem_rightUnitFibre W y' r with ⟨s', hs'⟩ | ⟨t', ht'⟩
      · exact congrArg Prod.fst (hinj ((outGluing W).inl_injective (hs.trans hs'.symm)))
      · obtain ⟨x, hx, hx'⟩ := (outGluing W).inl_eq_inr_iff.1 (hs.trans ht'.symm)
        exact (congrArg Prod.fst (hinj hx)).trans (congrArg Prod.fst hx').symm
      · obtain ⟨x, hx, hx'⟩ := (outGluing W).inl_eq_inr_iff.1 (hs'.trans ht.symm)
        exact (congrArg Prod.fst hx').trans (congrArg Prod.fst (hinj hx)).symm
      · exact congrArg Prod.fst ((outGluing W).inr_injective (ht.trans ht'.symm))
    exact ⟨r, ((rightUnit W).toDiffeomorph.apply_symm_apply _).symm⟩
  · have h := rightUnit_symm_of_notMem W fun h ↦ hw (image_subset_range _ _ h)
    rcases hz with ⟨s, hs⟩ | ⟨t, ht⟩
    · exact absurd ⟨_, (outGluing W).inl_injective (hs.trans h)⟩ hw
    · obtain ⟨x, hx, -⟩ := (outGluing W).inl_eq_inr_iff.1 (h.symm.trans ht.symm)
      exact absurd ⟨_, hx.symm⟩ hw

variable {δ : ℝ} (hδ : 0 < δ)

/-- The absorption of the identity cylinder into the outgoing collar shrunk below `δ`, carried
back to the bordism with its own collar. -/
def shrunkAbsorbRight : Iso W (W.comp Y.idCylinder) :=
  ((shrinkOut W hδ).trans (rightUnit (W.shrinkOut hδ)).symm).trans
    ((shrinkOut W hδ).symm.comp (Iso.refl Y.idCylinder))

/-- Far from the shrunk collar the absorption of the cylinder into it is the inclusion. -/
theorem shrunkAbsorbRight_of_notMem {w : W.carrier}
    (hw : w ∉ (W.shrinkOut hδ).outCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (shrunkAbsorbRight W hδ).toDiffeomorph w = (outGluing W).inl w :=
  congrArg ((shrinkOut W hδ).symm.comp (Iso.refl Y.idCylinder)).toDiffeomorph
    (rightUnit_symm_of_notMem (W.shrinkOut hδ) hw)

/-- The absorption of the cylinder into the shrunk collar keeps each line of the collar. -/
theorem shrunkAbsorbRight_mem_rightUnitFibre (y : Y.carrier) (r : EuclideanHalfSpace 1) :
    (shrunkAbsorbRight W hδ).toDiffeomorph (W.outCollar (y, r)) ∈ rightUnitFibre W y := by
  by_cases h : W.outCollar (y, r) ∈ range (W.shrinkOut hδ).outCollar
  · obtain ⟨⟨y', r'⟩, h'⟩ := h
    obtain rfl : y' = y := congrArg Prod.fst (W.isOpenEmbedding_outCollar.injective h')
    show ((shrinkOut W hδ).symm.comp (Iso.refl Y.idCylinder)).toDiffeomorph
      ((rightUnit (W.shrinkOut hδ)).toDiffeomorph.symm (W.outCollar (y', r))) ∈ _
    rw [← h']
    rcases rightUnit_symm_mem_rightUnitFibre (W.shrinkOut hδ) y' r' with ⟨s, hs⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨shrinkCoord δ s,
        congrArg ((shrinkOut W hδ).symm.comp (Iso.refl Y.idCylinder)).toDiffeomorph hs⟩
    · exact Or.inr ⟨t,
        congrArg ((shrinkOut W hδ).symm.comp (Iso.refl Y.idCylinder)).toDiffeomorph ht⟩
  · exact Or.inl ⟨r,
      (shrunkAbsorbRight_of_notMem W hδ fun h' ↦ h (image_subset_range _ _ h')).symm⟩

/-- Above both shrinking heights the two absorptions agree. -/
theorem shrunkAbsorbRight_trans_rightUnit_of_notMem {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | halfLineCoord p.2 ≤ max 5 δ}) :
    ((shrunkAbsorbRight W hδ).trans (rightUnit W)).toDiffeomorph w = w := by
  have h₁ : w ∉ (W.shrinkOut hδ).outCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨p, _, hp⟩ ↦
    hw ⟨(p.1, shrinkCoord δ p.2),
      (halfLineCoord_shrinkCoord_lt hδ p.2).le.trans (le_max_right _ _), hp⟩
  have h₂ : w ∉ W.outCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨p, hp, hp'⟩ ↦
    hw ⟨p, le_trans (show halfLineCoord p.2 ≤ 5 from hp) (le_max_left _ _), hp'⟩
  exact (congrArg (rightUnit W).toDiffeomorph (shrunkAbsorbRight_of_notMem W hδ h₁)).trans
    (rightUnit_inl W h₂)

/-- The absorptions of the identity cylinder into the collar and into the shrunk collar give the
same morphism. -/
theorem toCategoryIso_shrunkAbsorbRight :
    (shrunkAbsorbRight W hδ).toCategoryIso.hom = (rightUnit W).toCategoryIso.inv := by
  rw [← CategoryTheory.Iso.comp_hom_eq_id, ← toCategoryIso_trans, ← toCategoryIso_refl]
  exact homMk_sound <| isEquivalent_mappingCylinder_refl_of_collarLines _
    W.isOpenEmbedding_outCollar.injective W.isLocalDiffeomorph_outCollar
    (fun y ↦ ((shrunkAbsorbRight W hδ).trans (rightUnit W)).outCollar_eq y)
    (A := max 5 δ) (fun _ hw ↦ shrunkAbsorbRight_trans_rightUnit_of_notMem W hδ hw)
    fun p ↦ rightUnit_mem_line W (shrunkAbsorbRight_mem_rightUnitFibre W hδ p.1 p.2)

/-- Shrinking the outgoing collar commutes with the right units. -/
theorem hcompHom_shrinkOut :
    hcompHom (shrinkOut W hδ).toCategoryIso.hom (𝟙 Y.idCylinder) ≫
        (rightUnit (W.shrinkOut hδ)).toCategoryIso.hom =
      (rightUnit W).toCategoryIso.hom ≫ (shrinkOut W hδ).toCategoryIso.hom := by
  have h := toCategoryIso_shrunkAbsorbRight W hδ
  rw [shrunkAbsorbRight, toCategoryIso_trans, toCategoryIso_trans, ← hcompHom_toCategoryIso,
    toCategoryIso_refl] at h
  have hinv : (rightUnit (W.shrinkOut hδ)).symm.toCategoryIso.hom =
      (rightUnit (W.shrinkOut hδ)).toCategoryIso.inv := rfl
  have hinv' : (shrinkOut W hδ).symm.toCategoryIso.hom = (shrinkOut W hδ).toCategoryIso.inv := rfl
  have hcancel : hcompHom (shrinkOut W hδ).toCategoryIso.inv (𝟙 Y.idCylinder) ≫
      hcompHom (shrinkOut W hδ).toCategoryIso.hom (𝟙 Y.idCylinder) = 𝟙 _ := by
    rw [← hcompHom_comp, CategoryTheory.Iso.inv_hom_id, Category.comp_id, hcompHom_id]
  rw [hinv, hinv'] at h
  rw [← cancel_epi (rightUnit W).toCategoryIso.inv, CategoryTheory.Iso.inv_hom_id_assoc, ← h]
  simp only [Category.assoc]
  rw [← Category.assoc (hcompHom _ _) (hcompHom _ _), hcancel, Category.id_comp,
    CategoryTheory.Iso.inv_hom_id, Category.comp_id]

omit hδ in
/-- The right unit is natural in bordisms with corners. -/
theorem hcompHom_rightUnit {W W' : Bordism X Y} (η : W ⟶ W') :
    hcompHom η (𝟙 Y.idCylinder) ≫ (rightUnit W').toCategoryIso.hom =
      (rightUnit W).toCategoryIso.hom ≫ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨δ, hδ, h₁, h₂, h₃, h₄⟩ := exists_shrinkOut_compat M
  have hshrink := homMk_sound (isEquivalent_shrinkOut M hδ)
  rw [← homMk_comp_hom, ← hom_comp_homMk] at hshrink
  have habs := homMk_sound (postcomp_rightUnit_of_compat (M.shrinkOut hδ) h₁ h₂ h₃ h₄)
  rw [← homMk_comp_hom, ← hom_comp_homMk, ← hcompHom_homMk, homMk_refl] at habs
  have habs' : hcompHom (homMk (M.shrinkOut hδ)) (𝟙 Y.idCylinder) ≫
      (rightUnit (W'.shrinkOut hδ)).toCategoryIso.hom =
      (rightUnit (W.shrinkOut hδ)).toCategoryIso.hom ≫ homMk (M.shrinkOut hδ) := by
    rw [← cancel_epi (rightUnit (W.shrinkOut hδ)).toCategoryIso.inv,
      CategoryTheory.Iso.inv_hom_id_assoc, ← Category.assoc]
    exact ((congrArg (· ≫ (rightUnit (W'.shrinkOut hδ)).toCategoryIso.hom) habs).symm.trans
      (Category.assoc _ _ _)).trans
      ((congrArg (homMk (M.shrinkOut hδ) ≫ ·)
        (rightUnit (W'.shrinkOut hδ)).toCategoryIso.inv_hom_id).trans (Category.comp_id _))
  rw [← cancel_mono (shrinkOut W' hδ).toCategoryIso.hom, Category.assoc, Category.assoc,
    ← hcompHom_shrinkOut W' hδ, ← Category.assoc, ← hcompHom_comp, Category.id_comp, hshrink]
  conv_lhs => rw [← Category.comp_id (𝟙 Y.idCylinder), hcompHom_comp]
  rw [Category.assoc, habs', ← Category.assoc, hcompHom_shrinkOut W hδ, Category.assoc]

end Canon.Bordism.Iso
