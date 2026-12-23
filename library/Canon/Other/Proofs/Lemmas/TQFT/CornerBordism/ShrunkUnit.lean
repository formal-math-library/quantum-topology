import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitNaturality

/-!
# The unit diffeomorphism of a shrunk collar

The absorption of the identity cylinder into a shrunk collar differs from the unit diffeomorphism
by a diffeomorphism that moves points only along the lines of the collar, between two heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The two pieces of the line over `x` in the glued bordism. -/
def unitFibre (x : X.carrier) : Set (inGluing W).Space :=
  range (fun t ↦ (inGluing W).inl (x, t)) ∪ range fun r ↦ (inGluing W).inr (W.inCollar (x, r))

/-- The absorption of the cylinder keeps each line of the collar. -/
theorem leftUnit_symm_mem_unitFibre (x : X.carrier) (r : EuclideanHalfSpace 1) :
    (leftUnit W).toDiffeomorph.symm (W.inCollar (x, r)) ∈ unitFibre W x := by
  rcases lt_or_ge (halfLineCoord r) 1 with hr | hr
  · exact Or.inl ⟨intervalMk r,
      ((inGluing W).absorbMap_collar₂_of_lt_one rfl (y := x) hr).symm⟩
  · exact Or.inr ⟨halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)),
      ((inGluing W).absorbMap_collar₂_of_one_le rfl (y := x) hr).symm⟩

/-- Off the collar the absorption of the cylinder is the inclusion. -/
theorem leftUnit_symm_of_notMem {w : W.carrier}
    (hw : w ∉ W.inCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (leftUnit W).toDiffeomorph.symm w = (inGluing W).inr w :=
  ((inGluing W).isCylinderGluing_inr rfl).absorbMap_eq_left hw

/-- The unit diffeomorphism carries each line of the glued bordism into the collar line below it. -/
theorem leftUnit_mem_line {x : X.carrier} {z : (inGluing W).Space} (hz : z ∈ unitFibre W x) :
    ∃ r, W.inCollar (x, r) = (leftUnit W).toDiffeomorph z := by
  obtain ⟨w, rfl⟩ := (leftUnit W).toDiffeomorph.symm.surjective z
  by_cases hw : w ∈ range W.inCollar
  · obtain ⟨⟨x', r⟩, rfl⟩ := hw
    obtain rfl : x = x' := by
      have hinj := W.isOpenEmbedding_inCollar.injective
      rcases hz with ⟨t, ht⟩ | ⟨s, hs⟩ <;>
        rcases leftUnit_symm_mem_unitFibre W x' r with ⟨t', ht'⟩ | ⟨s', hs'⟩
      · exact congrArg Prod.fst ((inGluing W).inl_injective (ht.trans ht'.symm))
      · obtain ⟨y, hy, hy'⟩ := (inGluing W).inl_eq_inr_iff.1 (ht.trans hs'.symm)
        exact (congrArg Prod.fst hy).trans (congrArg Prod.fst (hinj hy')).symm
      · obtain ⟨y, hy, hy'⟩ := (inGluing W).inl_eq_inr_iff.1 (ht'.trans hs.symm)
        exact (congrArg Prod.fst (hinj hy')).trans (congrArg Prod.fst hy).symm
      · exact congrArg Prod.fst (hinj ((inGluing W).inr_injective (hs.trans hs'.symm)))
    exact ⟨r, ((leftUnit W).toDiffeomorph.apply_symm_apply _).symm⟩
  · have h := leftUnit_symm_of_notMem W fun h ↦ hw (image_subset_range _ _ h)
    rcases hz with ⟨t, ht⟩ | ⟨s, hs⟩
    · obtain ⟨y, -, hy⟩ := (inGluing W).inl_eq_inr_iff.1 (ht.trans h)
      exact absurd ⟨_, hy.symm⟩ hw
    · exact absurd ⟨_, (inGluing W).inr_injective (hs.trans h)⟩ hw

variable {δ : ℝ} (hδ : 0 < δ)

/-- Far from the shrunk collar the absorption of the cylinder into it is the inclusion. -/
theorem shrunkAbsorb_of_notMem {w : W.carrier}
    (hw : w ∉ (W.shrinkIn hδ).inCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (shrunkAbsorb W hδ).toDiffeomorph w = (inGluing W).inr w :=
  congrArg ((Iso.refl X.idCylinder).comp (Iso.shrinkIn W hδ).symm).toDiffeomorph
    (leftUnit_symm_of_notMem (W.shrinkIn hδ) hw)

/-- The absorption of the cylinder into the shrunk collar keeps each line of the collar. -/
theorem shrunkAbsorb_mem_unitFibre (x : X.carrier) (r : EuclideanHalfSpace 1) :
    (shrunkAbsorb W hδ).toDiffeomorph (W.inCollar (x, r)) ∈ unitFibre W x := by
  by_cases h : W.inCollar (x, r) ∈ range (W.shrinkIn hδ).inCollar
  · obtain ⟨⟨x', r'⟩, h'⟩ := h
    obtain rfl : x' = x := congrArg Prod.fst (W.isOpenEmbedding_inCollar.injective h')
    show ((Iso.refl X.idCylinder).comp (Iso.shrinkIn W hδ).symm).toDiffeomorph
      ((leftUnit (W.shrinkIn hδ)).toDiffeomorph.symm (W.inCollar (x', r))) ∈ _
    rw [← h']
    rcases leftUnit_symm_mem_unitFibre (W.shrinkIn hδ) x' r' with ⟨t, ht⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨t,
        congrArg ((Iso.refl X.idCylinder).comp (Iso.shrinkIn W hδ).symm).toDiffeomorph ht⟩
    · exact Or.inr ⟨shrinkCoord δ s,
        congrArg ((Iso.refl X.idCylinder).comp (Iso.shrinkIn W hδ).symm).toDiffeomorph hs⟩
  · exact Or.inr ⟨r,
      (shrunkAbsorb_of_notMem W hδ fun h' ↦ h (image_subset_range _ _ h')).symm⟩

/-- Above both shrinking heights the two absorptions agree. -/
theorem shrunkAbsorb_trans_leftUnit_of_notMem {w : W.carrier}
    (hw : w ∉ W.inCollar '' {p | halfLineCoord p.2 ≤ max 5 δ}) :
    ((shrunkAbsorb W hδ).trans (leftUnit W)).toDiffeomorph w = w := by
  have h₁ : w ∉ (W.shrinkIn hδ).inCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨p, _, hp⟩ ↦
    hw ⟨(p.1, shrinkCoord δ p.2),
      (halfLineCoord_shrinkCoord_lt hδ p.2).le.trans (le_max_right _ _), hp⟩
  have h₂ : w ∉ W.inCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨p, hp, hp'⟩ ↦
    hw ⟨p, le_trans (show halfLineCoord p.2 ≤ 5 from hp) (le_max_left _ _), hp'⟩
  exact (congrArg (leftUnit W).toDiffeomorph (shrunkAbsorb_of_notMem W hδ h₁)).trans
    (leftUnit_inr W h₂)

/-- The two absorptions differ along the lines of the collar only. -/
theorem exists_shrunkAbsorb_trans_leftUnit_inCollar (p : X.Collar) :
    ∃ r, W.inCollar (p.1, r) =
      ((shrunkAbsorb W hδ).trans (leftUnit W)).toDiffeomorph (W.inCollar p) :=
  leftUnit_mem_line W (shrunkAbsorb_mem_unitFibre W hδ p.1 p.2)

end Canon.Bordism.Iso
