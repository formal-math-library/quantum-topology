import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.ModelChange
import Canon.Other.Proofs.TQFT.CornerBordism

/-!
# Bordisms with corners whose sides are empty

A bordism between empty manifolds is a closed manifold, and a bordism with corners between two
such bordisms is a bordism between the closed manifolds: it has no corners.

## Main results

* `Canon.Bordism.exists_closedOrientedManifold_diffeomorph`;
* `Canon.CornerBordism.exists_bordism_homeomorph`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

variable {d : ℕ}

/-- The half-line coordinate of an interior point is positive. -/
theorem halfLineCoord_chartAt_pos {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] {x : M}
    (hx : (collarModel d).IsInteriorPoint x) :
    0 < halfLineCoord (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x x).2
    := by
  set q := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x x
  have hq : (collarModel d).IsInteriorPoint q := by
    simpa [ModelWithCorners.IsInteriorPoint, extChartAt, chartAt_self_eq, q] using hx
  have hb : q ∉ (collarModel d).boundary
      (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1) := by
    rw [chartedSpaceSelf_prod]
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).1 hq
  rw [boundary_prod_halfLine] at hb
  exact lt_of_le_of_ne (halfLineCoord_nonneg _) (Ne.symm hb)

/-- A bordism between empty manifolds has interior points only. -/
theorem Bordism.isInteriorPoint_of_isEmpty {E₀ E₁ : ClosedOrientedManifold d}
    [IsEmpty E₀.carrier] [IsEmpty E₁.carrier] (W : Bordism E₀ E₁) (x : W.carrier) :
    (collarModel d).IsInteriorPoint x := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h ↦ ?_
  have h' : x ∈ (collarModel d).boundary W.carrier := h
  rw [W.boundary_eq] at h'
  rcases h' with ⟨p, -⟩ | ⟨p, -⟩ <;> exact isEmptyElim p.1

/-- A bordism between empty manifolds is, with its orientation, a closed oriented manifold. -/
theorem Bordism.exists_closedOrientedManifold_diffeomorph {E₀ E₁ : ClosedOrientedManifold d}
    [IsEmpty E₀.carrier] [IsEmpty E₁.carrier] (W : Bordism E₀ E₁) :
    ∃ (C : ClosedOrientedManifold (d + 1))
      (κ : C.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ W.carrier),
      IsOrientationPreserving C.orientation W.orientation κ := by
  have hex : ∀ x : W.carrier, ∃ φ : OpenPartialHomeomorph W.carrier
      (EuclideanSpace ℝ (Fin (d + 1))), x ∈ φ.source ∧ IsRechart (collarModel d) (𝓡 (d + 1)) φ :=
    fun x ↦ ⟨(chartAt _ x).trans (interiorModel d).symm,
      ⟨mem_chart_source _ x, halfLineCoord_chartAt_pos (W.isInteriorPoint_of_isEmpty x)⟩,
      IsRechart.chart_trans x (contMDiffOn_interiorModel_symm d)
        (contMDiff_interiorModel d).contMDiffOn⟩
  let δ : W.carrier ≃ₘ^∞⟮collarModel d, 𝓡 (d + 1)⟯ Recharted W.carrier hex :=
    Recharted.diffeomorph
  have hbij : ∀ x, Function.Bijective (differential (𝓡 (d + 1)) (collarModel d) δ.symm x) :=
    fun x ↦ (δ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  exact ⟨{ carrier := Recharted W.carrier hex
           orientation := W.orientation.comap δ.symm (δ.symm.contMDiff.of_le (by simp)) hbij },
    δ.symm, W.orientation.isOrientationPreserving_comap δ.symm
      (δ.symm.contMDiff.of_le (by simp)) hbij⟩

variable (d) in
/-- The model of manifolds with corners, away from its first boundary piece, as the model of
collared manifolds of one dimension more. -/
def sideFreeModel : OpenPartialHomeomorph
    (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1))
    (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) :=
  ((interiorModel d).prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))).symm

theorem contMDiffOn_sideFreeModel :
    ContMDiffOn (cornerModel d) (collarModel (d + 1)) ∞ (sideFreeModel d)
      (sideFreeModel d).source := by
  have h := (contMDiffOn_interiorModel_symm d).prodMap
    (contMDiffOn_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1) (n := ∞) (s := univ))
  rw [show prodChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)
      (EuclideanHalfSpace 1) = chartedSpaceSelf _ from chartedSpaceSelf_prod,
    show prodChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) = chartedSpaceSelf _ from
      chartedSpaceSelf_prod] at h
  exact h

theorem contMDiffOn_sideFreeModel_symm :
    ContMDiffOn (collarModel (d + 1)) (cornerModel d) ∞ (sideFreeModel d).symm
      (sideFreeModel d).target := by
  have h := ((contMDiff_interiorModel d).prodMap
    (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1) (n := ∞)))
  rw [show prodChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)
      (EuclideanHalfSpace 1) = chartedSpaceSelf _ from chartedSpaceSelf_prod,
    show prodChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) = chartedSpaceSelf _ from
      chartedSpaceSelf_prod] at h
  refine ContMDiff.contMDiffOn ?_
  exact h

namespace CornerBordism

variable {X Y : ClosedOrientedManifold d} [IsEmpty X.carrier] [IsEmpty Y.carrier]
  {W W' : Bordism X Y} (M : CornerBordism W W')

/-- Every point of a bordism with corners with empty sides has a neighbourhood in the model of
collared manifolds. -/
theorem exists_rechart (x : M.carrier) :
    ∃ φ : OpenPartialHomeomorph M.carrier
      (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)),
      x ∈ φ.source ∧ IsRechart (cornerModel d) (collarModel (d + 1)) φ := by
  have face : ∀ {V : Bordism X Y} (c : V.Collar → M.carrier) (_ : IsOpenEmbedding c)
      (_ : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ c) (p : V.Collar),
      ∃ φ : OpenPartialHomeomorph M.carrier
        (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)),
        c p ∈ φ.source ∧ IsRechart (cornerModel d) (collarModel (d + 1)) φ := by
    intro V c hc hd p
    have : Nonempty V.Collar := ⟨p⟩
    refine ⟨(hc.toOpenPartialHomeomorph c).symm.trans ((chartAt _ p).trans (sideFreeModel d)),
      ?_, IsRechart.symm_trans hd hc
        (IsRechart.chart_trans p contMDiffOn_sideFreeModel contMDiffOn_sideFreeModel_symm)⟩
    have hl : (hc.toOpenPartialHomeomorph c).symm (c p) = p :=
      (hc.toOpenPartialHomeomorph c).left_inv (by simp)
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_symm, hl]
    exact ⟨mem_chart_source _ p,
      halfLineCoord_chartAt_pos (V.isInteriorPoint_of_isEmpty p.1), mem_univ _⟩
  by_cases hx : (cornerModel d).IsInteriorPoint x
  · refine ⟨(chartAt _ x).trans (sideFreeModel d), ⟨mem_chart_source _ x, ?_, mem_univ _⟩,
      IsRechart.chart_trans x contMDiffOn_sideFreeModel contMDiffOn_sideFreeModel_symm⟩
    set q := chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) x x
    have hq : (cornerModel d).IsInteriorPoint q := by
      simpa [ModelWithCorners.IsInteriorPoint, extChartAt, chartAt_self_eq, q] using hx
    have hq₁ : (collarModel d).IsInteriorPoint q.1 := by
      have hmem : q ∈ (cornerModel d).interior
          (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) × EuclideanHalfSpace 1) := by
        rw [chartedSpaceSelf_prod]
        exact hq
      have h := (ModelWithCorners.interior_prod (I := collarModel d) (J := 𝓡∂ 1)).le hmem
      exact h.1
    show 0 < halfLineCoord q.1.2
    simpa [chartAt_self_eq] using halfLineCoord_chartAt_pos hq₁
  · have hb : x ∈ (cornerModel d).boundary M.carrier :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
    rw [M.boundary_eq] at hb
    rcases hb with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | (⟨p, -⟩ | ⟨p, -⟩)
    · exact face M.botCollar M.isOpenEmbedding_botCollar M.isLocalDiffeomorph_botCollar p
    · exact face M.topCollar M.isOpenEmbedding_topCollar M.isLocalDiffeomorph_topCollar p
    · exact isEmptyElim p.1.1
    · exact isEmptyElim p.1.1

/-- A bordism with corners with empty sides is a bordism between the closed manifolds of its
bottom and top. -/
theorem exists_bordism_homeomorph {C C' : ClosedOrientedManifold (d + 1)}
    (κ : C.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ W.carrier)
    (hκ : IsOrientationPreserving C.orientation W.orientation κ)
    (κ' : C'.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ W'.carrier)
    (hκ' : IsOrientationPreserving C'.orientation W'.orientation κ') :
    ∃ (B : Bordism C C') (φ : M.carrier ≃ₜ B.carrier),
      (∀ p, B.inCollar p = φ (M.botCollar (κ p.1, p.2))) ∧
        ∀ p, B.outCollar p = φ (M.topCollar (κ' p.1, p.2)) := by
  let δ : M.carrier ≃ₘ^∞⟮cornerModel d, collarModel (d + 1)⟯
      Recharted M.carrier M.exists_rechart := Recharted.diffeomorph
  have hbij : ∀ x, Function.Bijective
      (differential (collarModel (d + 1)) (cornerModel d) δ.symm x) :=
    fun x ↦ (δ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let o := M.orientation.comap δ.symm (δ.symm.contMDiff.of_le (by simp)) hbij
  have hδ : IsOrientationPreserving M.orientation o δ :=
    (M.orientation.isOrientationPreserving_comap δ.symm (δ.symm.contMDiff.of_le (by simp))
      hbij).symm_diffeomorph
  have hloc : ∀ {D : ClosedOrientedManifold (d + 1)} {V : Bordism X Y}
      (k : D.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ V.carrier) (c : V.Collar → M.carrier),
      IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ c →
      IsLocalDiffeomorph (collarModel (d + 1)) (collarModel (d + 1)) ∞
        (δ ∘ c ∘ Prod.map k id) := fun k c hc p ↦
    ((((k.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _ (hc _)).comp _ _
        (δ.isLocalDiffeomorph _))
  have hemb : ∀ {D : ClosedOrientedManifold (d + 1)} {V : Bordism X Y}
      (k : D.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ V.carrier) (c : V.Collar → M.carrier),
      IsOpenEmbedding c → IsOpenEmbedding (δ ∘ c ∘ Prod.map k id) := fun k c hc ↦
    δ.toHomeomorph.isOpenEmbedding.comp
      (hc.comp (k.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  refine ⟨{
    carrier := Recharted M.carrier M.exists_rechart
    orientation := o
    inCollar := δ ∘ M.botCollar ∘ Prod.map κ id
    outCollar := δ ∘ M.topCollar ∘ Prod.map κ' id
    isOpenEmbedding_inCollar := hemb κ _ M.isOpenEmbedding_botCollar
    isOpenEmbedding_outCollar := hemb κ' _ M.isOpenEmbedding_topCollar
    isLocalDiffeomorph_inCollar := hloc κ _ M.isLocalDiffeomorph_botCollar
    isLocalDiffeomorph_outCollar := hloc κ' _ M.isLocalDiffeomorph_topCollar
    isOrientationPreserving_inCollar :=
      hδ.comp (M.isOrientationPreserving_botCollar.comp
          (hκ.prodMap (isOrientationPreserving_id _) (κ.mdifferentiable (by simp))
            mdifferentiable_id)
          (M.isLocalDiffeomorph_botCollar.mdifferentiable (by simp))
          ((κ.mdifferentiable (by simp)).prodMap mdifferentiable_id))
        (δ.mdifferentiable (by simp))
        ((M.isLocalDiffeomorph_botCollar.mdifferentiable (by simp)).comp
          ((κ.mdifferentiable (by simp)).prodMap mdifferentiable_id))
    isOrientationReversing_outCollar :=
      IsOrientationPreserving.comp (o' := -M.orientation)
        (fun x ↦ preservesOrientationAt_neg_neg_iff.2 (hδ x))
        (M.isOrientationReversing_topCollar.comp
          (hκ'.prodMap (isOrientationPreserving_id _) (κ'.mdifferentiable (by simp))
            mdifferentiable_id)
          (M.isLocalDiffeomorph_topCollar.mdifferentiable (by simp))
          ((κ'.mdifferentiable (by simp)).prodMap mdifferentiable_id))
        (δ.mdifferentiable (by simp))
        ((M.isLocalDiffeomorph_topCollar.mdifferentiable (by simp)).comp
          ((κ'.mdifferentiable (by simp)).prodMap mdifferentiable_id))
    disjoint_collars := by
      refine Disjoint.mono ?_ ?_ (disjoint_image_of_injective δ.injective M.disjoint_faces) <;>
        · rintro _ ⟨p, rfl⟩
          exact mem_image_of_mem _ (mem_range_self _)
    boundary_eq := ?_ }, δ.toHomeomorph, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← δ.image_boundary (by simp), M.boundary_eq]
  ext z
  constructor
  · rintro ⟨_, (⟨⟨w, t⟩, ht, rfl⟩ | ⟨⟨w, t⟩, ht, rfl⟩) | (⟨p, -⟩ | ⟨p, -⟩), rfl⟩
    · exact Or.inl ⟨(κ.symm w, t), ht, congrArg (fun a ↦ δ (M.botCollar (a, t)))
        (κ.apply_symm_apply w)⟩
    · exact Or.inr ⟨(κ'.symm w, t), ht, congrArg (fun a ↦ δ (M.topCollar (a, t)))
        (κ'.apply_symm_apply w)⟩
    · exact isEmptyElim p.1.1
    · exact isEmptyElim p.1.1
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨_, hp, rfl⟩), rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨_, hp, rfl⟩), rfl⟩

end CornerBordism

end Canon

end
