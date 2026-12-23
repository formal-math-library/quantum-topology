import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# The two sides of a level as pieces

A collared regular level of a function on a closed oriented manifold cuts it into two pieces of
the bordism on the manifold: the sublevel, with the level as outgoing boundary, and the
superlevel, with the level as incoming boundary.

## Main definitions

* `Canon.pieceInclusion`: a piece of the bordism on a closed manifold, read in the manifold.

## Main results

* `Canon.exists_sublevelPiece`, `Canon.exists_superlevelPiece`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

variable {d : ℕ}

/-- Half of an open two-sided collar, on the side of a linear reparametrisation of the line. -/
theorem halfCollar_properties {S W : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S] [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel d) ∞ W] {φ : S × ℝ → W}
    (hφ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ φ) (hinj : Injective φ)
    (L : ℝ ≃L[ℝ] ℝ) {T : Set W} (hT : ∀ q, φ q ∈ T ↔ 0 ≤ L.symm q.2) :
    ∃ hmem : ∀ p : S × EuclideanHalfSpace 1, φ (p.1, L (halfLineCoord p.2)) ∈ T,
      IsOpenEmbedding (fun p ↦ (⟨_, hmem p⟩ : T)) ∧
      ContMDiff (collarModel d) (collarModel d) ∞
        (fun p : S × EuclideanHalfSpace 1 ↦ φ (p.1, L (halfLineCoord p.2))) ∧
      ∀ p : S × EuclideanHalfSpace 1, 0 < halfLineCoord p.2 →
        IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞
          (fun p : S × EuclideanHalfSpace 1 ↦ φ (p.1, L (halfLineCoord p.2))) p := by
  have hmem : ∀ p : S × EuclideanHalfSpace 1, φ (p.1, L (halfLineCoord p.2)) ∈ T := fun p ↦ by
    rw [hT, L.symm_apply_apply]
    exact halfLineCoord_nonneg _
  have hemb := hφ.isOpenEmbedding hinj
  have hk : IsEmbedding fun p : S × EuclideanHalfSpace 1 ↦ (p.1, L (halfLineCoord p.2)) :=
    IsEmbedding.id.prodMap (L.toHomeomorph.isEmbedding.comp
      (LeftInverse.isEmbedding halfLineMk_coord continuous_halfLineMk continuous_halfLineCoord))
  refine ⟨hmem, ⟨(hemb.isEmbedding.comp hk).codRestrict T hmem, ?_⟩,
    hφ.contMDiff.comp (contMDiff_fst.prodMk
      (L.contDiff.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_snd))),
    fun p hp ↦ ?_⟩
  · convert hemb.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ T))) using 1
    ext ⟨w, hw⟩
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨_, congrArg Subtype.val hp⟩, ?_⟩
    rintro ⟨⟨y, t⟩, rfl⟩
    refine ⟨(y, halfLineMk (L.symm t)), Subtype.ext ?_⟩
    show φ (y, L (halfLineCoord (halfLineMk (L.symm t)))) = φ (y, t)
    rw [halfLineCoord_mk, max_eq_left ((hT _).1 hw), L.apply_symm_apply]
  · exact (((Diffeomorph.refl (𝓡 d) S ∞).isLocalDiffeomorph p.1).prodMap
      ((isLocalDiffeomorphAt_halfLineCoord hp).comp 𝓘(ℝ) ℝ
        (L.toDiffeomorph.isLocalDiffeomorph _))).comp _ _ (hφ _)

variable {M : ClosedOrientedManifold (d + 1)} {S : ClosedOrientedManifold d}
  {f : M.carrier → ℝ} {c : S.carrier × ℝ → M.carrier} {δ : ℝ}

/-- The bordism on a closed manifold has no boundary. -/
theorem isInteriorPoint_closedBordism (w : (closedBordism d M).carrier) :
    (collarModel d).IsInteriorPoint w := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have hb : w ∈ (collarModel d).boundary (closedBordism d M).carrier := h
  rw [(closedBordism d M).boundary_eq] at hb
  rcases hb with ⟨p, -⟩ | ⟨p, -⟩ <;> exact isEmptyElim p.1

/-- The part below a collared level is a piece with the level as outgoing boundary. -/
theorem exists_sublevelPiece (hδ : 0 < δ) (hf : Continuous f)
    (hc : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) ∞ c) (hinj : Injective c)
    (hh : ∀ q, f (c q) = collarHeight δ q.2) (hzero : ∀ x, f x = 0 → ∃ y, c (y, 0) = x)
    (ho : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) M.orientation c) :
    ∃ P : Bordism.Piece (closedBordism d M) (ClosedOrientedManifold.empty d) S,
      P.carrier = closedBordismDiffeomorph d M '' {x | f x ≤ 0} ∧
        ∀ y, P.outMap (y, 0) = closedBordismDiffeomorph d M (c (y, 0)) := by
  set ψ := closedBordismDiffeomorph d M
  set T : Set (closedBordism d M).carrier := (f ∘ ψ.symm) ⁻¹' Iic 0 with hT
  let φ := ψ ∘ c
  have hφ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ φ := fun q ↦
    (hc q).comp _ _ (ψ.isLocalDiffeomorph _)
  have hφf : ∀ q, f (ψ.symm (φ q)) = collarHeight δ q.2 := fun q ↦ by
    rw [show ψ.symm (φ q) = c q from ψ.symm_apply_apply _, hh]
  obtain ⟨hmem, hopen, hs, hl⟩ := halfCollar_properties (T := T) hφ (ψ.injective.comp hinj)
    (ContinuousLinearEquiv.neg ℝ) fun q ↦ by
      rw [hT, mem_preimage, comp_apply, hφf, mem_Iic, collarHeight_nonpos_iff hδ]
      exact neg_nonneg.symm
  have hT' : IsClosed T := isClosed_Iic.preimage (hf.comp ψ.symm.continuous)
  let out : S.Collar → (closedBordism d M).carrier := fun p ↦ φ (p.1, -halfLineCoord p.2)
  refine ⟨{
    carrier := T
    inMap := fun p ↦ isEmptyElim p.1
    outMap := out
    isCompact_carrier := hT'.isCompact
    inMap_mem := fun p ↦ isEmptyElim p.1
    outMap_mem := hmem
    isOpenEmbedding_inMap := .of_isEmpty _
    isOpenEmbedding_outMap := hopen
    contMDiff_inMap := fun p ↦ isEmptyElim p.1
    contMDiff_outMap := hs
    isLocalDiffeomorphAt_inMap := fun p ↦ isEmptyElim p.1
    isLocalDiffeomorphAt_outMap := hl
    disjoint_maps := disjoint_left.2 fun _ ⟨p, _⟩ ↦ isEmptyElim p.1
    isOpen_inner := ?_
    isInteriorPoint := fun w _ ↦ isInteriorPoint_closedBordism w
    isOrientationPreserving_inMap := fun p ↦ isEmptyElim p.1
    isOrientationReversing_outMap := fun p ↦ ?_ }, ?_, fun y ↦ ?_⟩
  · refine (congrArg IsOpen ?_).mpr
      ((isOpen_Iio (a := (0 : ℝ))).preimage (hf.comp ψ.symm.continuous))
    ext w
    refine ⟨fun ⟨hw, hn⟩ ↦ show f (ψ.symm w) < 0 from
      (lt_of_le_of_ne hw fun h ↦ hn (.inr ?_)), fun hw ↦
      ⟨show f (ψ.symm w) ≤ 0 from le_of_lt hw, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hzero _ h
      exact ⟨(y, 0), rfl, by simp [out, φ, hy]⟩
    · rintro (⟨p, -⟩ | ⟨⟨y, z⟩, (rfl : z = 0), rfl⟩)
      · exact isEmptyElim p.1
      · exact hw.ne ((hφf _).trans (by simp [collarHeight_zero]))
  · have hk : IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
        (-ManifoldOrientation.real) fun z ↦ -halfLineCoord z := fun z ↦
      (preservesOrientationAt_line_of_deriv_neg (g := fun t : ℝ ↦ -t) (by simp)).comp
        (isOrientationPreserving_halfLineCoord z)
        (by exact differentiableAt_id.neg.mdifferentiableAt)
        ((contMDiff_halfLineCoord (n := ∞) z).mdifferentiableAt (by simp))
    have hkd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) fun z ↦ -halfLineCoord z := fun z ↦
      ((contMDiff_halfLineCoord (n := ∞)).neg z).mdifferentiableAt (by simp)
    have hp := (isOrientationPreserving_id S.orientation).prodMap hk mdifferentiable_id hkd p
    have hq : PreservesOrientationAt (-(S.orientation.prod ManifoldOrientation.real))
        (-(closedBordism d M).orientation) φ (p.1, -halfLineCoord p.2) :=
      preservesOrientationAt_neg_neg_iff.2 <| PreservesOrientationAt.comp (g := ψ) (f := c)
        (isOrientationPreserving_closedBordismDiffeomorph d M _) (ho _)
        ((ψ.mdifferentiable (by simp)) _) ((hc _).mdifferentiableAt (by simp))
    refine PreservesOrientationAt.comp (o' := -(S.orientation.prod ManifoldOrientation.real))
      (f := Prod.map id fun z ↦ -halfLineCoord z) hq ?_ ((hφ _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_id).prodMap (hkd _))
    show PreservesOrientation _ _ (-prodOrientation (S.orientation.orient p.1) realOrientation)
    rw [← prodOrientation_neg_right]
    exact hp
  · show T = ψ '' {x | f x ≤ 0}
    exact ext fun w ↦ ⟨fun hw ↦ ⟨_, hw, ψ.apply_symm_apply w⟩,
      fun ⟨x, hx, e⟩ ↦ show f (ψ.symm w) ≤ 0 by rw [← e, ψ.symm_apply_apply]; exact hx⟩
  · show φ (y, -halfLineCoord 0) = _
    simp [φ]

/-- The part above a collared level is a piece with the level as incoming boundary. -/
theorem exists_superlevelPiece (hδ : 0 < δ) (hf : Continuous f)
    (hc : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) ∞ c) (hinj : Injective c)
    (hh : ∀ q, f (c q) = collarHeight δ q.2) (hzero : ∀ x, f x = 0 → ∃ y, c (y, 0) = x)
    (ho : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) M.orientation c) :
    ∃ P : Bordism.Piece (closedBordism d M) S (ClosedOrientedManifold.empty d),
      P.carrier = closedBordismDiffeomorph d M '' {x | 0 ≤ f x} ∧
        ∀ y, P.inMap (y, 0) = closedBordismDiffeomorph d M (c (y, 0)) := by
  set ψ := closedBordismDiffeomorph d M
  set T : Set (closedBordism d M).carrier := (f ∘ ψ.symm) ⁻¹' Ici 0 with hT
  let φ := ψ ∘ c
  have hφ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ φ := fun q ↦
    (hc q).comp _ _ (ψ.isLocalDiffeomorph _)
  have hφf : ∀ q, f (ψ.symm (φ q)) = collarHeight δ q.2 := fun q ↦ by
    rw [show ψ.symm (φ q) = c q from ψ.symm_apply_apply _, hh]
  obtain ⟨hmem, hopen, hs, hl⟩ := halfCollar_properties (T := T) hφ (ψ.injective.comp hinj)
    (ContinuousLinearEquiv.refl ℝ ℝ) fun q ↦ by
      rw [hT, mem_preimage, comp_apply, hφf, mem_Ici, collarHeight_nonneg_iff hδ]
      rfl
  have hT' : IsClosed T := isClosed_Ici.preimage (hf.comp ψ.symm.continuous)
  let inm : S.Collar → (closedBordism d M).carrier := fun p ↦ φ (p.1, halfLineCoord p.2)
  refine ⟨{
    carrier := T
    inMap := inm
    outMap := fun p ↦ isEmptyElim p.1
    isCompact_carrier := hT'.isCompact
    inMap_mem := hmem
    outMap_mem := fun p ↦ isEmptyElim p.1
    isOpenEmbedding_inMap := hopen
    isOpenEmbedding_outMap := .of_isEmpty _
    contMDiff_inMap := hs
    contMDiff_outMap := fun p ↦ isEmptyElim p.1
    isLocalDiffeomorphAt_inMap := hl
    isLocalDiffeomorphAt_outMap := fun p ↦ isEmptyElim p.1
    disjoint_maps := disjoint_right.2 fun _ ⟨p, _⟩ ↦ isEmptyElim p.1
    isOpen_inner := ?_
    isInteriorPoint := fun w _ ↦ isInteriorPoint_closedBordism w
    isOrientationPreserving_inMap := fun p ↦ ?_
    isOrientationReversing_outMap := fun p ↦ isEmptyElim p.1 }, ?_, fun y ↦ ?_⟩
  · refine (congrArg IsOpen ?_).mpr
      ((isOpen_Ioi (a := (0 : ℝ))).preimage (hf.comp ψ.symm.continuous))
    ext w
    refine ⟨fun ⟨hw, hn⟩ ↦ show 0 < f (ψ.symm w) from
      (lt_of_le_of_ne hw fun h ↦ hn (.inl ?_)), fun hw ↦
      ⟨show 0 ≤ f (ψ.symm w) from le_of_lt hw, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hzero _ h.symm
      exact ⟨(y, 0), rfl, by simp [inm, φ, hy]⟩
    · rintro (⟨⟨y, z⟩, (rfl : z = 0), rfl⟩ | ⟨p, -⟩)
      · exact hw.ne' ((hφf _).trans (by simp [collarHeight_zero]))
      · exact isEmptyElim p.1
  · have hp := (isOrientationPreserving_id S.orientation).prodMap
      isOrientationPreserving_halfLineCoord mdifferentiable_id
      (fun z ↦ (contMDiff_halfLineCoord (n := ∞) z).mdifferentiableAt (by simp)) p
    exact PreservesOrientationAt.comp (g := φ) (PreservesOrientationAt.comp (g := ψ) (f := c)
      (isOrientationPreserving_closedBordismDiffeomorph d M _) (ho _)
      ((ψ.mdifferentiable (by simp)) _) ((hc _).mdifferentiableAt (by simp))) hp
      ((hφ _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_id).prodMap
        ((contMDiff_halfLineCoord (n := ∞) p.2).mdifferentiableAt (by simp)))
  · show T = ψ '' {x | 0 ≤ f x}
    exact ext fun w ↦ ⟨fun hw ↦ ⟨_, hw, ψ.apply_symm_apply w⟩,
      fun ⟨x, hx, e⟩ ↦ show 0 ≤ f (ψ.symm w) by rw [← e, ψ.symm_apply_apply]; exact hx⟩
  · show φ (y, halfLineCoord 0) = _
    simp [φ]

variable {A B : ClosedOrientedManifold d} (P : Bordism.Piece (closedBordism d M) A B)

/-- A piece of the bordism on a closed manifold, read in the manifold. -/
def pieceInclusion (q : P.toBordism.carrier) : M.carrier :=
  (closedBordismDiffeomorph d M).symm (P.val q)

theorem contMDiff_pieceInclusion :
    ContMDiff (collarModel d) (𝓡 (d + 1)) ∞ (pieceInclusion P) :=
  (closedBordismDiffeomorph d M).symm.contMDiff.comp P.contMDiff_val

theorem injective_pieceInclusion : Injective (pieceInclusion P) :=
  (closedBordismDiffeomorph d M).symm.injective.comp P.val_injective

theorem bijective_differential_pieceInclusion (q : P.toBordism.carrier) :
    Bijective (differential (collarModel d) (𝓡 (d + 1)) (pieceInclusion P) q) := by
  show Bijective (differential (collarModel d) (𝓡 (d + 1))
    ((closedBordismDiffeomorph d M).symm ∘ P.val) (q : P.Space))
  rw [differential_comp ((closedBordismDiffeomorph d M).symm.mdifferentiable (by simp) _)
    ((P.contMDiff_val q).mdifferentiableAt (by simp))]
  exact (bijective_differential ((closedBordismDiffeomorph d M).symm.isLocalDiffeomorph _)
    (by simp)).comp (P.bijective_differential_val q)

theorem isOrientationPreserving_pieceInclusion :
    IsOrientationPreserving P.toBordism.orientation M.orientation (pieceInclusion P) :=
  IsOrientationPreserving.comp
    (isOrientationPreserving_closedBordismDiffeomorph d M).symm_diffeomorph
    P.isOrientationPreserving_val ((closedBordismDiffeomorph d M).symm.mdifferentiable (by simp))
    fun q ↦ (P.contMDiff_val q).mdifferentiableAt (by simp)

theorem range_pieceInclusion {T : Set M.carrier}
    (h : P.carrier = closedBordismDiffeomorph d M '' T) : range (pieceInclusion P) = T := by
  show range ((closedBordismDiffeomorph d M).symm ∘ P.val) = T
  rw [range_comp, P.range_val, h, image_image]
  simp

end Canon

end
