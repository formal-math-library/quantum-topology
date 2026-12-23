import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Piece
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.PushDown
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Recollar

/-!
# Cobordisms with fingers

A cobordism with an adapted collar and, for each plane, a strand of the colour of the fingers in
its component is diffeomorphic to one with fingers over the planes: the pushed down picture is
read in the collar shortened to the height of the arches, carried back by the push.

## Main results

* `Canon.DecoratedCobordism.exists_isDiffeomorphic_hasFinger`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open CollarStretch DecoratedSurface
open Canon.Manifold (halfLineMk halfLineCoord)
open HalfLineSum (scale scaleDiffeomorph halfLineCoord_scale contMDiff_scale
  isOrientationPreserving_scale)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} (W : DecoratedCobordism R S) {ε : ℝ}

/-- The velocity of a path in the cylinder, seen in the shortened collar. -/
private lemma velocity_scaleCylinder (hε : 0 < ε) {g : ℝ → Icc (0 : ℝ) 1} {t D : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) g (Icc 0 1) t)
    (hD : HasDerivWithinAt (fun u => ε * (1 - (g u : ℝ))) D (Icc 0 1) t) :
    differential (𝓡∂ 1) (𝓡∂ 1) (scale ε ∘ cylinderCoord) (g t)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) g (Icc 0 1) t (1 : ℝ)) = D • EuclideanSpace.single 0 1 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  have hσ := ((contMDiff_scale hε.le).comp contMDiff_cylinderCoord).mdifferentiable (by simp) (g t)
  have h := mfderiv_comp_mfderivWithin t
    ((hasMFDerivAt_halfLineCoord _).mdifferentiableAt.comp _ hσ) hg hu
  rw [mfderiv_comp _ (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hσ,
    (hasMFDerivAt_halfLineCoord _).mfderiv,
    mfderivWithin_congr (f₁ := (halfLineCoord ∘ scale ε ∘ cylinderCoord) ∘ g)
      (f := fun u => ε * (1 - (g u : ℝ)))
      (fun u _ => by simp [halfLineCoord_scale hε.le, halfLineCoord_cylinderCoord])
      (by simp [halfLineCoord_scale hε.le, halfLineCoord_cylinderCoord])] at h
  have h' := DFunLike.congr_fun h (1 : ℝ)
  rw [hD.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu] at h'
  have hD1 : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) D) (1 : ℝ) : ℝ) = D := by simp
  ext k
  rw [Subsingleton.elim k 0]
  refine Eq.trans (Eq.symm h') ?_
  rw [show (D • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : E1) 0 = D by simp]
  exact hD1

/-- The differential of the cylinder laid into the shortened collar. -/
private lemma differential_scaleCylinderPart (hε : 0 < ε) (p : S.Tube) (v : E2) (u : E1) :
    differential (collarModel 2) (collarModel 2)
        (W.bordism.outCollar ∘ Prod.map id (scale ε ∘ cylinderCoord)) p (v, u) =
      differential (collarModel 2) (collarModel 2) W.bordism.outCollar
        (p.1, scale ε (cylinderCoord p.2))
        (v, differential (𝓡∂ 1) (𝓡∂ 1) (scale ε ∘ cylinderCoord) p.2 u) := by
  have hσ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (scale ε ∘ cylinderCoord) :=
    (contMDiff_scale hε.le).comp contMDiff_cylinderCoord
  have hψ : HasMFDerivAt (collarModel 2) (collarModel 2)
      (Prod.map id (scale ε ∘ cylinderCoord) : S.Tube → S.surface.Collar) p
      ((ContinuousLinearMap.fst ℝ E2 E1).prod
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (scale ε ∘ cylinderCoord) p.2).comp
          (ContinuousLinearMap.snd ℝ E2 E1))) :=
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡∂ 1) p).prodMk
      (HasMFDerivAt.comp (f := @Prod.snd S.surface.carrier (Icc (0 : ℝ) 1)) p
        (hσ.mdifferentiable (by simp) p.2).hasMFDerivAt
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡∂ 1) p))
  have h := mfderiv_comp p
    (W.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
      (p.1, scale ε (cylinderCoord p.2))) hψ.mdifferentiableAt
  rw [hψ.mfderiv] at h
  exact DFunLike.congr_fun h (v, u)

/-- Covering data agree when velocities differ by a positive factor. -/
private lemma data_ext {κ₁ : Type*} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd E2 (EuclideanHalfSpace 1)) M] {c c' : κ₁} {m m' : M}
    {v v' u u' : E2 × E1} (hc : c = c') (hm : m = m') (hv : v = v') {k : ℝ} (hk : 0 < k)
    (hu : u = k • u') :
    ((c, ⟨m, v⟩, (fun a : ℝ ↦ a • u) '' Ioi 0) :
      κ₁ × TangentBundle (collarModel 2) M × Set (E2 × E1)) =
        (c', ⟨m', v'⟩, (fun a : ℝ ↦ a • u') '' Ioi 0) := by
  subst hc hm hv hu
  rw [Bordism.image_Ioi_smul hk]

/-- A cobordism is diffeomorphic to one with fingers over given planes if each component of a
plane holds a strand of the colour of the fingers. -/
theorem exists_isDiffeomorphic_hasFinger {n : ℕ} {κ : Fin n → E2 → S.surface.carrier}
    (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r) (hW : W.HasAdaptedCollar)
    (hsite : ∀ i, ∃ e, W.graph.strandColour e = V ∧
      W.graph.curve e 0 ∈ connectedComponent (W.bordism.outFace (κ i 0))) :
    ∃ W', W.IsDiffeomorphic W' ∧ W'.HasFinger κ V := by
  obtain ⟨Ψ, ε, hε, hΨo, hΨb, hΨc, hΨid, himage, hdata⟩ := W.exists_fingerPush hκ V hW hsite
  set c := W.bordism.outCollar
  have hc := W.bordism.isOpenEmbedding_outCollar
  have hΨinj : Injective (⇑Ψ) := Ψ.injective
  -- the new collars
  let sc : S.surface.Collar ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.surface.Collar :=
    (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).prodCongr (scaleDiffeomorph ε hε)
  have hsc : ∀ q, sc q = (q.1, scale ε q.2) := fun q => rfl
  have hneg : IsOrientationPreserving (-W.bordism.orientation) (-W.bordism.orientation) Ψ.symm :=
    fun x => preservesOrientationAt_neg_neg_iff.2 (hΨo.symm_diffeomorph x)
  have hscale : IsOrientationPreserving S.surface.collarOrientation S.surface.collarOrientation
      sc := fun q => PreservesOrientationAt.prodMap (preservesOrientationAt_id q.1)
    (isOrientationPreserving_scale hε q.2) mdifferentiableAt_id
    ((contMDiff_scale hε.le).mdifferentiable (by simp) q.2)
  have hfix : ∀ p ∈ (collarModel 2).boundary W.Carrier, Ψ.symm p = p := fun p hp =>
    Ψ.symm_apply_eq.2 (hΨb p hp).symm
  have hcol : W.bordism.AreCollars (⇑Ψ.symm ∘ W.bordism.inCollar) (⇑Ψ.symm ∘ c ∘ sc) :=
    { isOpenEmbedding_left :=
        Ψ.symm.toHomeomorph.isOpenEmbedding.comp W.bordism.isOpenEmbedding_inCollar
      isOpenEmbedding_right :=
        Ψ.symm.toHomeomorph.isOpenEmbedding.comp (hc.comp sc.toHomeomorph.isOpenEmbedding)
      isLocalDiffeomorph_left := fun q => (W.bordism.isLocalDiffeomorph_inCollar q).comp
        (g := ⇑Ψ.symm) (hg := Ψ.symm.isLocalDiffeomorph _)
      isLocalDiffeomorph_right := fun q => ((sc.isLocalDiffeomorph q).comp (g := c)
        (hg := W.bordism.isLocalDiffeomorph_outCollar _)).comp
          (g := ⇑Ψ.symm) (hg := Ψ.symm.isLocalDiffeomorph _)
      isOrientationPreserving := hΨo.symm_diffeomorph.comp
        W.bordism.isOrientationPreserving_inCollar (Ψ.symm.mdifferentiable (by simp))
        (W.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
      isOrientationReversing := hneg.comp
        (IsOrientationPreserving.comp W.bordism.isOrientationReversing_outCollar hscale
          (W.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
          (sc.mdifferentiable (by simp)))
        (Ψ.symm.mdifferentiable (by simp))
        ((W.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
          (sc.mdifferentiable (by simp)))
      disjoint := by
        refine disjoint_left.2 ?_
        rintro _ ⟨q, rfl⟩ ⟨q', e⟩
        exact disjoint_left.1 W.bordism.disjoint_collars ⟨q, rfl⟩ ⟨_, Ψ.symm.injective e⟩
      inFace_eq := fun x => hfix _ (W.bordism.inFace_mem_boundary x)
      outFace_eq := fun y => by
        show Ψ.symm (c (y, scale ε 0)) = _
        rw [show scale ε 0 = 0 from Manifold.halfLineMk_of_nonpos (by simp)]
        exact hfix _ (W.bordism.outFace_mem_boundary y) }
  refine ⟨W.withCollars hcol, W.isDiffeomorphic_withCollars hcol, ?_⟩
  set L : S.Tube → W.Carrier := c ∘ Prod.map id (scale ε ∘ cylinderCoord)
  set L' : S.Tube → W.Carrier := cylinderPart (⇑Ψ.symm ∘ c ∘ sc)
  have hL : ⇑Ψ ∘ L' = L := funext fun p => Ψ.apply_symm_apply _
  have hLz : ∀ p : S.Tube, (scale ε (cylinderCoord p.2)).1 0 = ε * (1 - (p.2 : ℝ)) := fun p =>
    (halfLineCoord_scale hε.le _).trans (by rw [halfLineCoord_cylinderCoord])
  have hLle : ∀ p : S.Tube, (scale ε (cylinderCoord p.2)).1 0 ≤ ε := fun p => by
    rw [hLz]
    nlinarith [p.2.2.1, p.2.2.2]
  have hcyl : ∀ (z : EuclideanHalfSpace 1) (s : Icc (0 : ℝ) 1), z.1 0 = ε * (1 - (s : ℝ)) →
      scale ε (cylinderCoord s) = z := fun z s h =>
    Manifold.halfLineCoord_injective ((halfLineCoord_scale hε.le _).trans
      (by rw [halfLineCoord_cylinderCoord]; exact h.symm))
  -- points of the graph off the planes
  have hoff : ∀ (x : S.surface.carrier) (z : EuclideanHalfSpace 1), z.1 0 ≤ ε →
      (∀ i, x ∉ range (κ i)) → (c (x, z) ∈ Ψ '' W.graph.image ↔ x ∈ S.points) := fun x z hz hx => by
    have hfx : Ψ (c (x, z)) = c (x, z) := (hΨid x z hz hx).eq_of_nhds
    constructor
    · rintro ⟨m, hm, e⟩
      rw [hΨinj (e.trans hfx.symm)] at hm
      exact hW.mem_range_point hm
    · rintro ⟨j, rfl⟩
      exact ⟨_, hW.line_mem j z, hfx⟩
  have hpoint : ∀ (j : Fin S.numPoints) i, (S.point j).proj ∉ range (κ i) := fun j i h =>
    disjoint_left.1 (hκ.disjoint_points i) h ⟨j, rfl⟩
  have hpicture : Ψ '' W.graph.image ∩ range L = L '' (hκ.fingerGraph V).image := by
    rw [hκ.image_fingerGraph]
    ext m
    constructor
    · rintro ⟨hm, ⟨x, s⟩, rfl⟩
      refine ⟨(x, s), ?_, rfl⟩
      by_cases hx : ∃ i, x ∈ range (κ i)
      · obtain ⟨i, a, rfl⟩ := hx
        obtain ⟨h0, -, hz⟩ := (himage i a _ (hLle (κ i a, s))).1 hm
        rw [hLz] at hz
        exact .inr (mem_iUnion.2 ⟨i, (a, s), ⟨h0, by
          linarith [mul_left_cancel₀ hε.ne' hz]⟩, rfl⟩)
      · simp only [not_exists] at hx
        exact .inl ⟨(hoff x _ (hLle (x, s)) hx).1 hm, trivial⟩
    · rintro ⟨⟨x, s⟩, h, rfl⟩
      refine ⟨?_, mem_range_self _⟩
      rcases h with ⟨⟨j, rfl⟩, -⟩ | h
      · exact (hoff _ _ (hLle ((S.point j).proj, s)) (hpoint j)).2 ⟨j, rfl⟩
      · obtain ⟨i, ⟨a, s'⟩, ⟨h0, hs⟩, hp⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
        refine (himage i a _ (hLle (κ i a, s'))).2
          ⟨h0, Arch.abs_le_one_of_height_nonneg ?_, ?_⟩
        · show 0 ≤ Arch.height (a 1)
          rw [← hs]
          exact s'.2.1
        · exact (hLz (κ i a, s')).trans (by rw [hs])
  have hrange : ⇑Ψ '' range L' = range L := by rw [← range_comp, hL]
  refine ⟨hκ, hΨinj.image_injective ?_, fun k q hq => ?_, ?_⟩
  · rw [image_inter hΨinj, hrange, hpicture, ← image_comp, hL]
  · rintro ⟨p, hp⟩
    refine hΨc k q hq ⟨(p.1, scale ε (cylinderCoord p.2)), ?_⟩
    exact (congrFun hL p).symm.trans (congrArg Ψ hp)
  -- what is covered
  refine EmbeddedRibbonGraph.strandsAlong_eq_of_comp (g := ⇑Ψ) (h := id) mdifferentiable_id
    ((W.withCollars hcol).bordism.contMDiff_cylinderPart.mdifferentiable (by simp))
    (Ψ.mdifferentiable (by simp)) hΨinj
    (fun y => (bijective_differential (Ψ.isLocalDiffeomorph y) (by simp)).1) ?_
  show W.graph.strandsAlong (collarModel 2) ⇑Ψ (range L') =
    (hκ.fingerGraph V).strandsAlong (collarModel 2) (⇑Ψ ∘ L') univ
  rw [hL]
  have hmem : ∀ m, m ∈ range L' ↔ Ψ m ∈ range L := fun m => by
    rw [← hrange, hΨinj.mem_set_image]
  have key : ∀ e, ∀ t ∈ W.graph.domain e, ∀ f, ∀ τ ∈ (hκ.fingerGraph V).domain f,
      Ψ (W.graph.curve e t) = L ((hκ.fingerGraph V).curve f τ) →
      ((W.graph.strandColour e,
        ⟨Ψ (W.graph.curve e t),
          differential (collarModel 2) (collarModel 2) Ψ (W.graph.curve e t) (W.graph.band e t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) Ψ (W.graph.curve e t)
          (W.graph.velocity e t)) '' Ioi 0) :
          UnrolledWeightModule r × TangentBundle (collarModel 2) W.Carrier × Set (E2 × E1)) =
        ((hκ.fingerGraph V).strandColour f,
        ⟨L ((hκ.fingerGraph V).curve f τ),
          differential (collarModel 2) (collarModel 2) L ((hκ.fingerGraph V).curve f τ)
            ((hκ.fingerGraph V).band f τ).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) L
          ((hκ.fingerGraph V).curve f τ) ((hκ.fingerGraph V).velocity f τ)) '' Ioi 0) := by
    intro e t ht f τ hτ heq
    rcases f with f | f
    · exact f.elim0
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective f
    have hband : (hκ.fingerGraph V).band (.inr (finSumFinEquiv x)) = fingerBand κ x := by
      show fingerBand κ (finSumFinEquiv.symm (finSumFinEquiv x)) = _
      rw [Equiv.symm_apply_apply]
    have hcolour : (hκ.fingerGraph V).strandColour (.inr (finSumFinEquiv x)) =
        Sum.elim S.colour (fun _ ↦ V) x := by
      show Sum.elim S.colour (fun _ ↦ V) (finSumFinEquiv.symm (finSumFinEquiv x)) = _
      rw [Equiv.symm_apply_apply]
    have hcurve : (hκ.fingerGraph V).curve (.inr (finSumFinEquiv x)) =
        fun u => (fingerBand κ x u).proj := funext fun u => by
      show ((hκ.fingerGraph V).band _ u).proj = _
      rw [hband]
    have hvel : ((hκ.fingerGraph V).velocity (.inr (finSumFinEquiv x)) τ : E2 × E1) =
        mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (fingerBand κ x u).proj) (Icc 0 1) τ
          (1 : ℝ) := by
      show mfderivWithin 𝓘(ℝ) (collarModel 2) _ (Icc 0 1) τ (1 : ℝ) = _
      rw [hcurve]
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := hτ
    rw [congrFun hcurve τ] at heq
    rw [hcolour, hvel, congrFun hcurve τ,
      show ((hκ.fingerGraph V).band (.inr (finSumFinEquiv x)) τ).2 =
      ((fingerBand κ x τ).2 : E2 × E1) from congrArg (fun q => (q τ).2) hband]
    rcases x with j | i
    · -- a vertical line
      set s := segmentHeight (S.sign j) τ
      set z := scale ε (cylinderCoord s)
      have hz : z.1 0 ≤ ε := hLle ((S.point j).proj, s)
      have hid := hΨid (S.point j).proj z hz (hpoint j)
      have hm : W.graph.curve e t = c ((S.point j).proj, z) :=
        hΨinj (heq.trans hid.eq_of_nhds.symm)
      obtain ⟨j', z', w, hcl, hpt, hbd, hvl, hw⟩ := hW.exists_lineData ht ⟨_, hm.symm⟩
      obtain ⟨hj, rfl⟩ := Prod.ext_iff.1 (hc.injective (hm.symm.trans hpt))
      obtain rfl : j = j' := S.injective_point hj
      have hd : ∀ v, differential (collarModel 2) (collarModel 2) Ψ (W.graph.curve e t) v = v :=
        fun v => by
          rw [hm, differential, hid.mfderiv_eq, mfderiv_id]
          rfl
      obtain ⟨l, hl, rfl⟩ := Bordism.exists_smul_heightVector (S.sign j) hw
      have hseg : differential (𝓡∂ 1) (𝓡∂ 1) (scale ε ∘ cylinderCoord) s
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight (S.sign j)) (Icc 0 1) τ (1 : ℝ)) =
            ε • Bordism.heightVector (S.sign j) := by
        refine (velocity_scaleCylinder hε hτ'
          ((contMDiffOn_segmentHeight _ τ hτ').mdifferentiableWithinAt (by simp))
          (D := ε * if S.sign j then 1 else -1) ?_).trans (mul_smul _ _ _)
        have h : HasDerivWithinAt (fun u : ℝ => ε * (1 - if S.sign j then 1 - u else u))
            (ε * if S.sign j then 1 else -1) (Icc 0 1) τ := by
          cases S.sign j
          · simpa using (((hasDerivAt_id τ).const_sub 1).const_mul ε).hasDerivWithinAt
          · simpa using ((hasDerivAt_id τ).const_mul ε).hasDerivWithinAt
        exact h.congr (fun u hu => by rw [coe_segmentHeight _ hu]) (by rw [coe_segmentHeight _ hτ'])
      have hv : (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (S.strandBand j u).proj) (Icc 0 1) τ
          (1 : ℝ) : E2 × E1) =
            ((0 : E2),
              mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight (S.sign j)) (Icc 0 1) τ (1 : ℝ)) := by
        show mfderivWithin 𝓘(ℝ) (collarModel 2)
          (fun u ↦ ((S.point j).proj, segmentHeight (S.sign j) u)) (Icc 0 1) τ (1 : ℝ) = _
        rw [mfderivWithin_prodMk (f := fun _ : ℝ ↦ (S.point j).proj) mdifferentiableWithinAt_const
          ((contMDiffOn_segmentHeight _ τ hτ').mdifferentiableWithinAt (by simp))
          (uniqueDiffOn_Icc one_pos τ hτ').uniqueMDiffWithinAt, mfderivWithin_const]
        rfl
      refine data_ext (k := l / ε) hcl heq ?_ (div_pos hl hε) ?_
      · refine (hd _).trans (hbd.trans ?_)
        refine Eq.symm ((W.differential_scaleCylinderPart hε _ (S.strandVector j) 0).trans ?_)
        rw [map_zero]
        rfl
      · refine (hd _).trans (hvl.trans (Eq.symm ?_))
        show (l / ε) • differential (collarModel 2) (collarModel 2) L _
          (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (S.strandBand j u).proj) (Icc 0 1) τ
            (1 : ℝ) : E2 × E1) = _
        rw [hv]
        refine (congrArg ((l / ε) • ·) ((W.differential_scaleCylinderPart hε
          ((S.point j).proj, s) 0 _).trans (congrArg _ (congrArg (Prod.mk _) hseg)))).trans ?_
        rw [← map_smul]
        refine congrArg _ (Prod.ext (smul_zero _) ?_)
        show (l / ε) • ε • Bordism.heightVector (S.sign j) = l • Bordism.heightVector (S.sign j)
        rw [smul_smul, div_mul_cancel₀ _ hε.ne']
    · -- an arch
      set b : ℝ := 2 * τ - 1 with hb
      have hpb : archPlace τ 1 = b := by simp [archPlace, hb]
      obtain ⟨hcl, hbd, l, hl, hvl⟩ :=
        hdata i e t ht (archPlace τ) _ (hLle (κ i (archPlace τ), archTime τ)) heq
      have hseg : differential (𝓡∂ 1) (𝓡∂ 1) (scale ε ∘ cylinderCoord) (archTime τ)
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) archTime (Icc 0 1) τ (1 : ℝ)) =
            ((2 : ℝ) * (ε * b)) • EuclideanSpace.single 0 1 := by
        refine velocity_scaleCylinder hε hτ'
          ((contMDiffOn_archTime τ hτ').mdifferentiableWithinAt (by simp)) ?_
        have h : HasDerivWithinAt (fun u : ℝ => ε * (1 - 2 * u * (1 - u))) (2 * (ε * b))
            (Icc 0 1) τ := by
          refine (((((hasDerivAt_id τ).const_mul 2).mul ((hasDerivAt_id τ).const_sub 1)).const_sub
            1).const_mul ε).hasDerivWithinAt.congr_deriv ?_
          simp [hb]
          ring
        exact h.congr (fun u hu => by rw [coe_archTime hu]) (by rw [coe_archTime hτ'])
      refine data_ext (k := l / 2) hcl heq ?_ (half_pos hl) ?_
      · refine hbd.trans (Eq.symm ?_)
        show differential (collarModel 2) (collarModel 2) L (κ i (archPlace τ), archTime τ)
          ((differential (𝓡 2) (𝓡 2) (κ i) (archPlace τ) (EuclideanSpace.single 0 1), (0 : E1))) = _
        refine (W.differential_scaleCylinderPart hε _ _ 0).trans ?_
        rw [map_zero]
      · refine hvl.trans (Eq.symm ?_)
        show (l / 2) • differential (collarModel 2) (collarModel 2) L
          (κ i (archPlace τ), archTime τ)
          (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (archBand κ i u).proj) (Icc 0 1) τ
            (1 : ℝ) : E2 × E1) = _
        rw [hκ.mfderivWithin_archBand i hτ']
        refine (congrArg ((l / 2) • ·) ((W.differential_scaleCylinderPart hε
          (κ i (archPlace τ), archTime τ) _ _).trans
            (congrArg _ (congrArg (Prod.mk _) hseg)))).trans ?_
        rw [← map_smul, ← map_smul, map_smul (differential (𝓡 2) (𝓡 2) (κ i) (archPlace τ))]
        refine congrArg _ (Prod.ext ?_ ?_)
        · rw [Prod.smul_fst, Prod.smul_fst, smul_smul, div_mul_cancel₀ _ two_ne_zero]
        · rw [Prod.smul_snd, Prod.smul_snd, smul_smul, smul_smul, hpb, ← mul_assoc,
            div_mul_cancel₀ _ two_ne_zero]
  have himg : ∀ m, m ∈ Ψ '' W.graph.image ∩ range L →
      ∃ f, ∃ τ ∈ (hκ.fingerGraph V).domain f, m = L ((hκ.fingerGraph V).curve f τ) := fun m hm => by
    rw [hpicture] at hm
    obtain ⟨p, h | h, rfl⟩ := hm
    · obtain ⟨f, τ, hτ, rfl⟩ := mem_iUnion.1 h
      exact ⟨f, τ, hτ, rfl⟩
    · exact Fin.elim0 (mem_iUnion.1 h).choose
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    obtain ⟨f, τ, hτ, heq⟩ := himg _
      ⟨⟨_, Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), rfl⟩, (hmem _).1 hU⟩
    exact ⟨f, τ, hτ, mem_univ _, key e t ht f τ hτ heq⟩
  · rintro ⟨f, τ, hτ, -, rfl⟩
    have hL' : L ((hκ.fingerGraph V).curve f τ) ∈ Ψ '' W.graph.image ∩ range L :=
      hpicture ▸ ⟨_, Or.inl (mem_iUnion.2 ⟨f, τ, hτ, rfl⟩), rfl⟩
    obtain ⟨⟨m, h | h, hm⟩, hr⟩ := hL'
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨e, t, ht, (hmem _).2 (hm ▸ hr), (key e t ht f τ hτ hm).symm⟩
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h
      exact absurd ⟨_, hm.symm⟩ (hΨc k p hp)

end Canon.DecoratedCobordism
