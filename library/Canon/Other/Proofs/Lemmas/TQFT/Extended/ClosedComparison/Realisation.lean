import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Filling
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Injective
import Canon.Other.Proofs.Lemmas.TQFT.Extended.EmbeddedManifold
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.ForgetOrientation

/-!
# Bordisms between closed Moore bordisms are slabs

A bordism between the curves of two closed oriented Moore bordisms, embedded straight near its
ends, is continued by the two cylinders to an oriented 2-bordism, with it as a straight slab. So
2-cells between closed oriented Moore bordisms are the morphisms of the bordism category between
their curves.

## Main results

* `TwoBordism.exists_slab_isEquivalent`.
-/

open Set Filter Topology Function TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

variable {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}

theorem MooreBordism.cylinder_agree_self
    (L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) :
    AgreeOn ((univ : Set ℝ) ×ˢ univ) L.toSubmanifold.cylinder L.toSubmanifold.cylinder :=
  .refl _ _

/-- The point of the cylinder on a curve over a point of a collar, at the height `h`. -/
def collarHeightPoint (L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty)
    (h : ℝ → ℝ) (p : L.closedManifold.Collar) : L.toSubmanifold.cylinder.Space :=
  endPoint L.cylinder_agree_self ⟨0, trivial⟩ (p.1, h (halfLineCoord p.2))

theorem incl_collarHeightPoint
    (L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) (h : ℝ → ℝ)
    (p : L.closedManifold.Collar) :
    L.toSubmanifold.cylinder.incl (collarHeightPoint L h p) =
      (h (halfLineCoord p.2), L.toSubmanifold.incl p.1) :=
  incl_endPoint _ _ trivial

theorem contMDiff_collarHeightPoint
    (L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    ContMDiff (collarModel 1) (𝓡 2) ∞ (collarHeightPoint L h) := fun p ↦
  (contMDiffAt_endPoint _ _ isOpen_univ (p := (p.1, h (halfLineCoord p.2))) trivial).comp p
    ((contMDiff_fst.prodMk (hh.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_snd))) p)

/-- The point of the cylinder at a height which runs with the orientation `oℝ` of the line
preserves orientation, once the parametrisation of the cylinder does. -/
theorem preservesOrientationAt_collarHeightPoint
    (L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) {oℝ : ManifoldOrientation 𝓘(ℝ) ℝ}
    {o : ManifoldOrientation (𝓡 2) L.toSubmanifold.cylinder.Space}
    (hho : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) oℝ (h ∘ halfLineCoord))
    (p : L.closedManifold.Collar)
    (hend : PreservesOrientationAt (L.toSubmanifold.orientation.prod oℝ) o
      (endPoint L.cylinder_agree_self ⟨0, trivial⟩) (p.1, h (halfLineCoord p.2))) :
    PreservesOrientationAt L.closedManifold.collarOrientation o (collarHeightPoint L h) p :=
  hend.comp (f := Prod.map id (h ∘ halfLineCoord))
    (((isOrientationPreserving_id L.toSubmanifold.orientation).prodMap hho mdifferentiable_id
      ((hh.contMDiff.comp contMDiff_halfLineCoord).mdifferentiable (n := ∞) (by simp))) p)
    ((contMDiffAt_endPoint _ _ isOpen_univ (p := (p.1, h (halfLineCoord p.2))) trivial
      ).mdifferentiableAt (by simp))
    ((mdifferentiable_id.prodMap
      ((hh.contMDiff.comp contMDiff_halfLineCoord).mdifferentiable (n := ∞) (by simp))) p)

/-- An embedded surface which runs straight through the curve of a closed Moore bordism along a
collar agrees there with the cylinder on the curve, if their orientations match. -/
theorem agreeOn_cylinder_of_collar
    {L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
    {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 1) ∞ W] {o : ManifoldOrientation (collarModel 1) W}
    {ox : ManifoldOrientation (collarModel 1) L.closedManifold.Collar}
    {P : SignedSubmanifold ℤˣ 2 SurfaceAmbient} {F : W → SurfaceAmbient}
    (hg₀ : ∀ w, F w ∈ fillingBand → ∃ g₀ : W → P.Space, P.incl ∘ g₀ =ᶠ[𝓝 w] F ∧
      MDifferentiableAt (collarModel 1) (𝓡 2) g₀ w ∧
      PreservesOrientationAt o P.orientation g₀ w)
    {c : L.closedManifold.Collar → W} {h : ℝ → ℝ}
    (hc : ContMDiff (collarModel 1) (collarModel 1) ∞ c)
    (hh : ContDiff ℝ ∞ h)
    (hform : ∀ p, halfLineCoord p.2 ≤ 1 → F (c p) =
      (h (halfLineCoord p.2), L.toSubmanifold.incl p.1))
    (hco : IsOrientationPreserving ox o c)
    (hend : ∀ p, PreservesOrientationAt ox L.toSubmanifold.cylinder.orientation
      (collarHeightPoint L h) p)
    {U : Set SurfaceAmbient} (hU : IsOpen U) (hUb : U ⊆ fillingBand)
    (hPF : ∀ q ∈ U, q ∈ P.carrier ↔ q ∈ range F)
    (hlow : ∀ w, F w ∈ U → ∃ p, halfLineCoord p.2 < 1 ∧ c p = w)
    (hsurj : ∀ q ∈ U, ∃ r : EuclideanHalfSpace 1, halfLineCoord r ≤ 1 ∧ h (halfLineCoord r) = q.1) :
    AgreeOn U P L.toSubmanifold.cylinder := by
  refine agreeOn_of_preservesOrientationAt (I := collarModel 1) (X := L.closedManifold.Collar)
    (o := ox) hU (fun q hq ↦ (hPF q hq).trans (mem_range_iff_mem_cylinder hform hlow hsurj hq))
    fun q hq hqP ↦ ?_
  obtain ⟨w, rfl⟩ := (hPF q hq).1 hqP
  obtain ⟨p, hp, rfl⟩ := hlow w hq
  obtain ⟨g₀, hg, hgd, hgo⟩ := hg₀ _ (hUb hq)
  refine ⟨p, g₀ ∘ c, collarHeightPoint L h, hg.self_of_nhds, ?_,
    hgd.comp p ((hc p).mdifferentiableAt (by simp)),
    ((contMDiff_collarHeightPoint L hh) p).mdifferentiableAt (by simp),
    hgo.comp (hco p) hgd ((hc p).mdifferentiableAt (by simp)), hend p⟩
  filter_upwards [hc.continuous.continuousAt.eventually hg,
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)).mem_nhds hp] with p' h1 h2
  exact h1.trans ((hform p' (le_of_lt h2)).trans (incl_collarHeightPoint L h p').symm)

namespace TwoBordism

/-- Every bordism between the curves of two closed oriented Moore bordisms is equivalent to a
straight slab of an oriented 2-bordism between them. -/
theorem exists_slab_isEquivalent (W : Bordism M.closedManifold N.closedManifold) :
    ∃ (S : TwoBordism M N) (h : S.IsStraight 0 12),
      Bordism.IsEquivalent W h.slab.toBordism := by
  obtain ⟨F, hF⟩ := W.forget.exists_isStraightFilling (M := M) (N := N)
  have hFs : ContMDiff (collarModel 1) 𝓘(ℝ, SurfaceAmbient) ∞ F := hF.contMDiff
  set Wi : Opens W.carrier := hF.band
  set oi : ManifoldOrientation (collarModel 1) Wi :=
    (-W.orientation).comap (Subtype.val : Wi → W.carrier) contMDiff_subtype_val
      fun z ↦ bijective_differential (Wi.isLocalDiffeomorph_val (n := (1 : ℕ∞ω)) z) one_ne_zero
  have hoi : IsOrientationPreserving oi (-W.orientation) (Subtype.val : Wi → W.carrier) :=
    ManifoldOrientation.isOrientationPreserving_comap _ _ _ _
  obtain ⟨P, hP, e, he, heo⟩ := exists_of_isEmbedding (d := 2) (by simp) oi
    (F := fun z : Wi ↦ F z) hF.contMDiff_band (hF.isEmbedding.comp IsEmbedding.subtypeVal)
    hF.injective_differential_band hF.isInteriorPoint_band
  have hPF : ∀ q ∈ fillingBand, q ∈ P.carrier ↔ q ∈ range F := fun q ↦ hF.mem_iff_of_range_band hP
  -- the two cylinders agree with the interior near the ends
  have hband : ∀ {w}, F w ∈ fillingBand → ∀ (L : SignedSubmanifold ℤˣ 2 SurfaceAmbient)
      (g : W.carrier → L.Space), AgreeOn fillingBand L P → L.incl ∘ g =ᶠ[𝓝 w] F →
      MDifferentiableAt (collarModel 1) (𝓡 2) g w →
      PreservesOrientationAt (-W.orientation) L.orientation g w := by
    intro w hw L g hL hg hgd
    set z : Wi := ⟨w, hw⟩
    have hvd := (Wi.isLocalDiffeomorph_val (n := ∞) z).mdifferentiableAt (I := collarModel 1)
      (J := collarModel 1) (by simp)
    refine PreservesOrientationAt.of_comp_right (x := z) (hoi z) ?_ hgd hvd
    refine preservesOrientationAt_of_hasSign (by simp) (g := e) ?_
      (e.mdifferentiable (by simp) z) (hgd.comp z hvd) (heo z) fun v a h ↦ ?_
    · filter_upwards [(continuous_subtype_val.tendsto z).eventually hg] with z' hz'
      exact (he z').trans hz'.symm
    · rw [he z] at h ⊢
      exact ((hL _ hw).2 v a).2 h
  have hg₀ : ∀ w, F w ∈ fillingBand → ∃ g₀ : W.carrier → P.Space, P.incl ∘ g₀ =ᶠ[𝓝 w] F ∧
      MDifferentiableAt (collarModel 1) (𝓡 2) g₀ w ∧
      PreservesOrientationAt (-W.orientation) P.orientation g₀ w := by
    intro w hw
    have hg : P.incl ∘ (fun w' ↦ P.pointNear (e ⟨w, hw⟩) (F w')) =ᶠ[𝓝 w] F := by
      filter_upwards [(isOpen_fillingBand.preimage hFs.continuous).mem_nhds hw] with w' hw'
      exact P.incl_pointNear _ ((hPF _ hw').2 (mem_range_self w'))
    have hgd := (P.contMDiffAt_of_incl (hFs.contMDiffAt.congr_of_eventuallyEq hg)).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
    exact ⟨_, hg, hgd, hband hw P _ (.refl _ _) hg hgd⟩
  set A := M.toSubmanifold.cylinder
  set B := N.toSubmanifold.cylinder
  have hlowU : IsOpen (belowHeight 1 ∩ fillingBand) :=
    (isOpen_belowHeight 1).inter isOpen_fillingBand
  have hhighU : IsOpen (fillingBand ∩ aboveHeight 11) :=
    isOpen_fillingBand.inter (isOpen_aboveHeight 11)
  have hPA : AgreeOn (belowHeight 1 ∩ fillingBand) P A := by
    refine agreeOn_cylinder_of_collar (o := -W.orientation)
      (ox := -M.closedManifold.collarOrientation) hg₀ (c := W.inCollar) (h := fun r ↦ r)
      W.isLocalDiffeomorph_inCollar.contMDiff contDiff_id hF.inCollar
      (isOrientationPreserving_neg_neg_iff.2 W.isOrientationPreserving_inCollar)
      (fun p ↦ preservesOrientationAt_neg_left_iff.2 (preservesOrientationAt_collarHeightPoint M
        contDiff_id isOrientationPreserving_halfLineCoord p
        (preservesOrientation_endPoint _ _ isOpen_univ (p := (p.1, halfLineCoord p.2)) trivial)))
      hlowU inter_subset_right (fun q hq ↦ hPF q hq.2) (fun w hw ↦ hF.low w hw.1) fun q hq ↦
        ⟨halfLineMk q.1, ?_, ?_⟩ <;>
    rw [halfLineCoord_mk, max_eq_left hq.2.1.le]
    exact le_of_lt hq.1
  have hPB : AgreeOn (fillingBand ∩ aboveHeight 11) P B := by
    refine agreeOn_cylinder_of_collar (o := -W.orientation)
      (ox := N.closedManifold.collarOrientation) hg₀ (c := W.outCollar) (h := fun r ↦ 12 - r)
      W.isLocalDiffeomorph_outCollar.contMDiff (contDiff_const.sub contDiff_id) hF.outCollar
      W.isOrientationReversing_outCollar
      (fun p ↦ preservesOrientationAt_collarHeightPoint N (contDiff_const.sub contDiff_id)
        (oℝ := -ManifoldOrientation.real) ?_ p ?_)
      hhighU inter_subset_left (fun q hq ↦ hPF q hq.1) (fun w hw ↦ hF.high w hw.2) fun q hq ↦ ?_
    · exact IsOrientationPreserving.comp (g := fun r : ℝ ↦ 12 - r)
        (fun r ↦ preservesOrientationAt_line_of_deriv_neg (by simp))
        isOrientationPreserving_halfLineCoord
        ((contDiff_const.sub contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp))
        ((contMDiff_halfLineCoord (n := ∞)).mdifferentiable (by simp))
    · rw [← ManifoldOrientation.neg_prod_right]
      exact preservesOrientationAt_neg_left_iff.2
        (preservesOrientation_endPoint _ _ isOpen_univ (p := (p.1, 12 - halfLineCoord p.2)) trivial)
    · have h1 : q.1 < 12 := hq.1.2
      have h2 : 11 < q.1 := hq.2
      refine ⟨halfLineMk (12 - q.1), ?_, ?_⟩ <;> rw [halfLineCoord_mk, max_eq_left (by linarith)]
      · linarith
      · ring
  obtain ⟨S, hst, hSP, hFS, hSF⟩ := hF.exists_twoBordism hPF hPA hPB
  obtain ⟨φ, hval, hin, hout⟩ : ∃ φ : W.carrier ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ hst.slab.Space,
      (∀ w, S.surfaceVal (hst.slab.val (φ w)) = F w) ∧
      (∀ x, φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] hst.slab.inIncl) ∧
      ∀ y, φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] hst.slab.outIncl := hF.exists_diffeomorph hst hFS hSF
  suffices h : ∀ w, PreservesOrientationAt W.orientation hst.slab.orientation φ w from
    ⟨S, hst, φ, h, hin, hout⟩
  -- the diffeomorphism preserves the orientations
  intro w
  have hφd : ∀ w, MDifferentiableAt (collarModel 1) (collarModel 1) φ w :=
    φ.mdifferentiable (by simp)
  by_cases hw : F w ∈ fillingBand
  · let j : W.carrier → S.toSubmanifold.Space := fun w' ↦ S.toSubmanifold.point (F w') (hFS w')
    have hjd : MDifferentiableAt (collarModel 1) (𝓡 2) j w :=
      ((S.toSubmanifold.contMDiff_of_incl hFs) w).mdifferentiableAt (by simp)
    have hjo : PreservesOrientationAt W.orientation (-S.toSubmanifold.orientation) j w :=
      preservesOrientationAt_neg_left_iff.1
        (hband hw S.toSubmanifold j hSP (.of_forall fun _ ↦ rfl) hjd)
    have hvj : hst.slab.val ∘ φ = S.surfaceEquiv ∘ j := funext fun w' ↦
      S.isEmbedding_surfaceVal.injective ((hval w').trans (S.surfaceVal_surfaceEquiv (j w')).symm)
    refine PreservesOrientationAt.of_comp_left (g := hst.slab.val)
      (hst.slab.isOrientationPreserving_val _) ?_
      ((hst.slab.contMDiff_val _).mdifferentiableAt (by simp)) (hφd w)
    rw [hvj]
    exact PreservesOrientationAt.comp (g := S.surfaceEquiv)
      (S.isOrientationPreserving_surfaceEquiv _) hjo (S.surfaceEquiv.mdifferentiable (by simp) _)
      hjd
  rcases le_or_gt (F w).1 0 with h0 | h0
  · obtain ⟨⟨x, t⟩, hp, rfl⟩ := hF.low w (h0.trans_lt one_pos)
    rw [hF.inCollar _ hp.le] at h0
    obtain rfl : t = 0 := halfLineCoord_eq_zero.1 (le_antisymm h0 (halfLineCoord_nonneg _))
    exact PreservesOrientationAt.of_comp_right (W.isOrientationPreserving_inCollar _) (g := φ)
      (PreservesOrientationAt.congr (hst.slab.isOrientationPreserving_inIncl _) (hin x)) (hφd _)
      ((W.isLocalDiffeomorph_inCollar (x, 0)).mdifferentiableAt (by simp))
  · have h12 : 12 ≤ (F w).1 := le_of_not_gt fun h ↦ hw ⟨h0, h⟩
    obtain ⟨⟨y, t⟩, hp, rfl⟩ := hF.high w (by linarith)
    rw [hF.outCollar _ hp.le] at h12
    obtain rfl : t = 0 := halfLineCoord_eq_zero.1
      (le_antisymm (by linarith) (halfLineCoord_nonneg _))
    exact preservesOrientationAt_neg_neg_iff.1 (PreservesOrientationAt.of_comp_right
      (W.isOrientationReversing_outCollar _) (g := φ)
      (PreservesOrientationAt.congr (hst.slab.isOrientationReversing_outIncl _) (hout y)) (hφd _)
      ((W.isLocalDiffeomorph_outCollar (y, 0)).mdifferentiableAt (by simp)))

end TwoBordism

/-- Every morphism between the curves of closed oriented Moore bordisms is the class of a
2-cell. -/
theorem TwoCell.toBord_surjective : Surjective (TwoCell.toBord (M := M) (N := N)) := by
  intro f
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨S, h, he⟩ := TwoBordism.exists_slab_isEquivalent W
  exact ⟨TwoCell.mk S, (TwoCell.toBord_mk h).trans (Bord.homMk_sound he.symm)⟩

end Canon
