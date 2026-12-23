/-
The fundamental group of a region of a curve system, with the loops along its sides.
-/
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.BasedPaths
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.RegionParity

/-!
# The fundamental group of a region

A region is a closed oriented surface without the centres of the discs of its sides, and the
circle of a disc is the loop along the band at that side.  So the group of the region is free on
handles and all its sides but one, the loops along the sides being, up to inversion, the
peripheral words.

## Main statements

* `ConjectureProofs.SymplecticVolume.exists_regionGroup`: the group with its loops.
* `ConjectureProofs.SymplecticVolume.exists_sideRegion_eq`: every region has a side.
-/

noncomputable section

open Set Function Filter Topology Module Canon Metric Surface
open scoped Manifold ContDiff unitInterval

namespace ConjectureProofs.SymplecticVolume

/-- An element representing a map of the circle is its loop carried along a path. -/
theorem eq_basedClass_of_representsLoop {Y : Type*} [TopologicalSpace Y] {y : Y}
    {g : FundamentalGroup Y y} {c : C(Circle, Y)} (hg : FundamentalGroup.RepresentsLoop g c) :
    ∃ q : Path.Homotopic.Quotient y (c 1),
      g = basedClass q (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)) := by
  obtain ⟨q, hq⟩ := hg
  refine ⟨.mk q, ?_⟩
  have hg' := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm hq
  rw [MulEquiv.symm_apply_apply] at hg'
  rw [hg']
  simp [FundamentalGroup.fundamentalGroupMulEquivOfPath, CategoryTheory.Groupoid.isoEquivHom,
    CategoryTheory.Iso.conj, CategoryTheory.Iso.homCongr, basedClass,
    -CategoryTheory.Groupoid.inv_eq_inv]
  rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X} {e : Fin C.numCurves → ℝ × ℝ → X}

/-- A turn of radius one as a point of the circle. -/
theorem circlePlane_exp (t : ℝ) :
    circlePlane (Circle.exp (2 * Real.pi * t)) = turnPolar (t, 1) := by
  ext i
  fin_cases i <;> simp [circlePlane, turnPolar, Complex.orthonormalBasisOneI_repr_apply,
    Complex.exp_re, Complex.exp_im]

/-- A region holds a side of one of the curves, if there are curves. -/
theorem exists_sideRegion_eq [T2Space X] [ConnectedSpace X]
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hn : 0 < C.numCurves) {V : Set X}
    (hV : V ∈ C.regions) : ∃ k, sideRegion (e := e) k = V := by
  by_cases hc : closure V ⊆ V
  · have huniv := IsClopen.eq_univ ⟨isClosed_of_closure_subset hc, CurveSystem.isOpen_region hV⟩
      (CurveSystem.isConnected_region hV).1.nonempty
    exact absurd (mem_iUnion.2 ⟨⟨0, hn⟩, 0, rfl⟩ : C.curve ⟨0, hn⟩ 0 ∈ C.support)
      ((CurveSystem.isConnected_region hV).2 (huniv.ge trivial))
  obtain ⟨x, hx, hxP⟩ := not_subset.1 hc
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((CurveSystem.closure_region_subset hV hx).resolve_left hxP)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hx _ (he i).1.isLocalDiffeomorph.isOpen_range
    ⟨(t, 0), ((he i).2 t).trans ht⟩
  have h0 : q.2 ≠ 0 := fun h =>
    (CurveSystem.isConnected_region hV).2 hq ((CurveSystem.band_mem_support_iff he hd).2 h)
  obtain ⟨b, hb⟩ := band_mem_sideRegion he hd i h0
  exact ⟨(i, b), (connectedComponentIn_eq hb).trans
    (CurveSystem.eq_connectedComponentIn hV hq).symm⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]

/-- **The group of a region.**  The group of a region with a side is free on `2 h` handle
generators and one generator fewer than it has sides, its Euler characteristic is
`2 - 2 h - (m + 1)`, and the loop along each side, carried along a path in the region, is the
peripheral word or its inverse. -/
theorem exists_regionGroup (o : ManifoldOrientation (𝓡 2) X)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) {V : Set X} (hV : V ∈ C.regions)
    (hside : ∃ k, sideRegion (e := e) k = V) :
    ∃ (h m : ℕ) (en : Fin (m + 1) ≃ {k : Fin C.numCurves × Bool // sideRegion (e := e) k = V})
      (x : V) (Φ : FundamentalGroup V x ≃* FreeGroup ((Fin h ⊕ Fin h) ⊕ Fin m))
      (s : Fin (m + 1) → ℤˣ),
      HasEulerChar V (2 - 2 * (h : ℤ) - ((m + 1 : ℕ) : ℤ)) ∧
      ∀ j, ∃ (p : V) (q : Path.Homotopic.Quotient x p) (L : Path p p),
        (∀ t : I, (L t : X) = e (en j).1.1 ((t : ℝ), coreSide (en j).1.2)) ∧
        Φ.symm (peripheralWord h m j ^ (s j : ℤ)) = basedClass q (.mk L) := by
  classical
  obtain ⟨D⟩ := nonempty_bandCapping
    (S := ({ carrier := X, orientation := o } : ClosedOrientedManifold 2)) e (fun i => (he i).1) hd
  obtain ⟨x, hx⟩ := (CurveSystem.isConnected_region hV).1.nonempty
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) D.surface.carrier
  set W := connectedComponent (D.toFun x)
  let U : TopologicalSpace.Opens D.surface.carrier := ⟨W, isOpen_connectedComponent⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := D.toFun x)).isCompact
  let T : ClosedOrientedManifold 2 :=
    { carrier := U, orientation := D.surface.orientation.restrict U }
  have : ConnectedSpace T.carrier :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := D.toFun x))
  obtain ⟨h, f, -⟩ := StandardSurface.exists_diffeomorph_standardSurface T
  have hT : Surface.IsOfType U h 0 0 :=
    (StableMappingClass.isOfType_closedModel h).of_homeomorph f.toHomeomorph.symm
  have hVc : V ⊆ coreCompl e :=
    (CurveSystem.isConnected_region hV).2.trans_eq (CurveSystem.coreCompl_eq he).symm
  have himg := CurveSystem.image_region D he hV hx
  have hne : ∀ k : Fin C.numCurves × Bool, e k.1 (0, coreSide k.2) ∉ C.support := fun k h' =>
    coreSide_ne_zero k.2 ((CurveSystem.band_mem_support_iff he hd).1 h')
  have hD : ∀ (k : Fin C.numCurves × Bool) (t : ℝ),
      D.toFun (e k.1 (t, coreSide k.2)) = D.disc k (turnPolar (t, 1)) := fun k t => by
    rw [D.toFun_band k.1 k.2 (t, coreSide k.2) (by rw [coreSide_mul_self]; norm_num),
      coreSide_mul_self]
  have hcont : ∀ k, Continuous (D.disc k) := fun k =>
    (D.isLocalDiffeomorph_disc k).contMDiff.continuous
  -- a disc lies in the component exactly when its side is in the region
  have hiff : ∀ k : Fin C.numCurves × Bool,
      (D.disc k 0 ∈ W ↔ sideRegion (e := e) k = V) := fun k => by
    have hcomp : connectedComponent (D.toFun (e k.1 (0, coreSide k.2))) =
        connectedComponent (D.disc k 0) :=
      (connectedComponent_eq ((isPreconnected_range (hcont k)).subset_connectedComponent
          ⟨0, rfl⟩ ⟨_, (hD k 0).symm⟩)).symm
    constructor
    · intro h
      have hW : D.toFun (e k.1 (0, coreSide k.2)) ∈ W := by
        change _ ∈ connectedComponent (D.toFun x)
        rw [connectedComponent_eq h, ← hcomp]
        exact mem_connectedComponent
      have hcc : e k.1 (0, coreSide k.2) ∈ coreCompl e := CurveSystem.coreCompl_eq he ▸ hne k
      have hnc : D.toFun (e k.1 (0, coreSide k.2)) ∉ (D.centres : Set D.surface.carrier) := by
        rw [BandCapping.coe_centres]
        exact D.mapsTo_toFun hcc
      obtain ⟨z, hz, hze⟩ := himg.ge ⟨hW, hnc⟩
      have hzeq : z = e k.1 (0, coreSide k.2) := by
        rw [← D.leftInvOn (hVc hz), hze, D.leftInvOn hcc]
      exact (CurveSystem.eq_connectedComponentIn hV (hzeq ▸ hz)).symm
    · intro h
      have hmem : e k.1 (0, coreSide k.2) ∈ V :=
        h ▸ mem_connectedComponentIn (show _ ∈ C.supportᶜ from hne k)
      have hW : D.toFun (e k.1 (0, coreSide k.2)) ∈ W := (himg.le ⟨_, hmem, rfl⟩).1
      change _ ∈ connectedComponent (D.toFun x)
      rw [connectedComponent_eq hW, hcomp]
      exact mem_connectedComponent
  let K := {k : Fin C.numCurves × Bool // sideRegion (e := e) k = V}
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 1 := by
    obtain ⟨k, hk⟩ := hside
    exact Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨⟨k, hk⟩⟩)
  let en : Fin (m + 1) ≃ K := (finCongr hm.symm).trans (Fintype.equivFin K).symm
  -- the discs in the component
  have hmemW : ∀ (j : Fin (m + 1)) v, D.disc (en j).1 v ∈ W := fun j v => by
    change _ ∈ connectedComponent (D.toFun x)
    rw [connectedComponent_eq ((hiff (en j).1).2 (en j).2)]
    exact (isPreconnected_range (hcont _)).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
  let E : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → U := fun j v => ⟨D.disc (en j).1 v, hmemW j v⟩
  have hE : ∀ j, IsOpenEmbedding (E j) := fun j =>
    IsOpenEmbedding.of_comp _ U.2.isOpenEmbedding_subtypeVal
      (((D.isLocalDiffeomorph_disc (en j).1).isLocalHomeomorph).isOpenEmbedding_of_injective
        (D.injective_disc _))
  have hEd : Pairwise fun i j =>
      Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) := fun i j hij => by
    refine disjoint_left.2 fun y ⟨v, _, hv⟩ ⟨w, _, hw⟩ => ?_
    exact disjoint_left.1
      (D.disjoint_disc (fun h => hij (en.injective (Subtype.ext h)))) ⟨v, congrArg Subtype.val hv⟩
      ⟨w, congrArg Subtype.val hw⟩
  have hcentre : (fun y : U => (y : D.surface.carrier)) '' (range fun j => E j 0)ᶜ =
      W \ (D.centres : Set D.surface.carrier) := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun hc => hy ?_⟩
      rw [BandCapping.coe_centres] at hc
      obtain ⟨k, hk⟩ := hc
      have hk' : D.disc k 0 = (y : D.surface.carrier) := hk
      exact ⟨en.symm ⟨k, (hiff k).1 (hk' ▸ y.2)⟩, Subtype.ext (by
        simp only [E, Equiv.apply_symm_apply]; exact hk)⟩
    · rintro ⟨hy, hc⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rintro ⟨j, hj⟩
      exact hc (by rw [BandCapping.coe_centres]; exact ⟨(en j).1, congrArg Subtype.val hj⟩)
  have hι' : ∀ v : V, D.toFun v ∈ W := fun v => (himg.le ⟨v, v.2, rfl⟩).1
  let ι : V → U := fun v => ⟨D.toFun v, hι' v⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp ((D.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
        fun v => hVc v.2).subtype_mk _) continuous_subtype_val
      (IsEmbedding.subtypeVal.comp (D.homeomorphImage hVc).isEmbedding : _)
  have hιr : range ι = (range fun j => E j 0)ᶜ := by
    refine (Subtype.val_injective.image_injective) (hcentre ▸ ?_)
    rw [← range_comp, ← himg]
    exact Set.ext fun y => ⟨fun ⟨v, hv⟩ => ⟨v, v.2, hv⟩, fun ⟨v, hv, hy⟩ => ⟨⟨v, hv⟩, hy⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv_freeGroup_punctured hT hι hE hEd hιr ⟨x, hx⟩
  choose s hs using hΦ
  refine ⟨h, m, en, ⟨x, hx⟩, Φ, s, ?_, fun j => ?_⟩
  · have hχ : HasEulerChar U (2 - 2 * (h : ℤ)) :=
      (StandardSurface.hasEulerChar_surface h).of_homeomorph f.toHomeomorph.symm
    set PW := Finset.univ.image fun j => D.disc (en j).1 0
    have hcard : PW.card = m + 1 := by
      rw [Finset.card_image_of_injective _ fun i j hij => ?_, Finset.card_univ, Fintype.card_fin]
      exact en.injective (Subtype.ext (by_contra fun hne => disjoint_left.1 (D.disjoint_disc hne)
        (mem_range_self 0) ⟨0, hij.symm⟩))
    have hset : W \ (PW : Set D.surface.carrier) = D.toFun '' V := by
      rw [himg]
      refine Set.ext fun y => and_congr_right fun hy => not_congr ⟨fun hc => ?_, fun hc => ?_⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
        rw [BandCapping.coe_centres]
        exact ⟨_, rfl⟩
      · rw [BandCapping.coe_centres] at hc
        obtain ⟨k, rfl⟩ := hc
        exact Finset.mem_image.2 ⟨en.symm ⟨k, (hiff k).1 hy⟩, Finset.mem_univ _, by simp⟩
    have h' := ((HasEulerChar.diff_finset isOpen_connectedComponent PW (fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hmemW j 0) hχ).of_homeomorph (Homeomorph.setCongr hset)).of_homeomorph
        (D.homeomorphImage hVc).symm
    rwa [hcard] at h'
  · have hmem : ∀ z, D.disc (en j).1 (circlePlane z) ∈ (range fun k => D.disc k 0)ᶜ := by
      rintro z ⟨k, hk⟩
      rcases eq_or_ne k (en j).1 with rfl | hne'
      · have := congrArg norm (D.injective_disc _ hk)
        simp [norm_circlePlane] at this
      · exact disjoint_left.1 (D.disjoint_disc hne') ⟨0, rfl⟩ ⟨_, hk.symm⟩
    have hinv : ∀ z, D.invFun (D.disc (en j).1 (circlePlane z)) ∈ V := fun z => by
      obtain ⟨v, hv, hve⟩ := himg.ge
        ⟨hmemW j (circlePlane z), by rw [BandCapping.coe_centres]; exact hmem z⟩
      rw [← hve, D.leftInvOn (hVc hv)]
      exact hv
    let c : C(Circle, V) := ⟨fun z => ⟨_, hinv z⟩,
      (D.contMDiffOn_invFun.continuousOn.comp_continuous
        ((hcont _).comp continuous_circlePlane) hmem).subtype_mk _⟩
    obtain ⟨q, hq⟩ := eq_basedClass_of_representsLoop
      (hs j c fun z => Subtype.ext (D.rightInvOn (hmem z)))
    refine ⟨c 1, q, _, fun t => ?_, hq⟩
    show D.invFun (D.disc (en j).1 (circlePlane (Circle.exp (2 * Real.pi * t)))) = _
    rw [circlePlane_exp, ← hD, D.leftInvOn]
    exact CurveSystem.coreCompl_eq he ▸ fun h' =>
      coreSide_ne_zero (en j).1.2 ((CurveSystem.band_mem_support_iff he hd).1 h')

end ConjectureProofs.SymplecticVolume

end
