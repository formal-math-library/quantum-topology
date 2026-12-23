import Canon.Other.Proofs.Lemmas.TQFT.Bordism.ForgetOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.OrientationDouble
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ComponentData

/-!
# The components of an unoriented surface and their sheets

Each component of an unoriented bordism has its boundary circles, its Euler characteristic and
the components of the oriented double over it: two if it is orientable, with the relative
orientations of the circles read off from them, and one if not.

## Main definitions

* `UnorientedBordism.outComponent`, `UnorientedBordism.sheetBase`.

## Main results

* `exists_componentsMap`: clopen embeddings embed the components with their data;
* `UnorientedBordism.IsEquivalent.exists_componentsEquiv`: equivalent bordisms have the same data;
* `subsingleton_sheetFibre`: a component met by a map which an orientation-reversing involution of
  its source leaves unchanged has one sheet;
* `exists_sheet_forget`: an oriented bordism has two sheets, told apart by the chosen lift.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.UnorientedBordism

variable {X Y : ClosedManifold 1} (W : UnorientedBordism X Y)

/-- The component of the bordism at a component of the outgoing end. -/
def outComponent : ConnectedComponents Y.carrier → ConnectedComponents W.carrier :=
  (W.isOpenEmbedding_outCollar.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (0 : EuclideanHalfSpace 1))))
    : Continuous fun y : Y.carrier ↦ W.outCollar (y, 0)).connectedComponentsMap

/-- The component under a component of the oriented double. -/
def sheetBase : ConnectedComponents W.orientationDouble.carrier → ConnectedComponents W.carrier :=
  (OrientationCover.continuous_base (I := collarModel 1) (M := W.carrier)).connectedComponentsMap

section Map

variable {X₁ Y₁ X₂ Y₂ : ClosedManifold 1} {W₁ : UnorientedBordism X₁ Y₁}
  {W₂ : UnorientedBordism X₂ Y₂} {j : W₁.carrier → W₂.carrier} {i : Y₁.carrier → Y₂.carrier}

/-- A clopen embedding of a bordism which agrees near its outgoing end with a map of the ends
embeds the components, with their circles, Euler characteristics and sheets. -/
theorem exists_componentsMap (hj : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ j)
    (hjinj : Injective j) (hi : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ i)
    (hout : ∀ y, j ∘ W₁.outCollar =ᶠ[𝓝 (y, 0)] W₂.outCollar ∘ Prod.map i id) :
    ∃ (e : ConnectedComponents W₁.carrier → ConnectedComponents W₂.carrier)
      (eD : ConnectedComponents W₁.orientationDouble.carrier →
        ConnectedComponents W₂.orientationDouble.carrier),
      Injective e ∧ Injective eD ∧
      (∀ w, e (ConnectedComponents.mk w) = ConnectedComponents.mk (j w)) ∧
      (∀ y, e (W₁.outComponent (ConnectedComponents.mk y)) =
        W₂.outComponent (ConnectedComponents.mk (i y))) ∧
      (∀ q, eD (W₁.orientationDouble.outComponent (ConnectedComponents.mk q)) =
        W₂.orientationDouble.outComponent (ConnectedComponents.mk
          (OrientationCover.map i (hi.mdifferentiable (by simp))
            (fun y ↦ bijective_differential (hi y) (by simp)) q))) ∧
      (∀ d, W₂.sheetBase (eD d) = e (W₁.sheetBase d)) ∧
      (∀ d c, W₂.sheetBase d = e c → d ∈ range eD) ∧
      ∀ c χ, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set W₁.carrier) χ →
        HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {e c} : Set W₂.carrier) χ := by
  have inj : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [T2Space B]
      {f : A → B} (hc : Continuous f), IsOpenMap f → Injective f →
        Injective hc.connectedComponentsMap := by
    intro A B _ _ _ _ f hc ho hf u v huv
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe u
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe v
    have hsub : connectedComponent (f x) ⊆ range f :=
      IsClopen.connectedComponent_subset
        ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩ (mem_range_self x)
    have hpre : IsPreconnected (f ⁻¹' connectedComponent (f x)) := by
      rw [← (hc.isClosedEmbedding hf).isEmbedding.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponent
    exact (ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent
      mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 huv.symm))).symm
  have hd : MDifferentiable (collarModel 1) (collarModel 1) j := hj.mdifferentiable (by simp)
  have hb : ∀ w, Bijective (differential (collarModel 1) (collarModel 1) j w) := fun w ↦
    bijective_differential (hj w) (by simp)
  have hjs : ContMDiff (collarModel 1) (collarModel 1) ∞
      (j ∘ OrientationCover.base (I := collarModel 1) (M := W₁.carrier)) := fun q ↦
    (hj.contMDiff _).comp q (OrientationCover.isLocalDiffeomorph_base q).contMDiffAt
  set M := OrientationCover.map (I := collarModel 1) j hd hb
  have hMl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ M := fun q ↦
    OrientationCover.isLocalDiffeomorphAt_lift (by simp) hjs
      ((OrientationCover.isLocalDiffeomorph_base q).comp _ _ (hj _))
  have hMflip : ∀ q, M (OrientationCover.flip q) = OrientationCover.flip (M q) :=
    OrientationCover.map_flip (hj.contMDiff.of_le (by simp))
  have hMinj : Injective M := fun p q hpq ↦ by
    rcases OrientationCover.eq_or_eq_flip (p := p) (q := q)
      (hjinj (congrArg OrientationCover.base hpq)) with e | e
    · exact e
    · rw [e, hMflip] at hpq
      exact absurd hpq (OrientationCover.flip_ne _)
  have : CompactSpace (OrientationCover (collarModel 1) W₁.carrier) :=
    inferInstanceAs (CompactSpace W₁.orientationDouble.carrier)
  have : T2Space (OrientationCover (collarModel 1) W₂.carrier) :=
    inferInstanceAs (T2Space W₂.orientationDouble.carrier)
  refine ⟨hj.contMDiff.continuous.connectedComponentsMap,
    hMl.contMDiff.continuous.connectedComponentsMap,
    inj hj.contMDiff.continuous hj.isOpenMap hjinj,
    inj hMl.contMDiff.continuous hMl.isOpenMap hMinj, fun w ↦ rfl,
    fun y ↦ congrArg ConnectedComponents.mk (hout y).eq_of_nhds, fun q ↦ ?_, fun d ↦ ?_,
    fun d c hdc ↦ ?_, fun c χ hχ ↦ ?_⟩
  · set mi := OrientationCover.map i (hi.mdifferentiable (by simp))
      (fun y ↦ bijective_differential (hi y) (by simp))
    refine congrArg ConnectedComponents.mk ?_
    set o := -Y₁.orientationDouble.collarOrientation
    set o' := -Y₂.orientationDouble.collarOrientation
    have his : ContMDiff (𝓡 1) (𝓡 1) ∞ (i ∘ OrientationCover.base (I := 𝓡 1) (M := Y₁.carrier)) :=
      fun q ↦ (hi.contMDiff _).comp q (OrientationCover.isLocalDiffeomorph_base q).contMDiffAt
    have hmil : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ mi := fun q ↦
      OrientationCover.isLocalDiffeomorphAt_lift (by simp) his
        ((OrientationCover.isLocalDiffeomorph_base q).comp _ _ (hi _))
    let mc : Y₁.orientationDouble.Collar → Y₂.orientationDouble.Collar := Prod.map mi id
    have hmcl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ mc :=
      hmil.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
    have hmco : IsOrientationPreserving Y₁.orientationDouble.collarOrientation
        Y₂.orientationDouble.collarOrientation mc :=
      (OrientationCover.isOrientationPreserving_lift (his.of_le (by simp))).prodMap
        (isOrientationPreserving_id _) (hmil.mdifferentiable (by simp)) mdifferentiable_id
    have h₁ := isLocalDiffeomorph_liftedCollar o W₁.isLocalDiffeomorph_outCollar
    have h₂ := isLocalDiffeomorph_liftedCollar o' W₂.isLocalDiffeomorph_outCollar
    let F := M ∘ liftedCollar o W₁.isLocalDiffeomorph_outCollar
    let G := liftedCollar o' W₂.isLocalDiffeomorph_outCollar ∘ mc
    have hFd : MDifferentiableAt (collarModel 1) (collarModel 1) F (q, 0) :=
      ((hMl _).mdifferentiableAt (by simp)).comp _ ((h₁ (q, 0)).mdifferentiableAt (by simp))
    have hGd : MDifferentiableAt (collarModel 1) (collarModel 1) G (q, 0) :=
      ((h₂ _).mdifferentiableAt (by simp)).comp _ ((hmcl (q, 0)).mdifferentiableAt (by simp))
    have hF : PreservesOrientationAt o OrientationCover.orientation F (q, 0) :=
      (OrientationCover.preservesOrientationAt_lift (hjs.of_le (by simp)) _).comp
        (isOrientationPreserving_liftedCollar o W₁.isLocalDiffeomorph_outCollar _)
        ((hMl _).mdifferentiableAt (by simp)) ((h₁ (q, 0)).mdifferentiableAt (by simp))
    have hG : PreservesOrientationAt o OrientationCover.orientation G (q, 0) :=
      PreservesOrientationAt.comp
        (isOrientationPreserving_liftedCollar o' W₂.isLocalDiffeomorph_outCollar _)
        (isOrientationPreserving_neg_neg_iff.2 hmco (q, 0))
        ((h₂ _).mdifferentiableAt (by simp)) ((hmcl (q, 0)).mdifferentiableAt (by simp))
    have hev : OrientationCover.base ∘ F =ᶠ[𝓝 (q, 0)] OrientationCover.base ∘ G :=
      (ClosedManifold.isLocalDiffeomorph_collarBase.contMDiff.continuous.continuousAt
        (x := (q, 0))).eventually (hout q.base)
    -- two positive lifts of the same map
    have hbase : ∀ {H : Y₁.orientationDouble.Collar → OrientationCover (collarModel 1) W₂.carrier},
        MDifferentiableAt (collarModel 1) (collarModel 1) H (q, 0) →
        PreservesOrientationAt o OrientationCover.orientation H (q, 0) →
        PreservesOrientation (differential (collarModel 1) (collarModel 1)
          (OrientationCover.base ∘ H) (q, 0)).toLinearMap (o.orient (q, 0)) (H (q, 0)).orient := by
      intro H hHd hH
      rw [differential_comp
        ((OrientationCover.isLocalDiffeomorph_base (n := 1) _).contMDiffAt.mdifferentiableAt
          (by simp)) hHd, ContinuousLinearMap.toLinearMap_comp]
      exact PreservesOrientation.comp hH (OrientationCover.preservesOrientation_base _)
    have hG' := hbase hGd hG
    rw [show differential (collarModel 1) (collarModel 1) (OrientationCover.base ∘ G) (q, 0) =
      differential (collarModel 1) (collarModel 1) (OrientationCover.base ∘ F) (q, 0) from
        hev.symm.mfderiv_eq] at hG'
    exact OrientationCover.ext hev.eq_of_nhds ((hbase hFd hF).unique hG')
  · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    rfl
  · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨w', hw'⟩ := IsClopen.connectedComponent_subset
      ⟨(isCompact_range hj.contMDiff.continuous).isClosed, hj.isOpenMap.isOpen_range⟩
      (mem_range_self w) (ConnectedComponents.coe_eq_coe'.1 hdc)
    obtain ⟨p, rfl⟩ : ∃ p : OrientationCover (collarModel 1) W₁.carrier, p.base = w' :=
      ⟨⟨w', (Module.finBasis ℝ _).orientation⟩, rfl⟩
    rcases OrientationCover.eq_or_eq_flip (p := M p) (q := q) hw' with e | e
    · exact ⟨ConnectedComponents.mk p, congrArg ConnectedComponents.mk e⟩
    · exact ⟨ConnectedComponents.mk (OrientationCover.flip p), congrArg ConnectedComponents.mk
        ((hMflip p).trans ((congrArg OrientationCover.flip e).trans
          (OrientationCover.flip_flip q)))⟩
  · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    have hset : j ⁻¹' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (j w)}) =
        (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk w} : Set W₁.carrier) :=
      Set.ext fun v ↦ (inj hj.contMDiff.continuous hj.isOpenMap hjinj).eq_iff
        (a := ConnectedComponents.mk v) (b := ConnectedComponents.mk w)
    have hsub : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (j w)} : Set W₂.carrier) ⊆
        range j := fun v hv ↦ IsClopen.connectedComponent_subset
      ⟨(isCompact_range hj.contMDiff.continuous).isClosed, hj.isOpenMap.isOpen_range⟩
      (mem_range_self w) (ConnectedComponents.coe_eq_coe'.1 hv)
    have hemb := (hj.contMDiff.continuous.isClosedEmbedding hjinj).isEmbedding
    exact (hχ.of_homeomorph ((Homeomorph.setCongr hset.symm).trans
      ((preimageHomeomorph hemb.toHomeomorph
        (Subtype.val ⁻¹' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (j w)}))).trans
        (subsetHomeomorph hsub).symm)))

end Map

/-- Equivalent bordisms have the same components, with their circles, Euler characteristics and
sheets. -/
theorem IsEquivalent.exists_componentsEquiv {W W' : UnorientedBordism X Y}
    (h : IsEquivalent W W') :
    ∃ (e : ConnectedComponents W.carrier ≃ ConnectedComponents W'.carrier)
      (eD : ConnectedComponents W.orientationDouble.carrier ≃
        ConnectedComponents W'.orientationDouble.carrier),
      (∀ s, e (W.outComponent s) = W'.outComponent s) ∧
      (∀ s, eD (W.orientationDouble.outComponent s) = W'.orientationDouble.outComponent s) ∧
      (∀ d, W'.sheetBase (eD d) = e (W.sheetBase d)) ∧
      ∀ c χ, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) χ →
        HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {e c} : Set W'.carrier) χ := by
  obtain ⟨Φ, -, ho⟩ := h
  obtain ⟨e, eD, hei, heDi, hmk, hout, houtD, hbase, hfib, hχ⟩ :=
    exists_componentsMap (W₁ := W) (W₂ := W') Φ.isLocalDiffeomorph Φ.injective
      (i := id) (Diffeomorph.refl (𝓡 1) Y.carrier ∞).isLocalDiffeomorph ho
  have hesurj : Surjective e := fun c ↦ by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨v, rfl⟩ := Φ.surjective w
    exact ⟨_, hmk v⟩
  refine ⟨.ofBijective e ⟨hei, hesurj⟩, .ofBijective eD ⟨heDi, fun d ↦ ?_⟩, fun s ↦ ?_, fun s ↦ ?_,
    hbase, hχ⟩
  · obtain ⟨c, hc⟩ := hesurj (W'.sheetBase d)
    exact hfib d c hc.symm
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe s
    exact hout y
  · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe s
    refine (houtD q).trans (congrArg (fun p ↦ W'.orientationDouble.outComponent
      (ConnectedComponents.mk p)) ?_)
    exact OrientationCover.lift_base q

/-- A component met by a smooth map which an orientation-reversing involution of a connected
source leaves unchanged, and whose differentials are bijective, has one sheet. -/
theorem subsingleton_sheetFibre {N : Type} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) N]
    [IsManifold (collarModel 1) ∞ N] [PreconnectedSpace N]
    (o : ManifoldOrientation (collarModel 1) N) {g : N → W.carrier}
    (hg : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ g) {ν : N → N}
    (hν : MDifferentiable (collarModel 1) (collarModel 1) ν)
    (hor : IsOrientationReversing o o ν) (hgν : g ∘ ν = g) (a : N) :
    (W.sheetBase ⁻¹' {ConnectedComponents.mk (g a)}).Subsingleton := by
  have hb : ∀ x, Bijective (differential (collarModel 1) (collarModel 1) g x) := fun x ↦
    bijective_differential (hg x) (by simp)
  set l := OrientationCover.lift o g hb
  have hl : ∀ x, OrientationCover.flip (l x) = l (ν x) := fun x ↦ by
    rw [← OrientationCover.lift_neg]
    symm
    refine (OrientationCover.lift_comp (o' := -o) (h := ν)
      (hb' := by rw [hgν]; exact hb) (hg.contMDiff.of_le (by simp)) (hν x)
      (preservesOrientationAt_neg_left_iff.2 (hor x))).trans ?_
    congr 1
  have hflip : ∀ x, ConnectedComponents.mk (OrientationCover.flip (l x)) =
      ConnectedComponents.mk (l x) := fun x ↦ by
    rw [hl]
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range (OrientationCover.continuous_lift (hg.contMDiff.of_le (by simp)))
        ).subset_connectedComponent ⟨x, rfl⟩ ⟨ν x, rfl⟩)
  -- every point over the component is joined to the lift
  suffices ∀ q : W.orientationDouble.carrier,
      ConnectedComponents.mk q.base = ConnectedComponents.mk (g a) →
        ConnectedComponents.mk q = ConnectedComponents.mk (l a) from fun d hd d' hd' ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe d'
    exact (this q hd).trans (this q' hd').symm
  intro q hq
  have : LocallyConnectedSpace W.orientationDouble.carrier := Bordism.surfaceLocallyConnectedSpace _
  set U : Set W.orientationDouble.carrier :=
    ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (l a)}
  have hU : IsClopen U := Bordism.isClopen_components _
  have himg : IsClopen (OrientationCover.base '' U) :=
    ⟨(hU.isClosed.isCompact.image OrientationCover.continuous_base).isClosed,
      (OrientationCover.isLocalHomeomorph_base.isOpenMap _ hU.isOpen)⟩
  obtain ⟨p, hp, hpq⟩ := himg.connectedComponent_subset ⟨l a, rfl, rfl⟩
    (ConnectedComponents.coe_eq_coe'.1 hq : q.base ∈ connectedComponent (g a))
  rcases OrientationCover.eq_or_eq_flip hpq.symm with e | e
  · rw [e]
    exact hp
  · have hc : ConnectedComponents.mk (OrientationCover.flip p) =
        ConnectedComponents.mk (OrientationCover.flip (l a)) :=
      congrArg OrientationCover.continuous_flip.connectedComponentsMap hp
    exact (congrArg ConnectedComponents.mk e).trans (hc.trans (hflip a))

/-- An oriented bordism lifts to its double: the lift and its flip lie in different components,
and over the boundary it is the lift of the boundary. -/
theorem exists_sheet_forget {X₀ Y₀ : ClosedOrientedManifold 1} (V : Bordism X₀ Y₀) :
    ∃ s : V.carrier → V.forget.orientationDouble.carrier, (∀ w, (s w).base = w) ∧ Continuous s ∧
      (∀ w w', ConnectedComponents.mk (s w) ≠
        ConnectedComponents.mk (OrientationCover.flip (s w'))) ∧
      ∀ (hb : ∀ y, Bijective (differential (𝓡 1) (𝓡 1) (id : Y₀.carrier → Y₀.carrier) y)) y,
        V.forget.orientationDouble.outCollar (OrientationCover.lift Y₀.orientation id hb y, 0) =
          s (V.outCollar (y, 0)) := by
  let hd : ∀ w, Bijective (differential (collarModel 1) (collarModel 1)
      (id : V.carrier → V.carrier) w) := fun w ↦
    bijective_differential ((Diffeomorph.refl (collarModel 1) V.carrier ∞).isLocalDiffeomorph w)
      (by simp)
  set s : V.carrier → V.forget.orientationDouble.carrier :=
    OrientationCover.lift V.orientation id hd
  have hs : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ s := fun w ↦
    OrientationCover.isLocalDiffeomorphAt_lift (by simp) contMDiff_id
      ((Diffeomorph.refl (collarModel 1) V.carrier ∞).isLocalDiffeomorph w)
  have hclopen : IsClopen (range s) :=
    ⟨(isCompact_range hs.contMDiff.continuous).isClosed, hs.isOpenMap.isOpen_range⟩
  refine ⟨s, fun w ↦ rfl, hs.contMDiff.continuous, fun w w' h ↦ ?_, fun hb y ↦ ?_⟩
  · exact disjoint_left.1 (OrientationCover.disjoint_range_lift_flip (o := V.orientation)
      (hb := hd) injective_id) (hclopen.connectedComponent_subset ⟨w, rfl⟩
        (ConnectedComponents.coe_eq_coe'.1 h.symm)) ⟨w', rfl⟩
  · set sY : Y₀.carrier → Y₀.forget.orientationDouble.carrier :=
      OrientationCover.lift Y₀.orientation id hb
    let c : Y₀.Collar → Y₀.forget.orientationDouble.Collar := Prod.map sY id
    have hsl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ sY := fun y ↦
      OrientationCover.isLocalDiffeomorphAt_lift (by simp) contMDiff_id
        ((Diffeomorph.refl (𝓡 1) Y₀.carrier ∞).isLocalDiffeomorph y)
    have hcl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ c :=
      hsl.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
    have hco : IsOrientationPreserving Y₀.collarOrientation
        Y₀.forget.orientationDouble.collarOrientation c :=
      (OrientationCover.isOrientationPreserving_lift contMDiff_id).prodMap
        (isOrientationPreserving_id _) (hsl.mdifferentiable (by simp)) mdifferentiable_id
    set o := -Y₀.forget.orientationDouble.collarOrientation
    have hV := V.isLocalDiffeomorph_outCollar
    have hVc : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ V.forget.outCollar := hV
    set D := V.forget.orientationDouble
    have hout : MDifferentiableAt (collarModel 1) (collarModel 1) D.outCollar (c (y, 0)) :=
      (D.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (collarModel 1) (collarModel 1) c (y, 0) :=
      (hcl _).mdifferentiableAt (by simp)
    have hoo : PreservesOrientationAt o D.orientation D.outCollar (c (y, 0)) :=
      isOrientationPreserving_liftedCollar o hVc _
    have hoc : PreservesOrientationAt (-Y₀.collarOrientation) o c (y, 0) :=
      isOrientationPreserving_neg_neg_iff.2 hco _
    have h₁ : D.outCollar (c (y, 0)) = OrientationCover.lift (-Y₀.collarOrientation) V.outCollar
        (fun p ↦ bijective_differential (hV p) (by simp)) (y, 0) :=
      OrientationCover.eq_lift (g := D.outCollar ∘ c) rfl (hout.comp _ hc)
        (PreservesOrientationAt.comp hoo hoc hout hc)
    refine h₁.trans ?_
    exact (OrientationCover.lift_comp (o := V.orientation) (o' := -Y₀.collarOrientation)
      (f := id) (h := V.outCollar) (hb := hd) contMDiff_id ((hV (y, 0)).mdifferentiableAt (by simp))
      (preservesOrientationAt_neg_left_iff.2 (V.isOrientationReversing_outCollar (y, 0)))).symm

end Canon.UnorientedBordism
