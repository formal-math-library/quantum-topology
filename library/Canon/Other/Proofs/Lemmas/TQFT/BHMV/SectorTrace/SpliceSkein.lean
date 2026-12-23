import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.CapSplice
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.Filling
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.ThinTube

/-!
# Evaluating the two fillings of a splice on links

Skeins of the two outer parts of a splice unite in the spliced manifold, and a link in the
exterior of the near solid torus of the product becomes, in any capped manifold, a skein in the
thin tube.

## Main definitions

* `Canon.TubeExterior.liftLink`: a link off a tube as a link in its exterior.
* `Canon.TubeSplice.spliceSkein`: the union of skeins of the two outer parts.

## Main results

* `Canon.TubeSplice.spliceSkein_threadEach`
* `Canon.TubeSplice.exists_evaluate_liftLink`
* `Canon.TubeSplice.exists_evaluate_capOff`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace TubeExterior

variable {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
  (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) {U : Opens M.carrier}
  (hU : ∀ x ∈ U, x ∉ t '' {p | ‖p.2‖ ≤ 2})

/-- A link off the tube of radius two as a link in the exterior. -/
def liftLink (K : FramedLink (𝓡 3) U) : FramedLink (collarModel 2) (closedExterior h).carrier :=
  K.map (isLocalDiffeomorph_exteriorLift h hU).contMDiff (exteriorLift_injective h hU)
    fun x => (bijective_differential (isLocalDiffeomorph_exteriorLift h hU x) (by simp)).1

theorem liftLink_mem_interior (K : FramedLink (𝓡 3) U) (i : Fin (liftLink h hU K).numComponents)
    (u : ℝ) :
    ((liftLink h hU K).band i u).proj ∈ (collarModel 2).interior (closedExterior h).carrier :=
  exteriorLift_mem_interior h hU (K.band i u).proj

/-- A map of the exterior read on a lifted link is the map on the link. -/
theorem image_support_liftLink {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {f : (closedBordism 2 M).carrier → N} {g : U → N}
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g)
    (hfg : ∀ x : U, f (closedBordismDiffeomorph 2 M x.1) = g x) (K : FramedLink (𝓡 3) U) :
    tangentMap (collarModel 2) (𝓡 3) (stretchedMap (isFramedLinkTubes_closedTube h) f) ''
        (liftLink h hU K).support = tangentMap (𝓡 3) (𝓡 3) g '' K.support := by
  have e : stretchedMap (isFramedLinkTubes_closedTube h) f ∘ exteriorLift h hU = g :=
    funext fun x => (stretchedMap_exteriorLift h hU f x).trans (hfg x)
  refine ((congrArg (image _) (FramedLink.support_map ..)).trans (image_image ..)).trans
    (image_congr fun v _ => ?_)
  have hd : IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞
      (stretchedMap (isFramedLinkTubes_closedTube h) f) (exteriorLift h hU v.proj) :=
    (isLocalDiffeomorph_exteriorLift h hU v.proj).of_comp_right (e.symm ▸ hg v.proj)
  exact (tangentMap_comp_at v (hd.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_exteriorLift h hU v.proj).mdifferentiableAt (by simp))).symm.trans
    (congrArg (fun φ => tangentMap (𝓡 3) (𝓡 3) φ v) e)

end TubeExterior

namespace TubeSplice

open TubeExterior SolidTorus
open CircleSurgery (circleTimesSphereManifold)

variable {M₁ M₂ N : ClosedOrientedManifold 3} (D : TubeSplice M₁ M₂ N)

/-- The outer part of the first manifold is off its reflected tube. -/
theorem notMem_of_mem_outer {x : M₁.carrier} (hx : x ∈ outer D.isFramedLinkTubes₁) :
    x ∉ (D.tube₁ ∘ discConj) '' {p | ‖p.2‖ ≤ 2} := fun ⟨p, hp, e⟩ =>
  hx ⟨discConj p, by simpa [discConj_apply] using hp, e⟩

theorem notMem_core_of_mem_outer {x : M₁.carrier} (hx : x ∈ outer D.isFramedLinkTubes₁) :
    x ∉ coreCircle D.tube₁ := by
  rintro ⟨z, rfl⟩
  exact hx ⟨(z, 0), by simp, rfl⟩

/-- The outer part of the first manifold in the spliced one. -/
def outerMap : outer D.isFramedLinkTubes₁ → N.carrier := D.map₁ ∘ Subtype.val

theorem isLocalDiffeomorph_outerMap : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D.outerMap := fun x =>
  ((outer D.isFramedLinkTubes₁).isLocalDiffeomorph_val x).comp _ _
    (D.isLocalDiffeomorphAt₁ _ (D.notMem_core_of_mem_outer x.2))

theorem isOrientationPreserving_outerMap :
    IsOrientationPreserving (M₁.orientation.restrict (outer D.isFramedLinkTubes₁)) N.orientation
      D.outerMap := fun x =>
  (D.preservesOrientationAt₁ _ (D.notMem_core_of_mem_outer x.2)).comp
    (M₁.orientation.isOrientationPreserving_restrict _ x)
    ((D.isLocalDiffeomorphAt₁ _ (D.notMem_core_of_mem_outer x.2)).mdifferentiableAt (by simp))
    (((outer D.isFramedLinkTubes₁).isLocalDiffeomorph_val (n := ∞) x).mdifferentiableAt (by simp))

theorem outerMap_injective : Injective D.outerMap := fun x y e =>
  Subtype.ext (D.injOn₁ (D.notMem_core_of_mem_outer x.2) (D.notMem_core_of_mem_outer y.2) e)

theorem disjoint_outerMap : Disjoint (range D.outerMap) (range D.symm.outerMap) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  have hy := D.symm.notMem_core_of_mem_outer y.2
  obtain ⟨p, hp⟩ :=
    D.mem_range_of_eq x.1 (D.notMem_core_of_mem_outer x.2) y.1 hy e.symm
  have h2 : 2 < ‖p.2‖ := not_le.1 fun h => x.2 ⟨p, h, hp⟩
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have e' : D.map₂ (D.tube₂ (p.1, p.2⁻¹)) = D.map₂ y.1 := by
    rw [← D.map_tube p hp0, hp]
    exact e.symm
  refine y.2 ⟨(p.1, p.2⁻¹), ?_, D.injOn₂ ?_ hy e'⟩
  · show ‖p.2⁻¹‖ ≤ 2
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans one_le_two
  · rintro ⟨z, hz⟩
    exact inv_ne_zero hp0 (congrArg Prod.snd
      ((D.isFramedLinkTubes₂.tube (0 : Fin 1)).isOpenEmbedding.injective hz)).symm

/-- Skeins of the two outer parts united in the spliced manifold. -/
def spliceSkein {a : ℂˣ} : SkeinModule (M₁.orientation.restrict (outer D.isFramedLinkTubes₁)) ℂ a
    →ₗ[ℂ] SkeinModule (M₂.orientation.restrict (outer D.symm.isFramedLinkTubes₁)) ℂ a
    →ₗ[ℂ] SkeinModule N.orientation ℂ a :=
  SkeinModule.union₂ ℂ a D.isLocalDiffeomorph_outerMap.contMDiff D.outerMap_injective
    D.isOrientationPreserving_outerMap D.symm.isLocalDiffeomorph_outerMap.contMDiff
    D.symm.outerMap_injective D.symm.isOrientationPreserving_outerMap D.disjoint_outerMap

/-- Threaded links of the two outer parts unite to the threaded union. -/
theorem spliceSkein_threadEach {a : ℂˣ} (K₁ : FramedLink (𝓡 3) (outer D.isFramedLinkTubes₁))
    (K₂ : FramedLink (𝓡 3) (outer D.symm.isFramedLinkTubes₁))
    (P : Fin K₁.numComponents → Polynomial ℂ) (Q : Fin K₂.numComponents → Polynomial ℂ)
    (hd : Disjoint (K₁.map D.isLocalDiffeomorph_outerMap.contMDiff D.outerMap_injective
      D.isOrientationPreserving_outerMap.injective_mfderiv).image
      (K₂.map D.symm.isLocalDiffeomorph_outerMap.contMDiff D.symm.outerMap_injective
        D.symm.isOrientationPreserving_outerMap.injective_mfderiv).image) :
    D.spliceSkein (SkeinModule.threadEach _ a K₁ P) (SkeinModule.threadEach _ a K₂ Q) =
      SkeinModule.threadEach N.orientation a
        ((K₁.map D.isLocalDiffeomorph_outerMap.contMDiff D.outerMap_injective
          D.isOrientationPreserving_outerMap.injective_mfderiv).union
          (K₂.map D.symm.isLocalDiffeomorph_outerMap.contMDiff D.symm.outerMap_injective
            D.symm.isOrientationPreserving_outerMap.injective_mfderiv) hd) (Fin.append P Q) :=
  (SkeinModule.threadEach_union_map K₁ K₂ P Q _ _ _ _ _ _ _ hd).symm

section Evaluation

variable {a : ℂˣ} {p : ℕ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
  (l : Submodule ℝ (RealFirstCohomology (tori 1).carrier))
  (hl : IsLagrangian (tori 1).cupForm l)

include hθ in
/-- Two lifted links evaluate to the pair functional on their united skeins. -/
theorem exists_evaluate_liftLink [ConnectedSpace N.carrier]
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue p a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) :
    let T : ExtendedSurface := ⟨tori 1, l, hl⟩
    let x : WeightedBordism ExtendedSurface.empty T :=
      ⟨(closedExterior D.isFramedLinkTubes₁.reverse).reverse, 0⟩
    let y : WeightedBordism T ExtendedSurface.empty := ⟨closedExterior D.isFramedLinkTubes₂, 0⟩
    ∃ w : ℤ, ∀ (K₁ : FramedLink (𝓡 3) (outer D.isFramedLinkTubes₁))
      (K₂ : FramedLink (𝓡 3) (outer D.symm.isFramedLinkTubes₁)) h₁ h₂,
      θ ((x.withLink (liftLink (M := M₁.reverse) D.isFramedLinkTubes₁.reverse
          (fun _ => D.notMem_of_mem_outer) K₁) h₁).comp
          (y.withLink (liftLink D.isFramedLinkTubes₂ (fun _ hx => hx) K₂) h₂)) =
        LinkDiagram.bhmvKappa p a ^ w * Φ (D.spliceSkein (SkeinModule.mk _ ℂ a K₁)
          (SkeinModule.mk _ ℂ a K₂)) := by
  intro T x y
  obtain ⟨w, hw⟩ := D.exists_thetaValue_eq Φ hΦ l hl
  refine ⟨w, fun K₁ K₂ h₁ h₂ => ?_⟩
  rw [spliceSkein, SkeinModule.union₂_mk]
  refine hw _ h₁ _ h₂ _ ?_ _ (hθ _)
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
  refine congrArg₂ (· ∪ ·) (Eq.symm ?_) (Eq.symm ?_)
  · exact image_support_liftLink (M := M₁.reverse) D.isFramedLinkTubes₁.reverse _
      D.isLocalDiffeomorph_outerMap
      (fun u => congrArg D.map₁ ((closedBordismDiffeomorph 2 M₁.reverse).symm_apply_apply u.1)) K₁
  · exact image_support_liftLink D.isFramedLinkTubes₂ _ D.symm.isLocalDiffeomorph_outerMap
      (fun u => congrArg D.map₂ ((closedBordismDiffeomorph 2 M₂).symm_apply_apply u.1)) K₂

/-- A link in the interior of the exterior of the near solid torus, stretched into the product, is
a link of the far solid torus squeezed into its unit discs. -/
theorem exists_solidTorusLink
    (L : FramedLink (collarModel 2)
      (closedExterior isFramedLinkTubes_nearTube.reverse).reverse.carrier)
    (hL : ∀ i u, (L.band i u).proj ∈ (collarModel 2).interior
      (closedExterior isFramedLinkTubes_nearTube.reverse).reverse.carrier) :
    ∃ L' : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      ∀ {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
        (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t),
        tangentMap (collarModel 2) (𝓡 3) (capOff h).stretched₁ '' L.support =
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (t ∘ intoUnitTube) '' L'.support := by
  set φ := closedBordismDiffeomorph 2 circleTimesSphereManifold.reverse
  set hh := isFramedLinkTubes_closedTube isFramedLinkTubes_nearTube.reverse
  let s : (closedExterior isFramedLinkTubes_nearTube.reverse).reverse.carrier →
      circleTimesSphereManifold.carrier := stretchedMap hh φ.symm
  have hs : Injective s := injective_stretchedMap hh φ.symm.injective.injOn
  have hsd : ∀ i u, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ s (L.band i u).proj :=
    fun i u => (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap hh
      (fun v _ => φ.symm.isLocalDiffeomorph v)
      (fun v _ => (isOrientationPreserving_closedBordismDiffeomorph 2
        circleTimesSphereManifold.reverse).symm_diffeomorph v)
      fun y e => (LinkedBordism.notMem_zeroSections _ (hL i u)).2 ⟨y, e⟩).1
  let L₀ : FramedLink (𝓡 3) circleTimesSphereManifold.carrier := L.mapAt hs hsd
  have hfar : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (capFar ∘ intoUnitTube) := fun q =>
    (isLocalDiffeomorph_intoUnitTube q).comp _ _
      ((CircleSurgery.isLocalDiffeomorph_farTube :
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ capFar) _)
  have hfi : Injective (capFar ∘ intoUnitTube) :=
    CircleSurgery.farTube_injective.comp intoUnitTube_injective
  -- the stretched points lie in the far solid torus at radius less than one
  have hsub : L₀.image ⊆ range (capFar ∘ intoUnitTube) := by
    intro z hz
    obtain ⟨i, u, rfl⟩ := FramedLink.mem_image.1 hz
    have hoff : φ.symm (stretchedMap hh id (L.band i u).proj) ∉
        capNear '' {q | ‖q.2‖ ≤ 1} := by
      rintro ⟨q, hq, e⟩
      refine stretchedMap_notMem_unitTube hh (hL i u) ⟨discConj q,
        by simpa [discConj_apply] using hq, ?_⟩
      show φ (capNear (discConj (discConj q))) = _
      rw [show discConj (discConj q) = q by simp [discConj_apply], e, φ.apply_symm_apply]
    show s (L.band i u).proj ∈ _
    rw [show s (L.band i u).proj = φ.symm (stretchedMap hh id (L.band i u).proj) from
      stretchedMap_apply hh _ _]
    generalize φ.symm (stretchedMap hh id (L.band i u).proj) = z at hoff ⊢
    rw [range_comp, range_intoUnitTube]
    rcases CircleSurgery.range_nearTube_union_range_farTube.ge (mem_univ z) with
      ⟨⟨z', w⟩, rfl⟩ | ⟨⟨z', w⟩, rfl⟩
    · have hw : 1 < ‖w‖ := not_le.1 fun h => hoff ⟨(z', w), h, rfl⟩
      refine ⟨(z', w⁻¹), ?_, ?_⟩
      · show ‖w⁻¹‖ < 1
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hw
      · exact (CircleSurgery.farTube_eq_nearTube_inv z'
          (inv_ne_zero (norm_ne_zero_iff.1 (by linarith)))).trans (by rw [inv_inv])
    · refine ⟨(z', w), show ‖w‖ < 1 from not_le.1 fun hw => hoff ?_, rfl⟩
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      refine ⟨(z', w⁻¹), ?_, (CircleSurgery.farTube_eq_nearTube_inv z' hw0).symm⟩
      show ‖w⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hw
  obtain ⟨L', hL'⟩ := L₀.exists_map_eq hfar.contMDiff hfi
    (fun q => (hfar.mfderivToContinuousLinearEquiv (by simp) q).bijective) hsub
  refine ⟨L', fun {M t} h => ?_⟩
  have hmap : (capOff h).map₁ ∘ capFar ∘ intoUnitTube = t ∘ intoUnitTube := funext fun q =>
    congrArg t (leftInverse_invFun CircleSurgery.farTube_injective (intoUnitTube q))
  have hcore : ∀ q, capFar (intoUnitTube q) ∉ coreCircle capNear := by
    rintro q ⟨z, hz⟩
    obtain ⟨h0, e⟩ := CircleSurgery.farTube_eq_nearTube_iff.1 hz.symm
    exact inv_ne_zero h0 (congrArg Prod.snd e)
  have hL₀ : L₀.support = tangentMap (collarModel 2) (𝓡 3) s '' L.support :=
    FramedLink.support_mapAt ..
  have hsupp : L₀.support = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (capFar ∘ intoUnitTube) ''
      L'.support := hL' ▸ FramedLink.support_map ..
  have hstr : (capOff h).stretched₁ = (capOff h).map₁ ∘ s := funext fun v =>
    (stretchedMap_apply hh ((capOff h).map₁ ∘ φ.symm) v).trans
      (congrArg (capOff h).map₁ (stretchedMap_apply hh φ.symm v).symm)
  calc tangentMap (collarModel 2) (𝓡 3) (capOff h).stretched₁ '' L.support
      = tangentMap (𝓡 3) (𝓡 3) (capOff h).map₁ '' L₀.support := by
        refine Eq.trans ?_ ((congrArg (image _) hL₀).trans (image_image ..)).symm
        refine (congrArg (fun g => tangentMap (collarModel 2) (𝓡 3) g '' L.support) hstr).trans
          (image_congr fun v hv => ?_)
        obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hv
        refine tangentMap_comp_at _ (((capOff h).isLocalDiffeomorphAt₁ _ ?_).mdifferentiableAt
          (by simp)) ((hsd i u).mdifferentiableAt (by simp))
        obtain ⟨q, hq⟩ := hsub (FramedLink.mem_image.2 ⟨i, u, rfl⟩)
        exact (show s (L.band i u).proj = capFar (intoUnitTube q) from hq.symm) ▸ hcore q
    _ = _ := by
        rw [hsupp, image_image]
        refine image_congr fun v _ => ?_
        rw [← tangentMap_comp_at v (((capOff h).isLocalDiffeomorphAt₁ _
          (hcore v.proj)).mdifferentiableAt (by simp)) ((hfar _).mdifferentiableAt (by simp)), hmap]

include hθ in
/-- A link of the exterior of the near solid torus beside a lifted link evaluates to the pair
functional on a skein of the thin tube beside the link. -/
theorem exists_evaluate_capOff {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {t : Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t)
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v,
      M.IsPairValue p a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    let T : ExtendedSurface := ⟨tori 1, l, hl⟩
    let x : WeightedBordism ExtendedSurface.empty T :=
      ⟨(closedExterior isFramedLinkTubes_nearTube.reverse).reverse, 0⟩
    let y : WeightedBordism T ExtendedSurface.empty := ⟨closedExterior h, 0⟩
    ∃ w : ℤ, ∀ L hL (L' : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
      (_ : tangentMap (collarModel 2) (𝓡 3) (capOff h).stretched₁ '' L.support =
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (t ∘ intoUnitTube) '' L'.support)
      (K : FramedLink (𝓡 3) (outer h)) hK,
      θ ((x.withLink L hL).comp (y.withLink (liftLink h (fun _ hx => hx) K) hK)) =
        LinkDiagram.bhmvKappa p a ^ w *
          Φ (tubeSkein h (SkeinModule.mk _ ℂ a K) (SkeinModule.mk _ ℂ a L')) := by
  intro T x y
  obtain ⟨w, hw⟩ := (capOff h).exists_thetaValue_eq Φ hΦ l hl
  refine ⟨w, fun L hL L' hLL' K hK => ?_⟩
  rw [tubeSkein, SkeinModule.union₂_mk]
  refine hw _ hL _ hK _ ?_ _ (hθ _)
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map, union_comm]
  refine congrArg₂ (· ∪ ·) hLL'.symm (Eq.symm ?_)
  exact image_support_liftLink h _ ((outer h).isLocalDiffeomorph_val (n := ∞))
    (fun u => (closedBordismDiffeomorph 2 M).symm_apply_apply u.1) K

end Evaluation

end TubeSplice

end Canon

end
