import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic

/-!
# Levels along which a bordism is cut

A cut level of a function on a bordism carries short collars on both sides that read the function
as their coordinate: the two ends of the bordism are cut levels, and so is every value inside the
range of a level product.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Manifold

/-- The collar profile scaled to the range `(-∞, η)`. -/
def scaledProfile (η r : ℝ) : ℝ := 2 * η * collarProfile (r / (2 * η))

theorem scaledProfile_of_le {η r : ℝ} (hη : 0 < η) (hr : r ≤ η / 8) : scaledProfile η r = r := by
  have h : r / (2 * η) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [scaledProfile, collarProfile_of_le h, mul_div_cancel₀ _ (by positivity)]

theorem contDiff_scaledProfile (η : ℝ) : ContDiff ℝ ∞ (scaledProfile η) :=
  contDiff_const.mul (contDiff_collarProfile.comp (contDiff_id.div_const _))

theorem hasDerivAt_scaledProfile {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (scaledProfile η) (deriv collarProfile (r / (2 * η))) r := by
  refine (((differentiable_collarProfile _).hasDerivAt.comp r
    ((hasDerivAt_id r).div_const (2 * η))).const_mul (2 * η)).congr_deriv ?_
  field_simp
  simp

theorem deriv_scaledProfile_pos {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 < deriv (scaledProfile η) r :=
  (hasDerivAt_scaledProfile hη r).deriv ▸ deriv_collarProfile_pos _

theorem scaledProfile_zero {η : ℝ} (hη : 0 < η) : scaledProfile η 0 = 0 :=
  scaledProfile_of_le hη (by positivity)

theorem strictMono_scaledProfile {η : ℝ} (hη : 0 < η) : StrictMono (scaledProfile η) :=
  strictMono_of_deriv_pos (deriv_scaledProfile_pos hη)

theorem scaledProfile_lt {η : ℝ} (hη : 0 < η) (r : ℝ) : scaledProfile η r < η := by
  calc scaledProfile η r < 2 * η * (1 / 2) :=
        mul_lt_mul_of_pos_left (collarProfile_lt_half _) (by positivity)
    _ = η := by ring

theorem exists_scaledProfile_eq {η u : ℝ} (hη : 0 < η) (hu : u ∈ Ico 0 η) :
    ∃ r, 0 ≤ r ∧ scaledProfile η r = u := by
  have h2 : (0 : ℝ) < 2 * η := by positivity
  have hu' : u / (2 * η) < 1 / 2 := by rw [div_lt_iff₀ h2]; linarith [hu.2]
  refine ⟨2 * η * collarProfileInv (u / (2 * η)),
    mul_nonneg h2.le (collarProfileInv_nonneg (div_nonneg hu.1 h2.le) hu'), ?_⟩
  rw [scaledProfile, mul_div_cancel_left₀ _ h2.ne', collarProfile_profileInv hu',
    mul_div_cancel₀ _ h2.ne']

/-- A map of the line with positive derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_line {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ s, 0 < deriv g s)
    (r : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ g r :=
  ⟨{ toPartialEquiv := (linePartialHomeomorph g (hg.differentiable (by simp)) hd).toPartialEquiv
     open_source := (linePartialHomeomorph g (hg.differentiable (by simp)) hd).open_source
     open_target := (linePartialHomeomorph g (hg.differentiable (by simp)) hd).open_target
     contMDiffOn_toFun := hg.contMDiff.contMDiffOn
     contMDiffOn_invFun := by
       have h := (contDiffOn_linePartialHomeomorph_symm (hp := hg.differentiable (by simp))
         (hd := hd) hg).contMDiffOn
       rwa [← linePartialHomeomorph_target (hp := hg.differentiable (by simp)) (hd := hd)] at h },
    mem_univ r, fun _ _ ↦ rfl⟩

/-- The half-line compressed into `[0, η)`, fixing a neighbourhood of the origin. -/
def shrink (η : ℝ) (x : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (scaledProfile η (halfLineCoord x))

theorem halfLineCoord_shrink {η : ℝ} (hη : 0 < η) (x : EuclideanHalfSpace 1) :
    halfLineCoord (shrink η x) = scaledProfile η (halfLineCoord x) :=
  (halfLineCoord_mk _).trans <| max_eq_left <|
    (scaledProfile_zero hη).ge.trans
        ((strictMono_scaledProfile hη).monotone (halfLineCoord_nonneg x))

theorem shrink_eq_self {η : ℝ} (hη : 0 < η) {x : EuclideanHalfSpace 1}
    (hx : halfLineCoord x ≤ η / 8) : shrink η x = x := by
  rw [shrink, scaledProfile_of_le hη hx, halfLineMk_coord]

theorem shrink_zero {η : ℝ} (hη : 0 < η) : shrink η 0 = 0 :=
  shrink_eq_self hη (by rw [halfLineCoord_zero]; positivity)

theorem injective_shrink {η : ℝ} (hη : 0 < η) : Injective (shrink η) := fun x y h ↦
  halfLineCoord_injective ((strictMono_scaledProfile hη).injective
    (by rw [← halfLineCoord_shrink hη, ← halfLineCoord_shrink hη, h]))

theorem shrink_eq_zero_iff {η : ℝ} (hη : 0 < η) {x : EuclideanHalfSpace 1} :
    shrink η x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ injective_shrink hη (h.trans (shrink_zero hη).symm), fun h ↦ ?_⟩
  rw [h, shrink_zero hη]

theorem range_shrink {η : ℝ} (hη : 0 < η) :
    range (shrink η) = {x | halfLineCoord x < η} := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦
    (halfLineCoord_shrink hη x).trans_lt (scaledProfile_lt hη _)) fun y hy ↦ ?_
  obtain ⟨r, hr, hry⟩ := exists_scaledProfile_eq hη ⟨halfLineCoord_nonneg y, hy⟩
  refine ⟨halfLineMk r, halfLineCoord_injective ?_⟩
  rw [halfLineCoord_shrink hη, halfLineCoord_mk, max_eq_left hr, hry]

theorem shrink_eventuallyEq {η : ℝ} (hη : 0 < η) : shrink η =ᶠ[𝓝 0] id := by
  filter_upwards [continuous_halfLineCoord.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show halfLineCoord 0 < η / 8 by rw [halfLineCoord_zero]; positivity))] with x hx
  exact shrink_eq_self hη (le_of_lt hx)

theorem isLocalDiffeomorph_shrink {η : ℝ} (hη : 0 < η) :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (shrink η) := fun x ↦ by
  rcases (halfLineCoord_nonneg x).eq_or_lt with hx | hx
  · obtain rfl := halfLineCoord_eq_zero.1 hx.symm
    exact ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph 0).congr_of_eventuallyEq
      (shrink_eventuallyEq hη)
  · refine ((isLocalDiffeomorphAt_halfLineCoord hx).comp (K := 𝓘(ℝ)) (P := ℝ)
      (isLocalDiffeomorphAt_line (contDiff_scaledProfile η) (deriv_scaledProfile_pos hη) _)).comp
      (K := 𝓡∂ 1) (P := EuclideanHalfSpace 1) (isLocalDiffeomorphAt_halfLineMk ?_)
    exact (scaledProfile_zero hη).ge.trans_lt (strictMono_scaledProfile hη hx)

/-- The half-line is connected. -/
theorem preconnectedSpace_halfLine : PreconnectedSpace (EuclideanHalfSpace 1) := by
  refine preconnectedSpace_iff_univ.2 ?_
  have h : IsPreconnected (halfLineMk '' univ) :=
    isPreconnected_univ.image _ continuous_halfLineMk.continuousOn
  rwa [image_univ, Surjective.range_eq fun x ↦ ⟨_, halfLineMk_coord x⟩] at h

theorem isOrientationPreserving_shrink {η : ℝ} (hη : 0 < η) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (ManifoldOrientation.halfSpace 1)
      (shrink η) := fun x ↦
  have := preconnectedSpace_halfLine
  PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun y _ ↦ (isLocalDiffeomorph_shrink hη y).contMDiffAt.of_le (by simp))
    (fun y _ ↦ bijective_differential (isLocalDiffeomorph_shrink hη y) (by simp)) (mem_univ _)
    ((preservesOrientationAt_id _).congr (shrink_eventuallyEq hη)) (mem_univ x)

variable {M : Type*} [TopologicalSpace M] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

theorem isLocalDiffeomorph_prodShrink {η : ℝ} (hη : 0 < η) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞
      (Prod.map id (shrink η) : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1) :=
  (Diffeomorph.refl (𝓡 d) M ∞).isLocalDiffeomorph.prodMap (isLocalDiffeomorph_shrink hη)

theorem prodShrink_eventuallyEq {η : ℝ} (hη : 0 < η) (x : M) :
    Prod.map id (shrink η) =ᶠ[𝓝 (x, (0 : EuclideanHalfSpace 1))] id := by
  filter_upwards [(continuous_snd.tendsto (x, (0 : EuclideanHalfSpace 1))).eventually
    (shrink_eventuallyEq hη)] with p hp
  exact Prod.ext rfl hp

end Canon.Manifold

namespace Canon.TQFT

open Canon.Manifold

variable {X Y L : ClosedOrientedManifold 1}

/-- A collar climbing from the level `a` of `f` that stays below `m`. -/
structure LowerEnd (W : Bordism X Y) (f : W.carrier → ℝ) (L : ClosedOrientedManifold 1)
    (a m : ℝ) where
  /-- The collar. -/
  map : L.Collar → W.carrier
  contMDiff_map : ContMDiff (collarModel 1) (collarModel 1) ∞ map
  isLocalDiffeomorphAt_map : ∀ p, 0 < halfLineCoord p.2 →
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ map p
  isOrientationPreserving_map : IsOrientationPreserving L.collarOrientation W.orientation map
  map_mem : ∀ p, f (map p) ∈ Ico a m
  map_eq_iff : ∀ p, f (map p) = a ↔ p.2 = 0
  level_subset : f ⁻¹' {a} ⊆ map '' {p | p.2 = 0}
  isOpenEmbedding_map : IsOpenEmbedding fun p ↦ (⟨map p, (map_mem p).1⟩ : f ⁻¹' Ici a)

/-- A collar descending from the level `b` of `f` that stays above `m`. -/
structure UpperEnd (W : Bordism X Y) (f : W.carrier → ℝ) (L : ClosedOrientedManifold 1)
    (b m : ℝ) where
  /-- The collar. -/
  map : L.Collar → W.carrier
  contMDiff_map : ContMDiff (collarModel 1) (collarModel 1) ∞ map
  isLocalDiffeomorphAt_map : ∀ p, 0 < halfLineCoord p.2 →
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ map p
  isOrientationReversing_map : IsOrientationReversing L.collarOrientation W.orientation map
  map_mem : ∀ p, f (map p) ∈ Ioc m b
  map_eq_iff : ∀ p, f (map p) = b ↔ p.2 = 0
  level_subset : f ⁻¹' {b} ⊆ map '' {p | p.2 = 0}
  isOpenEmbedding_map : IsOpenEmbedding fun p ↦ (⟨map p, (map_mem p).2⟩ : f ⁻¹' Iic b)

namespace LevelProduct

variable {W : Bordism X Y} {f : W.carrier → ℝ} {a b : ℝ} (P : LevelProduct W f L a b)

/-- A level product as an open embedding of its range. -/
theorem isOpenEmbedding_restrict :
    IsOpenEmbedding fun q : ↥((univ : Set L.carrier) ×ˢ Ioo a b) ↦ P.toFun q := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_
    (fun q q' h ↦ Subtype.ext (P.bijOn.injOn q.2 q'.2 h))
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact P.isLocalDiffeomorphOn.isLocalHomeomorphOn.comp
    ((isOpen_univ.prod isOpen_Ioo).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
    fun q _ ↦ q.2

/-- A level product followed along an affine change of the value, seen on a collar. -/
theorem isEmbedding_collar {η : ℝ} (hη : 0 < η) {e : ℝ ≃ₜ ℝ}
    (he : ∀ s ∈ Ico 0 η, e s ∈ Ioo a b) :
    IsEmbedding fun p : L.Collar ↦ P.toFun (p.1, e (halfLineCoord (shrink η p.2))) := by
  have hi : IsEmbedding fun z : EuclideanHalfSpace 1 ↦ e (halfLineCoord (shrink η z)) :=
    (e.isEmbedding.comp (LeftInverse.isEmbedding halfLineMk_coord continuous_halfLineMk
      continuous_halfLineCoord)).comp
      ((isLocalDiffeomorph_shrink hη).isOpenEmbedding (injective_shrink hη)).isEmbedding
  have hmem : ∀ p : L.Collar, ((p.1, e (halfLineCoord (shrink η p.2))) : L.carrier × ℝ) ∈
      (univ : Set L.carrier) ×ˢ Ioo a b := fun p ↦
    ⟨mem_univ _, he _ ⟨halfLineCoord_nonneg _,
      (range_shrink hη).le (mem_range_self p.2)⟩⟩
  exact P.isOpenEmbedding_restrict.isEmbedding.comp
    ((IsEmbedding.id.prodMap hi).codRestrict _ hmem)

theorem isLocalDiffeomorphAt_collar {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ g s) {p : L.Collar}
    (hp : 0 < halfLineCoord p.2) (hm : g (halfLineCoord (shrink η p.2)) ∈ Ioo a b) :
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞
      (fun q : L.Collar ↦ P.toFun (q.1, g (halfLineCoord (shrink η q.2)))) p := by
  have h : 0 < halfLineCoord (shrink η p.2) :=
    (halfLineCoord_nonneg _).lt_of_ne fun h ↦ hp.ne' <| halfLineCoord_eq_zero.2
      ((shrink_eq_zero_iff hη).1 (halfLineCoord_eq_zero.1 h.symm))
  exact (((Diffeomorph.refl (𝓡 1) L.carrier ∞).isLocalDiffeomorph p.1).prodMap
    (((isLocalDiffeomorph_shrink hη p.2).comp (K := 𝓘(ℝ)) (P := ℝ)
      (isLocalDiffeomorphAt_halfLineCoord h)).comp (K := 𝓘(ℝ)) (P := ℝ) (hg _))).comp
      (K := collarModel 1) (P := W.carrier)
      (P.isLocalDiffeomorphOn ⟨(p.1, _), mem_univ _, hm⟩)

theorem contMDiff_collar {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : ∀ s ∈ Ico 0 η, g s ∈ Ioo a b) :
    ContMDiff (collarModel 1) (collarModel 1) ∞
      fun q : L.Collar ↦ P.toFun (q.1, g (halfLineCoord (shrink η q.2))) := fun p ↦
  (P.isLocalDiffeomorphOn ⟨(p.1, _), mem_univ _, hm _ ⟨halfLineCoord_nonneg _,
    (range_shrink hη).le (mem_range_self p.2)⟩⟩).contMDiffAt.comp p
    (contMDiff_fst.prodMk (hg.contMDiff.comp (contMDiff_halfLineCoord.comp
      ((isLocalDiffeomorph_shrink hη).contMDiff.comp contMDiff_snd))) p)

/-- The collar climbing from a value in the range of a level product. -/
def lowerEnd (hf : Continuous f) {t m η : ℝ} (hη : 0 < η) (ht : a < t) (hb : t + η ≤ b)
    (hm : t + η ≤ m) :
    LowerEnd W f L t m where
  map p := P.toFun (p.1, t + halfLineCoord (shrink η p.2))
  contMDiff_map := P.contMDiff_collar hη (g := fun s ↦ t + s) (contDiff_const.add contDiff_id)
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  isLocalDiffeomorphAt_map p hp := P.isLocalDiffeomorphAt_collar hη (g := fun s ↦ t + s)
    (fun s ↦ isLocalDiffeomorphAt_line (contDiff_const.add contDiff_id) (fun r ↦ by simp) s) hp
    (have h := (range_shrink hη).le (mem_range_self p.2)
     ⟨by linarith [halfLineCoord_nonneg (shrink η p.2)], by linarith [h.out]⟩)
  isOrientationPreserving_map p := by
    have hlin : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) ManifoldOrientation.real
        ((fun s : ℝ ↦ t + s) ∘ (halfLineCoord ∘ shrink η)) :=
      IsOrientationPreserving.comp
        (fun r ↦ preservesOrientationAt_line_of_deriv_pos (g := fun s : ℝ ↦ t + s) (by simp))
        (isOrientationPreserving_halfLineCoord.comp (isOrientationPreserving_shrink hη)
          (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))
          ((isLocalDiffeomorph_shrink hη).mdifferentiable (by simp)))
        ((contDiff_const.add contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp))
        ((contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink hη).contMDiff).mdifferentiable
          (by simp))
    have hd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) ((fun s : ℝ ↦ t + s) ∘ (halfLineCoord ∘ shrink η)) :=
      ((contDiff_const.add contDiff_id).contMDiff.comp
        (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink hη).contMDiff)).mdifferentiable
        (by simp)
    have hprod := (isOrientationPreserving_id L.orientation).prodMap hlin mdifferentiable_id hd
    have h := (range_shrink hη).le (mem_range_self p.2)
    have hm : ((p.1, t + halfLineCoord (shrink η p.2)) : L.carrier × ℝ) ∈
        (univ : Set L.carrier) ×ˢ Ioo a b :=
      ⟨mem_univ _, by linarith [halfLineCoord_nonneg (shrink η p.2)], by linarith [h.out]⟩
    exact PreservesOrientationAt.comp (g := P.toFun) (P.preservesOrientation _ hm) (hprod p)
      ((P.isLocalDiffeomorphOn ⟨_, hm⟩).mdifferentiableAt (by simp))
      ((mdifferentiable_id.prodMap hd) p)
  map_mem p := by
    have h := (range_shrink hη).le (mem_range_self p.2)
    have h0 := halfLineCoord_nonneg (shrink η p.2)
    rw [P.apply_toFun _ ⟨mem_univ _, by linarith, by linarith [h.out]⟩]
    exact ⟨by linarith, by linarith [h.out]⟩
  map_eq_iff p := by
    have h := (range_shrink hη).le (mem_range_self p.2)
    have h0 := halfLineCoord_nonneg (shrink η p.2)
    rw [P.apply_toFun _ ⟨mem_univ _, by linarith, by linarith [h.out]⟩, add_eq_left,
      halfLineCoord_eq_zero, shrink_eq_zero_iff hη]
  level_subset w hw := by
    have hw' : f w = t := hw
    obtain ⟨⟨y, s⟩, hys, rfl⟩ := P.bijOn.surjOn
      (show w ∈ f ⁻¹' Ioo a b from ⟨by linarith, by linarith⟩)
    obtain rfl : s = t := (P.apply_toFun _ hys).symm.trans hw'
    exact ⟨(y, 0), rfl, by simp [shrink_zero hη]⟩
  isOpenEmbedding_map := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
    · exact P.isEmbedding_collar hη (e := Homeomorph.addLeft t) fun s hs ↦
        ⟨show a < t + s by linarith [hs.1], show t + s < b by linarith [hs.2]⟩
    convert (isOpen_Iio (a := t + η)).preimage (hf.comp continuous_subtype_val) using 1
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨p, hp⟩
      have hp' : P.toFun (p.1, t + halfLineCoord (shrink η p.2)) = w := congrArg Subtype.val hp
      have h := (range_shrink hη).le (mem_range_self p.2)
      show f w < t + η
      rw [← hp', P.apply_toFun _ ⟨mem_univ _, by linarith [halfLineCoord_nonneg (shrink η p.2)],
        by linarith [h.out]⟩]
      linarith [h.out]
    · intro (hw' : f w < t + η)
      have hw'' : t ≤ f w := hw
      obtain ⟨⟨y, s⟩, hys, rfl⟩ := P.bijOn.surjOn
        (show w ∈ f ⁻¹' Ioo a b from ⟨by linarith, by linarith⟩)
      have hs : f (P.toFun (y, s)) = s := P.apply_toFun _ hys
      obtain ⟨r, hr⟩ : halfLineMk (s - t) ∈ range (shrink η) := by
        rw [range_shrink hη]
        show halfLineCoord (halfLineMk (s - t)) < η
        rw [halfLineCoord_mk, max_lt_iff]
        exact ⟨by linarith, hη⟩
      refine ⟨(y, r), Subtype.ext ?_⟩
      show P.toFun (y, t + halfLineCoord (shrink η r)) = P.toFun (y, s)
      rw [hr, halfLineCoord_mk, max_eq_left (by linarith), add_sub_cancel]

/-- The collar descending from a value in the range of a level product. -/
def upperEnd (hf : Continuous f) {t m η : ℝ} (hη : 0 < η) (ha : a ≤ t - η) (ht : t < b)
    (hm : m ≤ t - η) : UpperEnd W f L t m where
  map p := P.toFun (p.1, t - halfLineCoord (shrink η p.2))
  contMDiff_map := P.contMDiff_collar hη (g := fun s ↦ t - s) (contDiff_const.sub contDiff_id)
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  isLocalDiffeomorphAt_map p hp := P.isLocalDiffeomorphAt_collar hη (g := fun s ↦ t - s)
    (fun s ↦ (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph s).comp
      (K := 𝓘(ℝ)) (P := ℝ) (isLocalDiffeomorphAt_line (g := fun u ↦ t + u)
        (contDiff_const.add contDiff_id) (fun r ↦ by simp) _)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [sub_eq_add_neg])) hp
    (have h := (range_shrink hη).le (mem_range_self p.2)
     ⟨by linarith [h.out], by linarith [halfLineCoord_nonneg (shrink η p.2)]⟩)
  isOrientationReversing_map p := by
    have hlin : IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
        (-ManifoldOrientation.real)
        ((fun s : ℝ ↦ t - s) ∘ (halfLineCoord ∘ shrink η)) :=
      IsOrientationPreserving.comp
        (fun r ↦ preservesOrientationAt_line_of_deriv_neg (g := fun s : ℝ ↦ t - s) (by simp))
        (isOrientationPreserving_halfLineCoord.comp (isOrientationPreserving_shrink hη)
          (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))
          ((isLocalDiffeomorph_shrink hη).mdifferentiable (by simp)))
        ((contDiff_const.sub contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp))
        ((contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink hη).contMDiff).mdifferentiable
          (by simp))
    have hd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) ((fun s : ℝ ↦ t - s) ∘ (halfLineCoord ∘ shrink η)) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp
        (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink hη).contMDiff)).mdifferentiable
        (by simp)
    have hprod := (isOrientationPreserving_id L.orientation).prodMap hlin mdifferentiable_id hd
    rw [← ManifoldOrientation.neg_prod_right] at hprod
    have h := (range_shrink hη).le (mem_range_self p.2)
    have hm : ((p.1, t - halfLineCoord (shrink η p.2)) : L.carrier × ℝ) ∈
        (univ : Set L.carrier) ×ˢ Ioo a b :=
      ⟨mem_univ _, by linarith [h.out], by linarith [halfLineCoord_nonneg (shrink η p.2)]⟩
    exact PreservesOrientationAt.comp (g := P.toFun)
      (preservesOrientationAt_neg_neg_iff.2 (P.preservesOrientation _ hm)) (hprod p)
      ((P.isLocalDiffeomorphOn ⟨_, hm⟩).mdifferentiableAt (by simp))
      ((mdifferentiable_id.prodMap hd) p)
  map_mem p := by
    have h := (range_shrink hη).le (mem_range_self p.2)
    have h0 := halfLineCoord_nonneg (shrink η p.2)
    rw [P.apply_toFun _ ⟨mem_univ _, by linarith [h.out], by linarith⟩]
    exact ⟨by linarith [h.out], by linarith⟩
  map_eq_iff p := by
    have h := (range_shrink hη).le (mem_range_self p.2)
    have h0 := halfLineCoord_nonneg (shrink η p.2)
    rw [P.apply_toFun _ ⟨mem_univ _, by linarith [h.out], by linarith⟩, sub_eq_self,
      halfLineCoord_eq_zero, shrink_eq_zero_iff hη]
  level_subset w hw := by
    have hw' : f w = t := hw
    obtain ⟨⟨y, s⟩, hys, rfl⟩ := P.bijOn.surjOn
      (show w ∈ f ⁻¹' Ioo a b from ⟨by linarith, by linarith⟩)
    obtain rfl : s = t := (P.apply_toFun _ hys).symm.trans hw'
    exact ⟨(y, 0), rfl, by simp [shrink_zero hη]⟩
  isOpenEmbedding_map := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
    · exact P.isEmbedding_collar hη (e := Homeomorph.subLeft t) fun s hs ↦
        ⟨show a < t - s by linarith [hs.2], show t - s < b by linarith [hs.1]⟩
    convert (isOpen_Ioi (a := t - η)).preimage (hf.comp continuous_subtype_val) using 1
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨p, hp⟩
      have hp' : P.toFun (p.1, t - halfLineCoord (shrink η p.2)) = w := congrArg Subtype.val hp
      have h := (range_shrink hη).le (mem_range_self p.2)
      show t - η < f w
      rw [← hp', P.apply_toFun _ ⟨mem_univ _, by linarith [h.out],
        by linarith [halfLineCoord_nonneg (shrink η p.2)]⟩]
      linarith [h.out]
    · intro (hw' : t - η < f w)
      have hw'' : f w ≤ t := hw
      obtain ⟨⟨y, s⟩, hys, rfl⟩ := P.bijOn.surjOn
        (show w ∈ f ⁻¹' Ioo a b from ⟨by linarith, by linarith⟩)
      have hs : f (P.toFun (y, s)) = s := P.apply_toFun _ hys
      obtain ⟨r, hr⟩ : halfLineMk (t - s) ∈ range (shrink η) := by
        rw [range_shrink hη]
        show halfLineCoord (halfLineMk (t - s)) < η
        rw [halfLineCoord_mk, max_lt_iff]
        exact ⟨by linarith, hη⟩
      refine ⟨(y, r), Subtype.ext ?_⟩
      show P.toFun (y, t - halfLineCoord (shrink η r)) = P.toFun (y, s)
      rw [hr, halfLineCoord_mk, max_eq_left (by linarith), sub_sub_cancel]

end LevelProduct

section Ends

variable {W : Bordism X Y} {f : W.carrier → ℝ}

/-- A collar of a boundary, composed with a compression, stays below a bound on a short range. -/
theorem exists_shrink_lt {Z : ClosedOrientedManifold 1} {c : Z.Collar → W.carrier}
    (hc : Continuous c) (hf : Continuous f) {U : Set ℝ} (hU : IsOpen U)
    (h₀ : ∀ x, f (c (x, 0)) ∈ U) :
    ∃ η > 0, ∀ p : Z.Collar, f (c (p.1, shrink η p.2)) ∈ U := by
  obtain ⟨ε, hε, h⟩ := exists_collar_subset hc (hU.preimage hf) h₀
  exact ⟨ε, hε, fun p ↦ h p.1 _ ((range_shrink hε).le (mem_range_self p.2))⟩

/-- The collar of the incoming boundary as a collar climbing from the level zero. -/
theorem exists_lowerEnd_zero
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {m : ℝ}
    (hm : 0 < m) :
    ∃ e : LowerEnd W f X 0 m, ∀ x, e.map =ᶠ[𝓝 (x, 0)] W.inCollar := by
  have hc := W.isOpenEmbedding_inCollar.continuous
  have h0 : ∀ x, f (W.inCollar (x, 0)) = 0 := fun x ↦
    hf.preimage_zero.ge (show W.inCollar (x, 0) ∈ W.inBoundary from ⟨x, rfl⟩)
  obtain ⟨η, hη, hlt⟩ := exists_shrink_lt hc hf.isMorse.1.continuous isOpen_Iio
    (U := Iio m) fun x ↦ (h0 x).trans_lt hm
  have hl := isLocalDiffeomorph_prodShrink (M := X.carrier) (d := 1) hη
  have ho : IsOpenEmbedding (W.inCollar ∘ Prod.map id (shrink η)) :=
    W.isOpenEmbedding_inCollar.comp
      (hl.isOpenEmbedding (injective_id.prodMap (injective_shrink hη)))
  have hiff : ∀ p : X.Collar, f (W.inCollar (p.1, shrink η p.2)) = 0 ↔ p.2 = 0 := fun p ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, shrink_zero hη]; exact h0 _⟩
    obtain ⟨x, hx⟩ := hf.preimage_zero.le h
    exact (shrink_eq_zero_iff hη).1
      (congrArg Prod.snd (W.isOpenEmbedding_inCollar.injective hx)).symm
  refine ⟨{
    map := W.inCollar ∘ Prod.map id (shrink η)
    contMDiff_map := W.isLocalDiffeomorph_inCollar.contMDiff.comp hl.contMDiff
    isLocalDiffeomorphAt_map := fun p _ ↦ W.isLocalDiffeomorph_inCollar.comp hl p
    isOrientationPreserving_map := W.isOrientationPreserving_inCollar.comp
      ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrink hη)
        mdifferentiable_id ((isLocalDiffeomorph_shrink hη).mdifferentiable (by simp)))
      (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)) (hl.mdifferentiable (by simp))
    map_mem := fun p ↦ ⟨(hf.mem_Icc _).1, hlt p⟩
    map_eq_iff := hiff
    level_subset := fun w hw ↦ by
      obtain ⟨x, rfl⟩ := hf.preimage_zero.le hw
      exact ⟨(x, 0), rfl, by simp [shrink_zero hη]⟩
    isOpenEmbedding_map := ?_ }, fun x ↦ (prodShrink_eventuallyEq hη x).fun_comp W.inCollar⟩
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ho.isEmbedding, ?_⟩
  convert ho.isOpen_range.preimage continuous_subtype_val using 1
  ext w
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩

/-- The collar of the outgoing boundary as a collar descending from the level one. -/
theorem exists_upperEnd_one
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {m : ℝ}
    (hm : m < 1) :
    ∃ e : UpperEnd W f Y 1 m, ∀ y, e.map =ᶠ[𝓝 (y, 0)] W.outCollar := by
  have hc := W.isOpenEmbedding_outCollar.continuous
  have h1 : ∀ y, f (W.outCollar (y, 0)) = 1 := fun y ↦
    hf.preimage_one.ge (show W.outCollar (y, 0) ∈ W.outBoundary from ⟨y, rfl⟩)
  obtain ⟨η, hη, hlt⟩ := exists_shrink_lt hc hf.isMorse.1.continuous isOpen_Ioi
    (U := Ioi m) fun y ↦ hm.trans_eq (h1 y).symm
  have hl := isLocalDiffeomorph_prodShrink (M := Y.carrier) (d := 1) hη
  have ho : IsOpenEmbedding (W.outCollar ∘ Prod.map id (shrink η)) :=
    W.isOpenEmbedding_outCollar.comp
      (hl.isOpenEmbedding (injective_id.prodMap (injective_shrink hη)))
  have hiff : ∀ p : Y.Collar, f (W.outCollar (p.1, shrink η p.2)) = 1 ↔ p.2 = 0 := fun p ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, shrink_zero hη]; exact h1 _⟩
    obtain ⟨x, hx⟩ := hf.preimage_one.le h
    exact (shrink_eq_zero_iff hη).1
      (congrArg Prod.snd (W.isOpenEmbedding_outCollar.injective hx)).symm
  refine ⟨{
    map := W.outCollar ∘ Prod.map id (shrink η)
    contMDiff_map := W.isLocalDiffeomorph_outCollar.contMDiff.comp hl.contMDiff
    isLocalDiffeomorphAt_map := fun p _ ↦ W.isLocalDiffeomorph_outCollar.comp hl p
    isOrientationReversing_map := IsOrientationPreserving.comp W.isOrientationReversing_outCollar
      ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrink hη)
        mdifferentiable_id ((isLocalDiffeomorph_shrink hη).mdifferentiable (by simp)))
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)) (hl.mdifferentiable (by simp))
    map_mem := fun p ↦ ⟨hlt p, (hf.mem_Icc _).2⟩
    map_eq_iff := hiff
    level_subset := fun w hw ↦ by
      obtain ⟨x, rfl⟩ := hf.preimage_one.le hw
      exact ⟨(x, 0), rfl, by simp [shrink_zero hη]⟩
    isOpenEmbedding_map := ?_ }, fun x ↦ (prodShrink_eventuallyEq hη x).fun_comp W.outCollar⟩
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ho.isEmbedding, ?_⟩
  convert ho.isOpen_range.preimage continuous_subtype_val using 1
  ext w
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩

end Ends

/-- A level along which `W` may be cut: near it a chart `L × ℝ → W` whose second coordinate is
the value, and on either side, as far as the level is not an end, short collars agreeing with
it. -/
structure CutLevel (W : Bordism X Y) (f : W.carrier → ℝ) (L : ClosedOrientedManifold 1)
    (t : ℝ) where
  /-- The chart. -/
  chart : L.carrier × ℝ → W.carrier
  mem_Icc : t ∈ Icc (0 : ℝ) 1
  apply_chart : ∀ x, f ∘ chart =ᶠ[𝓝[(univ : Set L.carrier) ×ˢ Icc (0 : ℝ) 1] (x, t)] Prod.snd
  exists_lowerEnd : t < 1 → ∀ m, t < m → ∃ e : LowerEnd W f L t m,
    ∀ x, e.map =ᶠ[𝓝 (x, 0)] fun p ↦ chart (p.1, t + halfLineCoord p.2)
  exists_upperEnd : 0 < t → ∀ m, m < t → ∃ e : UpperEnd W f L t m,
    ∀ x, e.map =ᶠ[𝓝 (x, 0)] fun p ↦ chart (p.1, t - halfLineCoord p.2)
  isLocalDiffeomorphAt_chart : t ∈ Ioo (0 : ℝ) 1 → ∀ x,
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (collarModel 1) ∞ chart (x, t)

variable {W : Bordism X Y} {f : W.carrier → ℝ}

/-- The incoming boundary as a cut level. -/
def CutLevel.bottom (hf : IsStandardMorse W f) : CutLevel W f X 0 where
  chart p := W.inCollar (p.1, halfLineMk p.2)
  mem_Icc := ⟨le_rfl, zero_le_one⟩
  apply_chart x := by
    have ht : Tendsto (fun p : X.carrier × ℝ ↦ (p.1, halfLineMk p.2)) (𝓝 (x, 0)) (𝓝 (x, 0)) := by
      have h := (continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)).tendsto
        ((x, 0) : X.carrier × ℝ)
      rwa [show ((x, 0) : X.carrier × ℝ).1 = x from rfl, comp_apply,
        halfLineMk_of_nonpos le_rfl] at h
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (hf.eq_inCollar x)), self_mem_nhdsWithin]
      with p hp hp'
    exact hp.trans ((halfLineCoord_mk _).trans (max_eq_left hp'.2.1))
  exists_lowerEnd _ m hm := by
    obtain ⟨e, he⟩ := exists_lowerEnd_zero hf.adapted hm
    exact ⟨e, fun x ↦ (he x).trans (Eventually.of_forall fun p ↦ by simp)⟩
  exists_upperEnd h := absurd h (lt_irrefl 0)
  isLocalDiffeomorphAt_chart h := absurd h.1 (lt_irrefl 0)

/-- The outgoing boundary as a cut level. -/
def CutLevel.top (hf : IsStandardMorse W f) : CutLevel W f Y 1 where
  chart p := W.outCollar (p.1, halfLineMk (1 - p.2))
  mem_Icc := ⟨zero_le_one, le_rfl⟩
  apply_chart y := by
    have ht : Tendsto (fun p : Y.carrier × ℝ ↦ (p.1, halfLineMk (1 - p.2))) (𝓝 (y, 1))
        (𝓝 (y, 0)) := by
      have h := (continuous_fst.prodMk (continuous_halfLineMk.comp
        (continuous_const (y := (1 : ℝ)) |>.sub continuous_snd))).tendsto
        ((y, 1) : Y.carrier × ℝ)
      simpa [halfLineMk_of_nonpos] using h
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (hf.eq_outCollar y)), self_mem_nhdsWithin]
      with p hp hp'
    refine hp.trans ?_
    show 1 - halfLineCoord (halfLineMk (1 - p.2)) = p.2
    rw [halfLineCoord_mk, max_eq_left (by linarith [hp'.2.2]), sub_sub_cancel]
  exists_lowerEnd h := absurd h (lt_irrefl 1)
  exists_upperEnd _ m hm := by
    obtain ⟨e, he⟩ := exists_upperEnd_one hf.adapted hm
    exact ⟨e, fun x ↦ (he x).trans (Eventually.of_forall fun p ↦ by simp)⟩
  isLocalDiffeomorphAt_chart h := absurd h.2 (lt_irrefl 1)

/-- A value inside the range of a level product as a cut level. -/
def CutLevel.ofProduct (hf : Continuous f) {a b t : ℝ} (P : LevelProduct W f L a b)
    (h0 : 0 ≤ a) (h1 : b ≤ 1) (ht : t ∈ Ioo a b) : CutLevel W f L t where
  chart := P.toFun
  mem_Icc := ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩
  apply_chart x := nhdsWithin_le_nhds <| eventually_of_mem
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩) P.apply_toFun
  exists_lowerEnd _ m hm := by
    have hη : 0 < min (b - t) (m - t) := lt_min (by linarith [ht.2]) (by linarith)
    refine ⟨P.lowerEnd hf hη ht.1 (by linarith [min_le_left (b - t) (m - t)])
      (by linarith [min_le_right (b - t) (m - t)]), fun x ↦ ?_⟩
    filter_upwards [prodShrink_eventuallyEq hη x] with p hp
    have h : shrink (min (b - t) (m - t)) p.2 = p.2 := congrArg Prod.snd hp
    show P.toFun _ = P.toFun _
    rw [h]
  exists_upperEnd _ m hm := by
    have hη : 0 < min (t - a) (t - m) := lt_min (by linarith [ht.1]) (by linarith)
    refine ⟨P.upperEnd hf hη (by linarith [min_le_left (t - a) (t - m)]) ht.2
      (by linarith [min_le_right (t - a) (t - m)]), fun x ↦ ?_⟩
    filter_upwards [prodShrink_eventuallyEq hη x] with p hp
    have h : shrink (min (t - a) (t - m)) p.2 = p.2 := congrArg Prod.snd hp
    show P.toFun _ = P.toFun _
    rw [h]
  isLocalDiffeomorphAt_chart _ x := P.isLocalDiffeomorphOn ⟨(x, t), mem_univ x, ht⟩

end Canon.TQFT
