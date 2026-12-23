import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.CylinderEnd
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Ends
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutLevel
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# Straight slabs of 2-bordisms as bordisms

The curve of a closed Moore bordism is a closed one-manifold, and the surface of a 2-bordism is a
manifold on the collar model without boundary; its part over a straight interval of heights is a
piece of it, hence a bordism between the two closed one-manifolds, whose collars run straight up
and straight down. For signs in `ℤˣ` the curves are oriented and the surface gets the orientation
opposite to its signs: the flip turns the frames `(height, curve)` of a cylinder into
`(curve, collar)`.

## Main definitions

* `MooreBordism.curve M`, `MooreBordism.closedManifold M`: the curve as a closed manifold, and as
  a closed oriented one.
* `TwoBordism.Surface S`: the surface on the collar model.
* `TwoBordism.IsStraight.slabPiece`, `TwoBordism.IsStraight.slab`: the slab as a piece of the
  surface, and as an oriented one.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε]
  {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}

/-- The curve of a closed Moore bordism. -/
@[reducible]
def MooreBordism.curve (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty) :
    ClosedManifold 1 where
  carrier := M.toSubmanifold.Space

/-- The curve of a closed Moore bordism, oriented by its signs. -/
@[reducible]
def MooreBordism.closedManifold
    (M : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) :
    ClosedOrientedManifold 1 where
  carrier := M.toSubmanifold.Space
  orientation := M.toSubmanifold.orientation

namespace TwoBordism

section

variable (S : TwoBordism M N)

/-- The surface of a 2-bordism, on the model of collared surfaces. -/
def Surface : Type := Remodelled S.toSubmanifold.Space (interiorModel 1)

instance : TopologicalSpace S.Surface :=
  inferInstanceAs (TopologicalSpace (Remodelled S.toSubmanifold.Space (interiorModel 1)))

instance : T2Space S.Surface :=
  inferInstanceAs (T2Space (Remodelled S.toSubmanifold.Space (interiorModel 1)))

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) S.Surface :=
  Remodelled.chartedSpace (M := S.toSubmanifold.Space) rfl

instance : IsManifold (collarModel 1) ∞ S.Surface :=
  Remodelled.isManifold (M := S.toSubmanifold.Space) rfl (contMDiff_interiorModel 1)
    (contMDiffOn_interiorModel_symm 1)

/-- The identification of the surface with the space of its signed submanifold. -/
def surfaceEquiv : S.toSubmanifold.Space ≃ₘ^∞⟮𝓡 2, collarModel 1⟯ S.Surface :=
  (Remodelled.exists_diffeomorph (M := S.toSubmanifold.Space) (e := interiorModel 1) rfl
    (contMDiff_interiorModel 1) (contMDiffOn_interiorModel_symm 1)).choose

/-- The place of a point of the surface. -/
def surfaceVal (z : S.Surface) : SurfaceAmbient := S.toSubmanifold.incl (S.surfaceEquiv.symm z)

theorem surfaceVal_surfaceEquiv (q : S.toSubmanifold.Space) :
    S.surfaceVal (S.surfaceEquiv q) = S.toSubmanifold.incl q := by
  rw [surfaceVal, Diffeomorph.symm_apply_apply]

theorem isEmbedding_surfaceVal : IsEmbedding S.surfaceVal :=
  S.toSubmanifold.isEmbedding_incl.comp S.surfaceEquiv.symm.toHomeomorph.isEmbedding

theorem range_surfaceVal : range S.surfaceVal = S.toSubmanifold.carrier := by
  rw [show S.surfaceVal = S.toSubmanifold.incl ∘ S.surfaceEquiv.symm from rfl, range_comp,
    show range S.surfaceEquiv.symm = univ from S.surfaceEquiv.symm.surjective.range_eq, image_univ,
    SignedSubmanifold.range_incl]

theorem isInteriorPoint_surface (z : S.Surface) : (collarModel 1).IsInteriorPoint z := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h ↦ ?_
  have h' : z ∈ (collarModel 1).boundary S.Surface := h
  rw [← S.surfaceEquiv.image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty] at h'
  exact h'

variable {S} {a b : ℝ}

theorem IsStraight.agreeOn_bottom (h : S.IsStraight a b) :
    AgreeOn (Iio (a + 1) ×ˢ univ) S.toSubmanifold M.toSubmanifold.cylinder :=
  h.bottom.mono fun _ hq ↦ hq.1

theorem IsStraight.agreeOn_top (h : S.IsStraight a b) :
    AgreeOn (Ioi (b - 1) ×ˢ univ) S.toSubmanifold N.toSubmanifold.cylinder :=
  h.top.mono fun _ hq ↦ hq.1

variable {L : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} {U : Set ℝ}
  (hU : AgreeOn (U ×ˢ univ) S.toSubmanifold L.toSubmanifold.cylinder) (s₀ : U)

/-- A straight collar in the surface: the points over `L` at the heights `g`. -/
def endCollar (g : EuclideanHalfSpace 1 → ℝ) (p : L.toSubmanifold.Space × EuclideanHalfSpace 1) :
    S.Surface :=
  S.surfaceEquiv (endPoint hU s₀ (p.1, g p.2))

variable {g : EuclideanHalfSpace 1 → ℝ} (hUo : IsOpen U) (hg : ∀ z, g z ∈ U)

theorem surfaceVal_endCollar (hg : ∀ z, g z ∈ U)
    (p : L.toSubmanifold.Space × EuclideanHalfSpace 1) :
    S.surfaceVal (endCollar hU s₀ g p) = (g p.2, L.toSubmanifold.incl p.1) :=
  (S.surfaceVal_surfaceEquiv _).trans (incl_endPoint hU s₀ (hg p.2))

include hUo hg in
theorem contMDiff_endCollar (hgs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ g) :
    ContMDiff (collarModel 1) (collarModel 1) ∞ (endCollar hU s₀ g) := fun p ↦
  S.surfaceEquiv.contMDiff.contMDiffAt.comp p
    ((contMDiffAt_endPoint hU s₀ hUo (p := (p.1, g p.2)) (hg p.2)).comp p
      ((contMDiff_fst.prodMk (hgs.comp contMDiff_snd)) p))

include hUo hg in
theorem isLocalDiffeomorphAt_endCollar {p : L.toSubmanifold.Space × EuclideanHalfSpace 1}
    (hgd : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ g p.2) :
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (endCollar hU s₀ g) p :=
  ((((Diffeomorph.refl (𝓡 1) L.toSubmanifold.Space ∞).isLocalDiffeomorph p.1).prodMap hgd).comp
    _ _ (isLocalDiffeomorphAt_endPoint hU s₀ hUo (p := (p.1, g p.2)) (hg p.2))).comp _ _
    (S.surfaceEquiv.isLocalDiffeomorph _)

/-- The height of a climbing collar of width `1 / 4`. -/
def climb (a : ℝ) (z : EuclideanHalfSpace 1) : ℝ := a + halfLineCoord (shrink (1 / 4) z)

/-- The height of a descending collar of width `1 / 4`. -/
def descend (b : ℝ) (z : EuclideanHalfSpace 1) : ℝ := b - halfLineCoord (shrink (1 / 4) z)

theorem halfLineCoord_shrink_lt (z : EuclideanHalfSpace 1) :
    halfLineCoord (shrink (1 / 4) z) < 1 / 4 :=
  (range_shrink (η := 1 / 4) (by norm_num)).le (mem_range_self z)

theorem climb_mem (a : ℝ) (z : EuclideanHalfSpace 1) : climb a z ∈ Ico a (a + 1 / 4) :=
  ⟨le_add_of_nonneg_right (halfLineCoord_nonneg _), add_lt_add_right (halfLineCoord_shrink_lt z) a⟩

theorem descend_mem (b : ℝ) (z : EuclideanHalfSpace 1) : descend b z ∈ Ioc (b - 1 / 4) b :=
  ⟨sub_lt_sub_left (halfLineCoord_shrink_lt z) b, sub_le_self b (halfLineCoord_nonneg _)⟩

theorem contMDiff_climb (a : ℝ) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (climb a) :=
  contMDiff_const.add
    (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink (by norm_num)).contMDiff)

theorem contMDiff_descend (b : ℝ) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (descend b) :=
  contMDiff_const.sub
    (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrink (by norm_num)).contMDiff)

theorem halfLineCoord_shrink_pos {z : EuclideanHalfSpace 1} (hz : 0 < halfLineCoord z) :
    0 < halfLineCoord (shrink (1 / 4) z) :=
  (halfLineCoord_nonneg _).lt_of_ne fun h ↦ hz.ne' <| halfLineCoord_eq_zero.2 <|
    (shrink_eq_zero_iff (by norm_num)).1 (halfLineCoord_eq_zero.1 h.symm)

theorem isLocalDiffeomorphAt_climb (a : ℝ) {z : EuclideanHalfSpace 1}
    (hz : 0 < halfLineCoord z) : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (climb a) z :=
  (((isLocalDiffeomorph_shrink (η := 1 / 4) (by norm_num) z).comp (K := 𝓘(ℝ)) (P := ℝ)
    (isLocalDiffeomorphAt_halfLineCoord (halfLineCoord_shrink_pos hz))).comp (K := 𝓘(ℝ)) (P := ℝ)
      (isLocalDiffeomorphAt_line (g := fun s ↦ a + s) (contDiff_const.add contDiff_id)
        (fun _ ↦ by simp) _) :)

theorem isLocalDiffeomorphAt_descend (b : ℝ) {z : EuclideanHalfSpace 1}
    (hz : 0 < halfLineCoord z) : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (descend b) z :=
  ((isLocalDiffeomorphAt_climb (-b) hz).comp (K := 𝓘(ℝ)) (P := ℝ)
    ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [climb, descend, sub_eq_neg_add])

theorem isOrientationPreserving_climb (a : ℝ) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) ManifoldOrientation.real (climb a) :=
  IsOrientationPreserving.comp
    (fun r ↦ preservesOrientationAt_line_of_deriv_pos (g := fun s : ℝ ↦ a + s) (by simp))
    (isOrientationPreserving_halfLineCoord.comp (isOrientationPreserving_shrink (by norm_num))
      (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))
      ((isLocalDiffeomorph_shrink (by norm_num)).mdifferentiable (by simp)))
    ((contDiff_const.add contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp))
    ((contMDiff_halfLineCoord.comp
        (isLocalDiffeomorph_shrink (by norm_num)).contMDiff).mdifferentiable
      (by simp))

theorem isOrientationPreserving_descend (b : ℝ) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (-ManifoldOrientation.real)
      (descend b) := by
  have hneg : IsOrientationPreserving ManifoldOrientation.real (-ManifoldOrientation.real)
      (fun s : ℝ ↦ -s) := fun r ↦ by
    refine (preservesOrientationAt_or_neg (o := ManifoldOrientation.real)
      (o' := ManifoldOrientation.real) ?_).resolve_left fun hp ↦ ?_
    · exact bijective_differential
          ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph r)
        (by simp)
    · have hp' : PreservesOrientation (differential 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ -s) r).toLinearMap
          realOrientation realOrientation := hp
      rw [preservesOrientation_self_iff_det_pos, ← LinearMap.det_toMatrix
          (Module.Basis.singleton (Fin 1) ℝ),
        Matrix.det_fin_one, LinearMap.toMatrix_apply] at hp'
      simp [differential, mfderiv_eq_fderiv] at hp'
      linarith
  have h := hneg.comp (isOrientationPreserving_climb (-b))
    (contDiff_neg.contMDiff.mdifferentiable (n := ∞) (by simp))
    ((contMDiff_climb (-b)).mdifferentiable (by simp))
  rwa [show (fun s : ℝ ↦ -s) ∘ climb (-b) = descend b from
    funext fun z ↦ by simp [climb, descend, sub_eq_neg_add]] at h

theorem isEmbedding_climb (a : ℝ) : IsEmbedding (climb a) :=
  ((Homeomorph.addLeft a).isEmbedding.comp (LeftInverse.isEmbedding halfLineMk_coord
    continuous_halfLineMk continuous_halfLineCoord)).comp
    ((isLocalDiffeomorph_shrink (by norm_num)).isOpenEmbedding
      (injective_shrink (by norm_num))).isEmbedding

theorem isEmbedding_descend (b : ℝ) : IsEmbedding (descend b) := by
  have h := (Homeomorph.neg ℝ).isEmbedding.comp (isEmbedding_climb (-b))
  rwa [show ⇑(Homeomorph.neg ℝ) ∘ climb (-b) = descend b from
    funext fun z ↦ by simp [climb, descend, sub_eq_neg_add]] at h

theorem exists_climb_eq {a s : ℝ} (hs : s ∈ Ico a (a + 1 / 4)) : ∃ z, climb a z = s := by
  obtain ⟨z, hz⟩ : halfLineMk (s - a) ∈ range (shrink (1 / 4)) := by
    rw [range_shrink (by norm_num)]
    show halfLineCoord (halfLineMk (s - a)) < 1 / 4
    rw [halfLineCoord_mk, max_lt_iff]
    exact ⟨by linarith [hs.2], by norm_num⟩
  refine ⟨z, ?_⟩
  rw [climb, hz, halfLineCoord_mk, max_eq_left (by linarith [hs.1])]
  ring

theorem climb_eq_self_iff {a : ℝ} {z : EuclideanHalfSpace 1} : climb a z = a ↔ z = 0 := by
  rw [climb, add_eq_left, halfLineCoord_eq_zero, shrink_eq_zero_iff (by norm_num)]

theorem descend_eq_self_iff {b : ℝ} {z : EuclideanHalfSpace 1} : descend b z = b ↔ z = 0 := by
  rw [descend, sub_eq_self, halfLineCoord_eq_zero, shrink_eq_zero_iff (by norm_num)]

/-- The points of the surface over an interval of heights. -/
def slabCarrier (S : TwoBordism M N) (a b : ℝ) : Set S.Surface :=
  {z | (S.surfaceVal z).1 ∈ Icc a b}

theorem surfaceVal_climb (h : S.IsStraight a b) (p : M.toSubmanifold.Space × EuclideanHalfSpace 1) :
    S.surfaceVal (endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a) p) =
      (climb a p.2, M.toSubmanifold.incl p.1) :=
  surfaceVal_endCollar _ _ (fun z ↦ show climb a z < a + 1 by linarith [(climb_mem a z).2]) p

theorem surfaceVal_descend (h : S.IsStraight a b)
    (p : N.toSubmanifold.Space × EuclideanHalfSpace 1) :
    S.surfaceVal (endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b) p) =
      (descend b p.2, N.toSubmanifold.incl p.1) :=
  surfaceVal_endCollar _ _ (fun z ↦ show b - 1 < descend b z by linarith [(descend_mem b z).1]) p

theorem range_climbCollar (h : S.IsStraight a b) :
    range (endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a)) =
      S.surfaceVal ⁻¹' {q | q.1 ∈ Ico a (a + 1 / 4)} := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦ ?_) fun z hz ↦ ?_
  · rw [mem_preimage, surfaceVal_climb h]
    exact climb_mem a p.2
  · have hmem : S.surfaceVal z ∈ S.toSubmanifold.carrier := S.range_surfaceVal ▸ mem_range_self z
    have hlt : (S.surfaceVal z).1 < a + 1 := by
      have : (S.surfaceVal z).1 < a + 1 / 4 := hz.2
      linarith
    obtain ⟨r, hr⟩ := exists_climb_eq hz
    refine ⟨(M.toSubmanifold.point _ ((h.mem_bottom hlt).1 hmem), r),
      S.isEmbedding_surfaceVal.injective ?_⟩
    rw [surfaceVal_climb h]
    exact Prod.ext hr rfl

theorem range_descendCollar (h : S.IsStraight a b) :
    range (endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b)) =
      S.surfaceVal ⁻¹' {q | q.1 ∈ Ioc (b - 1 / 4) b} := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦ ?_) fun z hz ↦ ?_
  · rw [mem_preimage, surfaceVal_descend h]
    exact descend_mem b p.2
  · have hmem : S.surfaceVal z ∈ S.toSubmanifold.carrier := S.range_surfaceVal ▸ mem_range_self z
    have hlt : b - 1 < (S.surfaceVal z).1 := by
      have : b - 1 / 4 < (S.surfaceVal z).1 := hz.1
      linarith
    obtain ⟨r, hr⟩ := exists_climb_eq (a := -b) (s := -(S.surfaceVal z).1)
      ⟨neg_le_neg hz.2, by
        have : b - 1 / 4 < (S.surfaceVal z).1 := hz.1
        linarith⟩
    refine ⟨(N.toSubmanifold.point _ ((h.mem_top hlt).1 hmem), r),
      S.isEmbedding_surfaceVal.injective ?_⟩
    rw [surfaceVal_descend h]
    refine Prod.ext ?_ rfl
    simp only [climb, descend] at hr ⊢
    linarith

theorem IsStraight.isCompact_slabCarrier (h : S.IsStraight a b) :
    IsCompact (slabCarrier S a b) := by
  have := h.le
  rw [S.isEmbedding_surfaceVal.isCompact_iff]
  convert S.isCompact_inter_heightSlab a b using 1
  rw [← S.range_surfaceVal, inter_comm, ← image_preimage_eq_inter_range]
  rfl

/-- A straight slab as a piece of the surface, with straight collars. -/
def IsStraight.slabPiece (h : S.IsStraight a b) :
    SmoothPiece (d := 1) S.Surface M.toSubmanifold.Space N.toSubmanifold.Space where
  carrier := slabCarrier S a b
  inMap := endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a)
  outMap := endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b)
  isCompact_carrier := h.isCompact_slabCarrier
  inMap_mem p := by
    show (S.surfaceVal _).1 ∈ Icc a b
    rw [surfaceVal_climb h]
    exact ⟨(climb_mem a p.2).1, by linarith [(climb_mem a p.2).2, h.le]⟩
  outMap_mem p := by
    show (S.surfaceVal _).1 ∈ Icc a b
    rw [surfaceVal_descend h]
    exact ⟨by linarith [(descend_mem b p.2).1, h.le], (descend_mem b p.2).2⟩
  isOpenEmbedding_inMap := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      ((IsEmbedding.of_comp_iff S.isEmbedding_surfaceVal).1 ?_), ?_⟩
    · convert (Homeomorph.prodComm _ ℝ).isEmbedding.comp
        (M.toSubmanifold.isEmbedding_incl.prodMap (isEmbedding_climb a)) using 1
      exact funext fun p ↦ surfaceVal_climb h p
    convert (isOpen_Iio (a := a + 1 / 4)).preimage
      (continuous_fst.comp (S.isEmbedding_surfaceVal.continuous.comp
          continuous_subtype_val)) using 1
    ext ⟨z, hz⟩
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz' ↦ ?_⟩
    · have := (range_climbCollar h).le ⟨p, congrArg Subtype.val hp⟩
      exact this.2
    · obtain ⟨p, hp⟩ := (range_climbCollar h).ge (show z ∈ _ from ⟨hz.1, hz'⟩)
      exact ⟨p, Subtype.ext hp⟩
  isOpenEmbedding_outMap := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      ((IsEmbedding.of_comp_iff S.isEmbedding_surfaceVal).1 ?_), ?_⟩
    · convert (Homeomorph.prodComm _ ℝ).isEmbedding.comp
        (N.toSubmanifold.isEmbedding_incl.prodMap (isEmbedding_descend b)) using 1
      exact funext fun p ↦ surfaceVal_descend h p
    convert (isOpen_Ioi (a := b - 1 / 4)).preimage
      (continuous_fst.comp (S.isEmbedding_surfaceVal.continuous.comp
          continuous_subtype_val)) using 1
    ext ⟨z, hz⟩
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz' ↦ ?_⟩
    · have := (range_descendCollar h).le ⟨p, congrArg Subtype.val hp⟩
      exact this.1
    · obtain ⟨p, hp⟩ := (range_descendCollar h).ge (show z ∈ _ from ⟨hz', hz.2⟩)
      exact ⟨p, Subtype.ext hp⟩
  contMDiff_inMap := contMDiff_endCollar _ _ isOpen_Iio
    (fun z ↦ show climb a z < a + 1 by linarith [(climb_mem a z).2]) (contMDiff_climb a)
  contMDiff_outMap := contMDiff_endCollar _ _ isOpen_Ioi
    (fun z ↦ show b - 1 < descend b z by linarith [(descend_mem b z).1]) (contMDiff_descend b)
  isLocalDiffeomorphAt_inMap p hp := isLocalDiffeomorphAt_endCollar _ _ isOpen_Iio
    (fun z ↦ show climb a z < a + 1 by linarith [(climb_mem a z).2])
    (isLocalDiffeomorphAt_climb a hp)
  isLocalDiffeomorphAt_outMap p hp := isLocalDiffeomorphAt_endCollar _ _ isOpen_Ioi
    (fun z ↦ show b - 1 < descend b z by linarith [(descend_mem b z).1])
    (isLocalDiffeomorphAt_descend b hp)
  disjoint_maps := by
    rw [range_climbCollar h, range_descendCollar h, disjoint_left]
    intro z hz hz'
    have h1 : (S.surfaceVal z).1 < a + 1 / 4 := hz.2
    have h2 : b - 1 / 4 < (S.surfaceVal z).1 := hz'.1
    linarith [h.le]
  isOpen_inner := by
    show IsOpen (slabCarrier S a b \ (endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a) ''
      {p | p.2 = 0} ∪ endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b) '' {p | p.2 = 0}))
    convert (isOpen_Ioo (a := a) (b := b)).preimage
      (continuous_fst.comp S.isEmbedding_surfaceVal.continuous) using 1
    ext z
    refine ⟨fun ⟨hz, hn⟩ ↦ ⟨hz.1.lt_of_ne fun he ↦ hn (.inl ?_),
      hz.2.lt_of_ne fun he ↦ hn (.inr ?_)⟩, fun hz ↦ ⟨⟨hz.1.le, hz.2.le⟩, ?_⟩⟩
    · obtain ⟨p, hp⟩ := (range_climbCollar h).ge (show z ∈ _ from ⟨he.le, by linarith⟩)
      refine ⟨p, (climb_eq_self_iff (a := a)).1 ?_, hp⟩
      rw [← hp, surfaceVal_climb h] at he
      exact he.symm
    · obtain ⟨p, hp⟩ := (range_descendCollar h).ge (show z ∈ _ from ⟨by linarith, he.le⟩)
      refine ⟨p, (descend_eq_self_iff (b := b)).1 ?_, hp⟩
      rw [← hp, surfaceVal_descend h] at he
      exact he
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have h1 := hz.1
        simp only [comp_apply, surfaceVal_climb h] at h1
        exact h1.ne' (climb_eq_self_iff.2 hp)
      · have h1 := hz.2
        simp only [comp_apply, surfaceVal_descend h] at h1
        exact h1.ne (descend_eq_self_iff.2 hp)
  isInteriorPoint w _ := S.isInteriorPoint_surface w

/-- Points strictly between the ends of a straight interval are inner points of the slab. -/
theorem IsStraight.mem_inner_slabPiece (h : S.IsStraight a b) {z : S.Surface}
    (hz : (S.surfaceVal z).1 ∈ Ioo a b) : z ∈ h.slabPiece.inner := by
  refine ⟨Ioo_subset_Icc_self hz, ?_⟩
  rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · rw [show h.slabPiece.inMap p = endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a) p from
      rfl, surfaceVal_climb h] at hz
    exact hz.1.ne' (climb_eq_self_iff.2 hp)
  · rw [show h.slabPiece.outMap p = endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b) p from
      rfl, surfaceVal_descend h] at hz
    exact hz.2.ne (descend_eq_self_iff.2 hp)

end

section

variable {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
  (S : TwoBordism M N) {a b : ℝ}

/-- The orientation of the surface opposite to the signs. -/
def surfaceOrientation : ManifoldOrientation (collarModel 1) S.Surface :=
  (-S.toSubmanifold.orientation).comap S.surfaceEquiv.symm
    (S.surfaceEquiv.symm.contMDiff.of_le (by simp)) fun z ↦
      bijective_differential (S.surfaceEquiv.symm.isLocalDiffeomorph z) (by simp)

theorem isOrientationPreserving_surfaceEquiv :
    IsOrientationPreserving (-S.toSubmanifold.orientation) S.surfaceOrientation S.surfaceEquiv :=
  (ManifoldOrientation.isOrientationPreserving_comap _ _ _ _).symm_diffeomorph

variable {S} {L : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty} {U : Set ℝ}
  (hU : AgreeOn (U ×ˢ univ) S.toSubmanifold L.toSubmanifold.cylinder) (s₀ : U)
  {g : EuclideanHalfSpace 1 → ℝ} (hUo : IsOpen U) (hg : ∀ z, g z ∈ U)

include hUo hg in
theorem preservesOrientationAt_endCollar (hgs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ g)
    {o : ManifoldOrientation 𝓘(ℝ) ℝ} {o' : ManifoldOrientation (collarModel 1) S.Surface}
    (p : L.closedManifold.Collar)
    (hgo : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) o g)
    (hend : ∀ q : L.toSubmanifold.Space × ℝ, q.2 ∈ U → PreservesOrientationAt
      (L.toSubmanifold.orientation.prod o) o' (S.surfaceEquiv ∘ endPoint hU s₀) q) :
    PreservesOrientationAt L.closedManifold.collarOrientation o' (endCollar hU s₀ g) p :=
  (hend (p.1, g p.2) (hg p.2)).comp (f := Prod.map id g)
    (((isOrientationPreserving_id L.toSubmanifold.orientation).prodMap hgo mdifferentiable_id
      (hgs.mdifferentiable (by simp))) p)
    (((S.surfaceEquiv.contMDiff _).comp _
      (contMDiffAt_endPoint hU s₀ hUo (p := (p.1, g p.2)) (hg p.2))).mdifferentiableAt (by simp))
    ((mdifferentiable_id.prodMap (hgs.mdifferentiable (by simp))) p)

include hUo in
/-- Climbing in height preserves orientation. -/
theorem preservesOrientationAt_surfaceEquiv_endPoint {q : L.toSubmanifold.Space × ℝ}
    (hq : q.2 ∈ U) :
    PreservesOrientationAt (L.toSubmanifold.orientation.prod ManifoldOrientation.real)
      S.surfaceOrientation (S.surfaceEquiv ∘ endPoint hU s₀) q :=
  PreservesOrientationAt.comp (S.isOrientationPreserving_surfaceEquiv _)
    (preservesOrientation_endPoint hU s₀ hUo hq)
    (S.surfaceEquiv.mdifferentiable (by simp) _)
    ((contMDiffAt_endPoint hU s₀ hUo hq).mdifferentiableAt (by simp))

/-- A straight slab as an oriented piece of the surface, with straight collars. -/
def IsStraight.slab (h : S.IsStraight a b) :
    CollaredPiece S.surfaceOrientation M.closedManifold N.closedManifold where
  toSmoothPiece := h.slabPiece
  isOrientationPreserving_inMap p := preservesOrientationAt_endCollar _ _ isOpen_Iio
    (fun z ↦ show climb a z < a + 1 by linarith [(climb_mem a z).2]) (contMDiff_climb a) p
    (isOrientationPreserving_climb a)
    fun q hq ↦ preservesOrientationAt_surfaceEquiv_endPoint _ _ isOpen_Iio hq
  isOrientationReversing_outMap p := preservesOrientationAt_endCollar _ _ isOpen_Ioi
    (fun z ↦ show b - 1 < descend b z by linarith [(descend_mem b z).1]) (contMDiff_descend b) p
    (isOrientationPreserving_descend b) fun q hq ↦ by
      rw [← ManifoldOrientation.neg_prod_right]
      exact preservesOrientationAt_neg_neg_iff.2
        (preservesOrientationAt_surfaceEquiv_endPoint _ _ isOpen_Ioi hq)

end

end TwoBordism

end Canon
