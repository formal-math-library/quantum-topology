/-
The open manifold in which the space of a handle cobordism lies.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The ambient manifold of a handle

Two discs in a closed oriented surface `F`, smooth and positive on the disc of radius `1/2`, are
the feet of a handle.  The slab `(-2, 0) × F` and the tube `(-2, 2) × B`, `B` the disc of radius
`1/2`, are glued by carrying `(w, v)` with `w < 0` to `(w, d₀ v)` and with `w > 0` to
`(-w, d₁ (flip v))`, where `flip` is a reflection of the plane.  The glued space is an oriented
open 3-manifold.  Maps out of it are given by their two readings.

## Main definitions

* `BordismPresentation.ModularFunctor.HandleSite`: the surface and the two discs.
* `HandleSite.Ambient`, `HandleSite.orientation`: the glued manifold.
* `HandleSite.slabMap`, `HandleSite.tubeMap`: the two pieces.
* `HandleSite.lift`: the map out of the glued manifold with given readings.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module Topology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The feet of a handle: two discs in a closed oriented surface with disjoint images, smooth
and positive on the disc of radius `1/2`. -/
structure HandleSite where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The two discs. -/
  disc : Bool → EuclideanSpace ℝ (Fin 2) → surface.carrier
  /-- They are open embeddings of the plane. -/
  isOpenEmbedding_disc : ∀ c, IsOpenEmbedding (disc c)
  /-- Their images are disjoint. -/
  disjoint_range : Disjoint (range (disc false)) (range (disc true))
  /-- They are smooth on the disc of radius `1/2`. -/
  smooth : ∀ c, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (disc c) v
  /-- They preserve orientation there. -/
  preserves : ∀ c, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
    (Manifold.Orientation.euclidean 2).PreservesAt surface.orientation (disc c) v

/-- The reflection of the plane in its second axis. -/
def flip : (EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    ((Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).trans Complex.orthonormalBasisOneI.repr)

/-- The reflection reverses orientation. -/
theorem preservesAt_neg_flip (v : (EuclideanSpace ℝ (Fin 2))) :
    (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.Orientation.euclidean 2) flip v := by
  let A : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) := flip.toLinearEquiv
  have hA : (A : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))).det = -1 := by
    rw [show (A : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) =
        (Complex.orthonormalBasisOneI.repr.toLinearEquiv :
          ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) ∘ₗ
        ((-LinearMap.id : ℂ →ₗ[ℝ] ℂ) ∘ₗ Complex.conjAe.toLinearMap) ∘ₗ
          (Complex.orthonormalBasisOneI.repr.toLinearEquiv.symm :
            (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℂ) from
      LinearMap.ext fun w => rfl, LinearMap.det_conj, LinearMap.det_comp, Complex.det_conjAe,
      show (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id by simp, LinearMap.det_smul,
      Complex.finrank_real_complex, LinearMap.det_id]
    norm_num
  refine ⟨A, fun u => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (congrArg (fun L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) => L u)
      (flip.toContinuousLinearEquiv.hasFDerivAt (x := v)).fderiv).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans
      ((_root_.Orientation.map_eq_neg_iff_det_neg _ A (by simp)).2 ?_)
    rw [hA]
    norm_num

namespace HandleSite

variable (K : HandleSite)

/-- The model of the slab and of the tube. -/
abbrev Line (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] : Type :=
  Manifold.RealProdOverHalfSpace 2 (ℝ × P)

/-- A product with the line in the model of the slab. -/
def toLine (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
    [IsManifold (𝓡 2) ∞ P] :
    (ℝ × P) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡∂ (2 + 1)⟯ Line P :=
  Manifold.RealProdOverHalfSpace.diffeomorph 2 (ℝ × P) ∞

/-- The slab `(-2, 0) × F`. -/
def slab : TopologicalSpace.Opens (Line K.surface.carrier) :=
  ⟨(toLine K.surface.carrier).symm ⁻¹' {p | p.1 ∈ Ioo (-2 : ℝ) 0},
    (isOpen_Ioo.preimage continuous_fst).preimage (toLine _).symm.continuous⟩

/-- The tube `(-2, 2) × B`. -/
def tube : TopologicalSpace.Opens (Line (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(toLine (EuclideanSpace ℝ (Fin 2))).symm ⁻¹' {p | |p.1| < 2 ∧ ‖p.2‖ < 1 / 2},
    ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).preimage
        (toLine _).symm.continuous⟩

/-- The domain of the slab in the product. -/
def slabDomain : Set (ℝ × K.surface.carrier) :=
  {p | p.1 ∈ Ioo (-2 : ℝ) 0}

/-- The domain of the tube in the product. -/
def tubeDomain : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | |p.1| < 2 ∧ ‖p.2‖ < 1 / 2}

/-- The domain of the slab is open. -/
theorem isOpen_slabDomain : IsOpen K.slabDomain :=
  isOpen_Ioo.preimage continuous_fst

/-- The domain of the tube is open. -/
theorem isOpen_tubeDomain : IsOpen tubeDomain :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

instance : Nonempty K.slab :=
  ⟨⟨toLine _ ((-1 : ℝ), K.disc false 0), by
    show ((toLine K.surface.carrier).symm (toLine _ ((-1 : ℝ), K.disc false 0))).1 ∈ Ioo (-2 : ℝ) 0
    rw [Diffeomorph.symm_apply_apply]
    exact ⟨by norm_num, by norm_num⟩⟩⟩

instance : Nonempty tube :=
  ⟨⟨toLine _ ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin 2)))), by
    show |((toLine (EuclideanSpace ℝ (Fin 2))).symm (toLine _
      ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin 2)))))).1| < 2 ∧
      ‖((toLine (EuclideanSpace ℝ (Fin 2))).symm (toLine _
      ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin 2)))))).2‖ < 1 / 2
    rw [Diffeomorph.symm_apply_apply]
    norm_num⟩⟩

/-- The place in the slab of a point of the tube off the middle. -/
def sideMap (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ × K.surface.carrier :=
  if p.1 < 0 then (p.1, K.disc false p.2) else (-p.1, K.disc true (flip p.2))

/-- The place of a point below the middle. -/
theorem sideMap_of_neg {p : ℝ × (EuclideanSpace ℝ (Fin 2))} (h : p.1 < 0) :
    K.sideMap p = (p.1, K.disc false p.2) := if_pos h

/-- The place of a point above the middle. -/
theorem sideMap_of_pos {p : ℝ × (EuclideanSpace ℝ (Fin 2))} (h : 0 < p.1) :
    K.sideMap p = (-p.1, K.disc true (flip p.2)) := if_neg (not_lt.2 h.le)

/-- The height in the slab is minus the distance from the middle. -/
theorem sideMap_fst (p : ℝ × (EuclideanSpace ℝ (Fin 2))) : (K.sideMap p).1 = -|p.1| := by
  by_cases h : p.1 < 0
  · rw [K.sideMap_of_neg h, abs_of_neg h, neg_neg]
  · rw [sideMap, if_neg h, abs_of_nonneg (not_lt.1 h)]

/-- The side map is injective off the middle. -/
theorem injOn_sideMap : InjOn K.sideMap {p | p.1 ≠ 0} := by
  intro p hp q hq h
  have habs : |p.1| = |q.1| := by
    have := congrArg Prod.fst h
    rwa [sideMap_fst, sideMap_fst, neg_inj] at this
  rcases lt_or_gt_of_ne hp with hp' | hp' <;> rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [K.sideMap_of_neg hp', K.sideMap_of_neg hq'] at h
    exact Prod.ext (Prod.mk.inj h).1 ((K.isOpenEmbedding_disc false).injective (Prod.mk.inj h).2)
  · rw [K.sideMap_of_neg hp', K.sideMap_of_pos hq'] at h
    exact absurd (Prod.mk.inj h).2 fun e =>
      disjoint_left.1 K.disjoint_range ⟨_, rfl⟩ ⟨_, e.symm⟩
  · rw [K.sideMap_of_pos hp', K.sideMap_of_neg hq'] at h
    exact absurd (Prod.mk.inj h).2 fun e =>
      disjoint_left.1 K.disjoint_range ⟨_, rfl⟩ ⟨_, e⟩
  · rw [K.sideMap_of_pos hp', K.sideMap_of_pos hq'] at h
    exact Prod.ext (neg_inj.1 (Prod.mk.inj h).1)
      (flip.injective ((K.isOpenEmbedding_disc true).injective (Prod.mk.inj h).2))

/-- Off the middle and over the disc the side map is an orientation-preserving local
diffeomorphism. -/
theorem sideMap_regular {p : ℝ × (EuclideanSpace ℝ (Fin 2))} (hp : p.1 ≠ 0) (hp' : ‖p.2‖ < 1 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ K.sideMap p ∧
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
        (Manifold.lineOrientation.prod K.surface.orientation) K.sideMap p := by
  rcases lt_or_gt_of_ne hp with h | h
  · have hv : p.2 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) (1 / 2) := by simpa using hp'
    have he : K.sideMap =ᶠ[𝓝 p] Prod.map id (K.disc false) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
      exact K.sideMap_of_neg hq
    have hd := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
      (K.smooth false p.2 hv)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd he.symm,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm⟩
    exact (Manifold.Orientation.preservesAt_id _ p.1).prodMap (K.preserves false p.2 hv)
      mdifferentiableAt_id ((K.smooth false p.2 hv).mdifferentiableAt (by simp))
  · have hv : flip p.2 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) (1 / 2) := by simpa using hp'
    have he : K.sideMap =ᶠ[𝓝 p] Prod.map (fun w : ℝ => -w) (K.disc true ∘ flip) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with q hq
      exact K.sideMap_of_pos hq
    have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ => -w) p.1 :=
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1
    have hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.disc true ∘ flip) p.2 :=
      IsLocalDiffeomorphAt.comp (𝓡 2) K.surface.carrier
        (flip.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.2) (K.smooth true _ hv)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hn.prodMap hf) he.symm,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm⟩
    have h₁ : Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation)
        (fun w : ℝ => -w) p.1 :=
      Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_id _).neg
        (by norm_num) _
    have h₂ : (Manifold.Orientation.euclidean 2).PreservesAt (-K.surface.orientation)
        (K.disc true ∘ flip) p.2 :=
      (K.preserves true _ hv).neg.comp (preservesAt_neg_flip p.2)
        ((K.smooth true _ hv).mdifferentiableAt (by simp))
        (flip.toContinuousLinearEquiv.toDiffeomorph.mdifferentiable (by simp) p.2)
    have := h₁.prodMap h₂ (hn.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rwa [Manifold.Orientation.neg_prod, Manifold.Orientation.prod_neg, Manifold.Orientation.neg_neg]
      at this

/-- The product of a slab point. -/
private def slabVal (q : K.slab) : ℝ × K.surface.carrier :=
  (toLine K.surface.carrier).symm (q : Line K.surface.carrier)

/-- The product of a tube point. -/
private def tubeVal (q : tube) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (toLine _).symm (q : Line (EuclideanSpace ℝ (Fin 2)))

private theorem injective_slabVal : Injective K.slabVal :=
  (toLine K.surface.carrier).symm.injective.comp Subtype.val_injective

private theorem injective_tubeVal : Injective tubeVal :=
  (toLine (EuclideanSpace ℝ (Fin 2))).symm.injective.comp Subtype.val_injective

open Classical in
/-- A point of the product as a point of the slab. -/
private def slabPoint (p : ℝ × K.surface.carrier) : K.slab :=
  if h : toLine _ p ∈ K.slab then ⟨_, h⟩ else Classical.arbitrary _

open Classical in
/-- A point of the product as a point of the tube. -/
private def tubePoint (p : ℝ × EuclideanSpace ℝ (Fin 2)) : tube :=
  if h : toLine _ p ∈ tube then ⟨_, h⟩ else Classical.arbitrary _

private theorem slabVal_slabPoint {p : ℝ × K.surface.carrier} (h : p ∈ K.slabDomain) :
    K.slabVal (K.slabPoint p) = p := by
  have h' : toLine _ p ∈ K.slab := by
    show (toLine _).symm (toLine _ p) ∈ K.slabDomain
    rwa [Diffeomorph.symm_apply_apply]
  simp [slabVal, slabPoint, dif_pos h']

private theorem tubeVal_tubePoint {p : ℝ × (EuclideanSpace ℝ (Fin 2))} (h : p ∈ tubeDomain) :
    tubeVal (tubePoint p) = p := by
  have h' : toLine _ p ∈ tube := by
    show (toLine _).symm (toLine _ p) ∈ tubeDomain
    rwa [Diffeomorph.symm_apply_apply]
  simp [tubeVal, tubePoint, dif_pos h']

private theorem slabPoint_slabVal (q : K.slab) : K.slabPoint (K.slabVal q) = q :=
  K.injective_slabVal (K.slabVal_slabPoint q.2)

private theorem tubePoint_tubeVal (q : tube) : tubePoint (tubeVal q) = q :=
  injective_tubeVal (tubeVal_tubePoint q.2)

private theorem isLocalDiffeomorphAt_slabVal (q : K.slab) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ K.slabVal q :=
  IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) _ (Manifold.isLocalDiffeomorph_subtype_val _ q)
    ((toLine K.surface.carrier).symm.isLocalDiffeomorph _)

private theorem isLocalDiffeomorphAt_tubeVal (q : tube) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ tubeVal q :=
  IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) _ (Manifold.isLocalDiffeomorph_subtype_val _ q)
    ((toLine (EuclideanSpace ℝ (Fin 2))).symm.isLocalDiffeomorph _)

/-- The orientation of the slab. -/
private def slabOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) K.slab :=
  (Manifold.RealProdOverHalfSpace.orientation 2
    (Manifold.lineOrientation.prod K.surface.orientation)).restrictOpens K.slab

/-- The orientation of the tube. -/
private def tubeOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) tube :=
  (Manifold.RealProdOverHalfSpace.orientation 2
    (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2))).restrictOpens tube

private theorem preservesAt_slabVal (q : K.slab) :
    K.slabOrientation.PreservesAt (Manifold.lineOrientation.prod K.surface.orientation)
      K.slabVal q :=
  Manifold.Orientation.PreservesAt.comp (g := (toLine _).symm)
    (f := (Subtype.val : K.slab → Line K.surface.carrier))
    (Manifold.ModelChange.preserves_equiv_symm (Manifold.contMDiffOn_realProdHalfSpace 2 1)
      (Manifold.contMDiffOn_realProdHalfSpace_symm 2 1) _ _)
    (Manifold.Orientation.restrictOpens_preserves _ _ q)
    ((toLine K.surface.carrier).symm.mdifferentiable (by simp) _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

private theorem preservesAt_tubeVal (q : tube) :
    tubeOrientation.PreservesAt
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)) tubeVal q :=
  Manifold.Orientation.PreservesAt.comp (g := (toLine _).symm)
    (f := (Subtype.val : tube → Line (EuclideanSpace ℝ (Fin 2))))
    (Manifold.ModelChange.preserves_equiv_symm (Manifold.contMDiffOn_realProdHalfSpace 2 1)
      (Manifold.contMDiffOn_realProdHalfSpace_symm 2 1) _ _)
    (Manifold.Orientation.restrictOpens_preserves _ _ q)
    ((toLine (EuclideanSpace ℝ (Fin 2))).symm.mdifferentiable (by simp) _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-- The part of the tube that is glued to the slab. -/
private def seam : TopologicalSpace.Opens tube :=
  ⟨tubeVal ⁻¹' {p | p.1 ≠ 0},
    (isOpen_ne.preimage continuous_fst).preimage
      ((toLine (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp continuous_subtype_val)⟩

/-- The gluing map. -/
private def side (q : tube) : K.slab :=
  K.slabPoint (K.sideMap (tubeVal q))

private theorem sideMap_mem {p : ℝ × (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ tubeDomain) (hp' : p.1 ≠ 0) :
    K.sideMap p ∈ K.slabDomain := by
  show (K.sideMap p).1 ∈ Ioo (-2 : ℝ) 0
  rw [sideMap_fst]
  exact ⟨by linarith [hp.1], neg_neg_of_pos (abs_pos.2 hp')⟩

private theorem slabVal_side {q : tube} (hq : q ∈ seam) :
    K.slabVal (K.side q) = K.sideMap (tubeVal q) :=
  K.slabVal_slabPoint (K.sideMap_mem q.2 hq)

private theorem side_regular {q : tube} (hq : q ∈ seam) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.side q ∧
      tubeOrientation.PreservesAt K.slabOrientation K.side q := by
  have he : K.slabVal ∘ K.side =ᶠ[𝓝 q] K.sideMap ∘ tubeVal := by
    filter_upwards [seam.isOpen.mem_nhds hq] with z hz
    exact K.slabVal_side hz
  obtain ⟨hd, ho⟩ := K.sideMap_regular hq q.2.2
  have hcomp : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (K.slabVal ∘ K.side) q :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) _ (isLocalDiffeomorphAt_tubeVal q) hd) he.symm
  have hval : IsOpenEmbedding K.slabVal :=
    (toLine K.surface.carrier).symm.toHomeomorph.isOpenEmbedding.comp
      K.slab.isOpen.isOpenEmbedding_subtypeVal
  have hcont : ContinuousAt K.side q :=
    hval.isEmbedding.isInducing.continuousAt_iff.2 hcomp.contMDiffAt.continuousAt
  have hside : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.side q :=
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (K.isLocalDiffeomorphAt_slabVal _) hcomp
      hcont
  refine ⟨hside, Manifold.Orientation.PreservesAt.of_comp_left (K.preservesAt_slabVal _) ?_
    ((K.isLocalDiffeomorphAt_slabVal _).mdifferentiableAt (by simp))
    (hside.mdifferentiableAt (by simp))⟩
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm
  exact ho.comp (preservesAt_tubeVal q) (hd.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_tubeVal q).mdifferentiableAt (by simp))

private theorem injOn_side : InjOn K.side seam := fun p hp q hq h => by
  have h' := congrArg K.slabVal h
  rw [K.slabVal_side hp, K.slabVal_side hq] at h'
  exact injective_tubeVal (K.injOn_sideMap hp hq h')

private theorem exists_gluing : ∃ D : Manifold.OpenGluing tube K.slab,
    D.U = seam ∧ (D.V : Set K.slab) = K.side '' seam ∧ D.σ = K.side ∧
      D.IsSmooth (𝓡∂ (2 + 1)) ∞ :=
  Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt seam K.side K.injOn_side
    fun _ hq => (K.side_regular hq).1

/-- The gluing of the tube to the slab. -/
def gluing : Manifold.OpenGluing tube K.slab :=
  K.exists_gluing.choose

private theorem gluing_U : K.gluing.U = seam :=
  K.exists_gluing.choose_spec.1

private theorem gluing_σ : K.gluing.σ = K.side :=
  K.exists_gluing.choose_spec.2.2.1

/-- The gluing is smooth. -/
theorem isSmooth_gluing : K.gluing.IsSmooth (𝓡∂ (2 + 1)) ∞ :=
  K.exists_gluing.choose_spec.2.2.2

/-- The ambient manifold of the handle. -/
abbrev Ambient : Type :=
  K.gluing.Space

instance : IsManifold (𝓡∂ (2 + 1)) ∞ K.Ambient :=
  Manifold.OpenGluing.isManifold K.isSmooth_gluing

instance : IsManifold (𝓡∂ (2 + 1)) 1 K.Ambient :=
  IsManifold.of_le (n := ∞) (by simp)

instance : BoundarylessManifold (𝓡∂ (2 + 1)) K.Ambient :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
    rw [Manifold.OpenGluing.boundary_eq K.isSmooth_gluing (by simp),
      ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp)

instance : T2Space K.Ambient :=
  K.gluing.t2Space fun x y hx hy => by
    rw [gluing_U] at hx
    have hx0 : (tubeVal x).1 = 0 := not_not.1 hx
    obtain ⟨hy1, hy2⟩ : (K.slabVal y).1 ∈ Ioo (-2 : ℝ) 0 := y.2
    have hc : Continuous fun q : tube => |(tubeVal q).1| :=
      continuous_abs.comp (continuous_fst.comp
        ((toLine (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp continuous_subtype_val))
    have hc' : Continuous fun q : K.slab => (K.slabVal q).1 :=
      continuous_fst.comp ((toLine K.surface.carrier).symm.continuous.comp continuous_subtype_val)
    refine ⟨{q | |(tubeVal q).1| < -(K.slabVal y).1 / 2},
      {q | (K.slabVal q).1 < (K.slabVal y).1 / 2}, isOpen_lt hc continuous_const,
      isOpen_lt hc' continuous_const, by simp [hx0]; linarith,
      show (K.slabVal y).1 < (K.slabVal y).1 / 2 by linarith, fun q hq hqU hB => ?_⟩
    rw [gluing_U] at hqU
    rw [gluing_σ] at hB
    have h1 : (K.slabVal (K.side q)).1 < (K.slabVal y).1 / 2 := hB
    rw [K.slabVal_side hqU, sideMap_fst] at h1
    have h2 : |(tubeVal q).1| < -(K.slabVal y).1 / 2 := hq
    linarith

private theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡∂ (2 + 1)) K.Ambient,
    tubeOrientation.Preserves o K.gluing.inl ∧ K.slabOrientation.Preserves o K.gluing.inr :=
  Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => (K.isSmooth_gluing.1 x hx).of_le (by simp),
      fun y hy => (K.isSmooth_gluing.2 y hy).of_le (by simp)⟩ _ _ fun x hx => by
        rw [gluing_U] at hx
        rw [gluing_σ]
        exact (K.side_regular hx).2

/-- The orientation of the ambient manifold. -/
def orientation : Manifold.Orientation (𝓡∂ (2 + 1)) K.Ambient :=
  K.exists_orientation.choose

/-- The slab in the ambient manifold. -/
def slabMap (p : ℝ × K.surface.carrier) : K.Ambient :=
  K.gluing.inr (K.slabPoint p)

/-- The tube in the ambient manifold. -/
def tubeMap (p : ℝ × EuclideanSpace ℝ (Fin 2)) : K.Ambient :=
  K.gluing.inl (tubePoint p)

/-- Off the middle a tube point is a slab point. -/
theorem tubeMap_eq_slabMap {p : ℝ × (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ tubeDomain) (hp' : p.1 ≠ 0) :
    K.tubeMap p = K.slabMap (K.sideMap p) := by
  have hs : tubePoint p ∈ seam := by
    show (tubeVal (tubePoint p)).1 ≠ 0
    rwa [tubeVal_tubePoint hp]
  rw [tubeMap, slabMap, ← K.gluing.inr_σ (by rw [gluing_U]; exact hs), gluing_σ, side,
    tubeVal_tubePoint hp]

/-- The slab is injective. -/
theorem injOn_slabMap : InjOn K.slabMap K.slabDomain := fun p hp q hq h => by
  have h' := congrArg K.slabVal (K.gluing.inr_injective h)
  rwa [K.slabVal_slabPoint hp, K.slabVal_slabPoint hq] at h'

/-- The tube is injective. -/
theorem injOn_tubeMap : InjOn K.tubeMap tubeDomain := fun p hp q hq h => by
  have h' := congrArg tubeVal (K.gluing.inl_injective h)
  rwa [tubeVal_tubePoint hp, tubeVal_tubePoint hq] at h'

/-- The slab and the tube cover the ambient manifold. -/
theorem exists_eq (x : K.Ambient) :
    (∃ p ∈ K.slabDomain, K.slabMap p = x) ∨ ∃ p ∈ tubeDomain, K.tubeMap p = x := by
  obtain ⟨q | q, rfl⟩ := K.gluing.surjective_proj x
  · exact Or.inr ⟨tubeVal q, q.2, congrArg K.gluing.inl (tubePoint_tubeVal q)⟩
  · exact Or.inl ⟨K.slabVal q, q.2, congrArg K.gluing.inr (K.slabPoint_slabVal q)⟩

/-- The slab is an orientation-preserving local diffeomorphism. -/
theorem slabMap_regular {p : ℝ × K.surface.carrier} (hp : p ∈ K.slabDomain) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.slabMap p ∧
      (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt K.orientation
        K.slabMap p := by
  have hv := K.slabVal_slabPoint hp
  have hd := K.isLocalDiffeomorphAt_slabVal (K.slabPoint p)
  have hi : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.gluing.inr (K.slabPoint p) :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inr K.isSmooth_gluing _
  have he : K.slabMap ∘ K.slabVal = K.gluing.inr :=
    funext fun q => congrArg K.gluing.inr (K.slabPoint_slabVal q)
  have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.slabMap
      (K.slabVal (K.slabPoint p)) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hd (he.symm ▸ hi)
  refine ⟨hv ▸ hm, hv ▸ Manifold.Orientation.PreservesAt.of_comp_right
    (K.preservesAt_slabVal _) (ψ := K.slabMap) (o'' := K.orientation) ?_
    (hm.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  rw [he]
  exact K.exists_orientation.choose_spec.2 _

/-- The tube is an orientation-preserving local diffeomorphism. -/
theorem tubeMap_regular {p : ℝ × (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ tubeDomain) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.tubeMap p ∧
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt K.orientation
        K.tubeMap p := by
  have hv := tubeVal_tubePoint hp
  have hd := isLocalDiffeomorphAt_tubeVal (tubePoint p)
  have hi : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.gluing.inl (tubePoint p) :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl K.isSmooth_gluing _
  have he : K.tubeMap ∘ tubeVal = K.gluing.inl :=
    funext fun q => congrArg K.gluing.inl (tubePoint_tubeVal q)
  have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.tubeMap
      (tubeVal (tubePoint p)) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hd (he.symm ▸ hi)
  refine ⟨hv ▸ hm, hv ▸ Manifold.Orientation.PreservesAt.of_comp_right
    (preservesAt_tubeVal _) (ψ := K.tubeMap) (o'' := K.orientation) ?_
    (hm.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  rw [he]
  exact K.exists_orientation.choose_spec.1 _

variable {Z : Type}

/-- The map out of the ambient manifold with the readings `f` in the tube and `g` in the slab. -/
def lift (f : ℝ × EuclideanSpace ℝ (Fin 2) → Z) (g : ℝ × K.surface.carrier → Z) :
    K.Ambient → Z :=
  K.gluing.desc (f ∘ tubeVal) (g ∘ K.slabVal)

/-- Readings that agree where the tube is glued. -/
def Agree (f : ℝ × EuclideanSpace ℝ (Fin 2) → Z) (g : ℝ × K.surface.carrier → Z) : Prop :=
  ∀ p ∈ tubeDomain, p.1 ≠ 0 → f p = g (K.sideMap p)

/-- The reading of the lifted map in the tube. -/
theorem lift_tubeMap {f : ℝ × (EuclideanSpace ℝ (Fin 2)) → Z}
    {g : ℝ × K.surface.carrier → Z}
    {p : ℝ × (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ tubeDomain) : K.lift f g (K.tubeMap p) = f p := by
  rw [lift, tubeMap, Manifold.OpenGluing.desc_inl, Function.comp_apply, tubeVal_tubePoint hp]

/-- The reading of the lifted map in the slab. -/
theorem lift_slabMap {f : ℝ × (EuclideanSpace ℝ (Fin 2)) → Z} {g : ℝ × K.surface.carrier → Z}
    (h : K.Agree f g)
    {p : ℝ × K.surface.carrier} (hp : p ∈ K.slabDomain) : K.lift f g (K.slabMap p) = g p := by
  rw [lift, slabMap, K.gluing.desc_inr fun x hx => ?_, Function.comp_apply,
    K.slabVal_slabPoint hp]
  rw [gluing_U] at hx
  simp only [Function.comp_apply, gluing_σ, K.slabVal_side hx]
  exact h _ x.2 hx

/-- A lifted map with smooth readings is smooth. -/
theorem contMDiff_lift {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
    {f : ℝ × (EuclideanSpace ℝ (Fin 2)) → Z} {g : ℝ × K.surface.carrier → Z} (h : K.Agree f g)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) J ∞ f tubeDomain)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) J ∞ g K.slabDomain) :
    ContMDiff (𝓡∂ (2 + 1)) J ∞ (K.lift f g) := by
  intro x
  rcases K.exists_eq x with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · refine (K.slabMap_regular hp).1.contMDiffAt_comp_iff.1 ?_
    refine (hg.contMDiffAt (K.isOpen_slabDomain.mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [K.isOpen_slabDomain.mem_nhds hp] with q hq
    exact K.lift_slabMap h hq
  · refine (K.tubeMap_regular hp).1.contMDiffAt_comp_iff.1 ?_
    refine (hf.contMDiffAt (isOpen_tubeDomain.mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with q hq
    exact K.lift_tubeMap hq

end HandleSite

end BordismPresentation.ModularFunctor

end
