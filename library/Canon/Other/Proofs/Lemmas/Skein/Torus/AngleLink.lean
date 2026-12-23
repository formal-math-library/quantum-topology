import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Lemmas.Skein.Stacking
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Links in the thickened torus in angle coordinates

A framed link in the thickened torus with vertical framing is given by real angle coordinates and
a height along each component. Smooth families of such coordinates give isotopies.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- The covering of the thickened torus by the thickened plane. -/
def angleCover : (ℝ × ℝ) × openUnitInterval → Torus × openUnitInterval := Prod.map (angleMap 1) id

lemma angleMap_one_eq_iff {v w : ℝ × ℝ} :
    angleMap 1 v = angleMap 1 w ↔
      (∃ m : ℤ, v.1 = w.1 + m * (2 * π)) ∧ ∃ n : ℤ, v.2 = w.2 + n * (2 * π) := by
  simp [angleMap, Prod.ext_iff, Circle.exp_eq_exp]

lemma angleMap_one_add (v : ℝ × ℝ) (m n : ℤ) :
    angleMap 1 (v + (m * (2 * π), n * (2 * π))) = angleMap 1 v :=
  angleMap_one_eq_iff.2 ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩

lemma isOrientationPreserving_angleMap :
    IsOrientationPreserving planeManifoldOrientation orientation (angleMap 1) := fun y => by
  rw [differential_angleMap_eq]
  exact preservesOrientation_push (LinearEquiv.ofBijective
    (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap (angleMap 1 y)) 0).toLinearMap
    (differential_angleMap_bijective _)) planeOrientation

lemma contMDiff_angleCover :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ angleCover :=
  (contMDiff_angleMap 1).prodMap contMDiff_id

lemma isOrientationPreserving_angleCover :
    IsOrientationPreserving (thickeningOrientation planeManifoldOrientation)
      (thickeningOrientation orientation) angleCover :=
  isOrientationPreserving_angleMap.prodMap (isOrientationPreserving_id heightOrientation)
    ((contMDiff_angleMap 1).mdifferentiable (by simp)) mdifferentiable_id

/-- A real number as a height, with the middle height outside `(0, 1)`. -/
def toHeight (z : ℝ) : openUnitInterval :=
  if h : z ∈ Ioo (0 : ℝ) 1 then ⟨z, h⟩ else middleHeight

lemma coe_toHeight {z : ℝ} (h : z ∈ Ioo (0 : ℝ) 1) : (toHeight z : ℝ) = z := by
  rw [toHeight, dif_pos h]

lemma toHeight_coe (z : openUnitInterval) : toHeight z = z :=
  Subtype.ext (coe_toHeight z.2)

/-- The point of angle coordinates `v` and height `z`, framed by the vertical vector `c`. -/
def framedPoint (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
    (⟨angleMap 1 v, 0⟩, ⟨toHeight z, c⟩)

lemma framedPoint_proj (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    (framedPoint c v z).proj = (angleMap 1 v, toHeight z) := rfl

lemma proj_framedPoint_eq_iff {c c' : ℝ} {v w : ℝ × ℝ} {z z' : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    (framedPoint c v z).proj = (framedPoint c' w z').proj ↔
      angleMap 1 v = angleMap 1 w ∧ z = z' := by
  rw [framedPoint_proj, framedPoint_proj, Prod.ext_iff, Subtype.ext_iff, coe_toHeight hz,
    coe_toHeight hz']

lemma framedPoint_congr {c : ℝ} {v w : ℝ × ℝ} {z : ℝ} (h : angleMap 1 v = angleMap 1 w) :
    framedPoint c v z = framedPoint c w z :=
  congrArg (fun x : Torus =>
      (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
    (⟨x, 0⟩, ⟨toHeight z, c⟩)) h

/-- Coordinates of the components of a link in the thickened torus: closed up to the periods of
the angles, jointly injective modulo their period, with horizontal velocities nowhere zero. -/
structure IsAngleLink {n : ℕ} (V : Fin n → ℝ → ℝ × ℝ) (Z : Fin n → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (V i)
  smooth_height : ∀ i, ContDiff ℝ ∞ (Z i)
  height_mem : ∀ i t, Z i t ∈ Ioo (0 : ℝ) 1
  periodic : ∀ i t, angleMap 1 (V i (t + 1)) = angleMap 1 (V i t)
  periodic_height : ∀ i t, Z i (t + 1) = Z i t
  injective : ∀ i j s t, angleMap 1 (V i s) = angleMap 1 (V j t) → Z i s = Z j t →
    i = j ∧ ∃ k : ℤ, t = s + k
  immersion : ∀ i t, deriv (V i) t ≠ 0

lemma contMDiff_framedPoint {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {c : N → ℝ} {v : N → ℝ × ℝ} {z : N → ℝ} (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hv : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ v) (hz : ContMDiff J 𝓘(ℝ) ∞ z)
    (hmem : ∀ p, z p ∈ Ioo (0 : ℝ) 1) :
    ContMDiff J (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)).tangent ∞ fun p => framedPoint (c p) (v p) (z p) :=
        by
  have hh : ContMDiff J 𝓘(ℝ) ∞ fun p => toHeight (z p) := by
    rw [contMDiff_iff_val, show (fun p => (toHeight (z p) : ℝ)) = z from
      funext fun p => coe_toHeight (hmem p)]
    exact hz
  refine contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace ((𝓡 1).prod (𝓡 1)) : Torus → Type _)).comp
      ((contMDiff_angleMap 1).comp hv)).prodMk fun p => ?_)
  refine (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ))).2 ⟨hh p, ?_⟩
  convert hc p using 1
  funext q
  have h1 : deriv (chartAt ℝ (toHeight (z p)) ∘ (chartAt ℝ (toHeight (z q))).symm)
      (toHeight (z q) : ℝ) = 1 := by
    have he : (fun y => ((chartAt ℝ (toHeight (z q))).symm y : ℝ)) =ᶠ[𝓝 (toHeight (z q) : ℝ)]
        id := by
      simpa [Function.comp_def, chartAt_self_eq] using
        (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) openUnitInterval
          (x := toHeight (z q))).symm
    exact (Filter.EventuallyEq.deriv_eq he).trans (by simp)
  simp [TangentBundle.trivializationAt_apply]
  exact (congrArg (c q * ·) h1).trans (mul_one _)

lemma IsAngleLink.isFramedLinkBand {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) {c : ℝ} (hc : c ≠ 0) :
    IsFramedLinkBand fun i t => framedPoint c (V i t) (Z i t) := by
  refine ⟨fun i => contMDiff_framedPoint contMDiff_const (h.smooth i).contMDiff
    (h.smooth_height i).contMDiff (h.height_mem i), fun i t => ?_, fun i j s t hst => ?_,
    fun i t => ?_⟩
  · show framedPoint c (V i (t + 1)) (Z i (t + 1)) = _
    rw [h.periodic_height, framedPoint_congr (h.periodic i t)]
  · obtain ⟨hv, hz⟩ := (proj_framedPoint_eq_iff (h.height_mem i s) (h.height_mem j t)).1 hst
    exact h.injective i j s t hv hz
  · have hV : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (V i) t :=
      ((h.smooth i).differentiable (by simp) t).mdifferentiableAt
    have hH : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ fun u => toHeight (Z i u) := by
      rw [contMDiff_iff_val, show (fun u => (toHeight (Z i u) : ℝ)) = Z i from
        funext fun u => coe_toHeight (h.height_mem i u)]
      exact (h.smooth_height i).contMDiff
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t) :=
      (contMDiff_angleMap 1).mdifferentiableAt (by simp)
    set W : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun u => toHeight (Z i u)) t (1 : ℝ)
    have hv : curveVelocity (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        (fun u => (framedPoint c (V i u) (Z i u)).proj) t =
        (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t) (deriv (V i) t), W) := by
      show mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        (fun u => ((angleMap 1 ∘ V i) u, toHeight (Z i u))) t (1 : ℝ) = _
      rw [mfderiv_prodMk (hA.comp t hV) (hH.mdifferentiableAt (by simp)), mfderiv_comp t hA hV,
        mfderiv_eq_fderiv]
      refine Prod.ext ?_ rfl
      exact congrArg (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t))
        (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := V i) (x := t))
    rw [hv]
    show LinearIndependent ℝ (M := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
      ![(differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t) (deriv (V i) t), W),
          (0, c)]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
    have hne : differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t) (deriv (V i) t) ≠ 0
        := by
      rw [differential_angleMap_eq]
      exact fun h0 => h.immersion i t
        ((differential_angleMap_bijective _).injective (h0.trans (map_zero _).symm))
    obtain rfl := (smul_eq_zero.1 h1).resolve_right hne
    exact ⟨rfl, by simpa [hc] using h2⟩

/-- The link with the given angle coordinates and heights, framed by the vertical vector `c`. -/
def angleLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} (c : ℝ) (hc : c ≠ 0)
    (h : IsAngleLink V Z) : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  ⟨n, fun i t => framedPoint c (V i t) (Z i t), h.isFramedLinkBand hc⟩

lemma support_angleLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : IsAngleLink V Z) :
    (angleLink c hc h).support = ⋃ i, range fun t => framedPoint c (V i t) (Z i t) := rfl

/-- A smooth family of coordinates, valid for parameters in `[0, 1]`, gives an isotopy. -/
lemma isIsotopic_angleLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    {V' : Fin n → ℝ → ℝ × ℝ} {Z' : Fin n → ℝ → ℝ} {c c' : ℝ} {hc : c ≠ 0} {hc' : c' ≠ 0}
    {h : IsAngleLink V Z} {h' : IsAngleLink V' Z'}
    (C : ℝ → ℝ) (W : Fin n → ℝ × ℝ → ℝ × ℝ) (Y : Fin n → ℝ × ℝ → ℝ)
    (hC : ContDiff ℝ ∞ C) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hC0 : ∀ u ∈ Icc (0 : ℝ) 1, C u ≠ 0)
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsAngleLink (fun i t => W i (u, t)) fun i t => Y i (u, t))
    (start : C 0 = c ∧ ∀ i t, angleMap 1 (W i (0, t)) = angleMap 1 (V i t) ∧ Y i (0, t) = Z i t)
    (finish : C 1 = c' ∧
      ∀ i t, angleMap 1 (W i (1, t)) = angleMap 1 (V' i t) ∧ Y i (1, t) = Z' i t) :
    (angleLink c hc h).IsIsotopic (angleLink c' hc' h') := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)).tangent ∞
      fun p : ℝ × ℝ => framedPoint (C (a p.1)) (W i (a p.1, p.2)) (Y i (a p.1, p.2)) := fun i => by
    have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contMDiff_framedPoint (hC.comp ha').contMDiff
      ((hW i).comp (ha'.prodMk contDiff_snd)).contMDiff
      ((hY i).comp (ha'.prodMk contDiff_snd)).contMDiff
      fun p => (hlink _ (ha p.1)).height_mem i p.2
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, _, hs,
    fun s => (hlink _ (ha s)).isFramedLinkBand (hC0 _ (ha s)), fun i t => ?_, fun i t => ?_⟩
  · show framedPoint _ _ _ = framedPoint c (V i t) (Z i t)
    simp only [a, Real.smoothTransition.zero, start.1, (start.2 i t).2]
    exact framedPoint_congr (start.2 i t).1
  · show framedPoint _ _ _ = framedPoint c' (V' i t) (Z' i t)
    simp only [a, Real.smoothTransition.one, finish.1, (finish.2 i t).2]
    exact framedPoint_congr (finish.2 i t).1

lemma differential_height (t : openUnitInterval) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) t = ContinuousLinearMap.id ℝ ℝ := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : (fun y => ((chartAt ℝ t).symm y : ℝ)) =ᶠ[𝓝 (t : ℝ)] id := by
    simpa [Function.comp_def, chartAt_self_eq] using
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) openUnitInterval
        (x := t)).symm
  refine ((hasFDerivAt_id (t : ℝ)).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h

lemma mfderiv_subinterval (J : Subinterval) (t : openUnitInterval) (c : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) J.toFun t c = (J.hi - J.lo) * c := by
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) J.toFun t :=
    (Subinterval.isLocalDiffeomorph_toFun J).contMDiff.mdifferentiableAt (by simp)
  have hv : ∀ u : openUnitInterval,
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) u := fun u =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have haff : HasFDerivAt (fun x : ℝ => J.lo + (J.hi - J.lo) * x)
      ((J.hi - J.lo) • ContinuousLinearMap.id ℝ ℝ) (t : ℝ) :=
    (((hasFDerivAt_id (t : ℝ)).const_mul (J.hi - J.lo))).const_add J.lo
  have h1 := mfderiv_comp t (hv (J.toFun t)) hd
  have h2 := mfderiv_comp (g := fun x : ℝ => J.lo + (J.hi - J.lo) * x) t
    haff.differentiableAt.mdifferentiableAt (hv t)
  rw [show (fun x : ℝ => J.lo + (J.hi - J.lo) * x) ∘ (Subtype.val : openUnitInterval → ℝ) =
    Subtype.val ∘ J.toFun from rfl, h1, differential_height, differential_height,
    mfderiv_eq_fderiv, haff.fderiv] at h2
  exact (DFunLike.congr_fun h2 c).trans rfl

lemma tangentMap_vmap_framedPoint (J : Subinterval) (c : ℝ) (v : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (J.vmap Torus)
        (framedPoint c v z) =
      framedPoint ((J.hi - J.lo) * c) v (J.lo + (J.hi - J.lo) * z) := by
  have hh : J.toFun (toHeight z) = toHeight (J.lo + (J.hi - J.lo) * z) := by
    rw [← toHeight_coe (J.toFun _)]
    simp [Subinterval.toFun, coe_toHeight hz]
  have hd : mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (J.vmap Torus)
      (angleMap 1 v, toHeight z) = ((ContinuousLinearMap.id ℝ _).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) J.toFun (toHeight z))) := by
    have h1 : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (id : Torus → Torus) (angleMap 1 v)
        (ContinuousLinearMap.id ℝ _) := hasMFDerivAt_id _
    have h2 := ((Subinterval.isLocalDiffeomorph_toFun J).contMDiff.mdifferentiableAt
      (by simp) (x := toHeight z)).hasMFDerivAt
    refine Eq.trans ?_ (congrArg (fun D => ContinuousLinearMap.prodMap D
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) J.toFun (toHeight z))) h1.mfderiv)
    exact (h1.mdifferentiableAt.hasMFDerivAt.prodMap (p := (angleMap 1 v, toHeight z)) h2).mfderiv
  have hv : mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (J.vmap Torus)
      (angleMap 1 v, toHeight z) ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), c) =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (J.hi - J.lo) * c) := by
    rw [hd]
    exact Prod.ext rfl (mfderiv_subinterval J _ c)
  refine Bundle.TotalSpace.ext (Prod.ext rfl ?_) (heq_of_eq hv)
  exact hh

lemma iUnion_fin_one {α : Type*} (f : Fin 1 → Set α) : (⋃ i, f i) = f 0 := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_one]

/-- Stacking two one-component links. -/
lemma support_stack_angleLink {V W : Fin 1 → ℝ → ℝ × ℝ} {Z Y : Fin 1 → ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hV : IsAngleLink V Z) (hW : IsAngleLink W Y) :
    ((angleLink c hc hV).stack (angleLink c hc hW)).support =
      range (fun t => framedPoint (c / 2) (V 0 t) ((1 + Z 0 t) / 2)) ∪
        range fun t => framedPoint (c / 2) (W 0 t) (Y 0 t / 2) := by
  rw [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
    support_angleLink, support_angleLink, iUnion_fin_one, iUnion_fin_one, ← range_comp,
      ← range_comp]
  congr 2
  · funext t
    rw [Function.comp_apply, raise_eq_vmap, tangentMap_vmap_framedPoint _ _ _ (hV.height_mem 0 t)]
    simp only [upperHalf]
    ring_nf
  · funext t
    rw [Function.comp_apply, lower_eq_vmap, tangentMap_vmap_framedPoint _ _ _ (hW.height_mem 0 t)]
    simp only [lowerHalf]
    ring_nf

lemma isAngleLink_line {p q : ℤ} (h : IsCoprime p q) (v : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    IsAngleLink (n := 1) (fun _ t => v + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ)) fun _ _ => z := by
  refine ⟨fun _ => contDiff_const.add (contDiff_id.smul contDiff_const), fun _ => contDiff_const,
    fun _ _ => hz, fun _ t => ?_, fun _ _ => rfl, fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ t => ?_⟩
  · rw [← angleMap_one_add (v + t • _) p q]
    congr 1
    simp [Prod.ext_iff]; constructor <;> ring
  · refine line_injective_mod (angleMap 1 v) h s t ?_
    simpa [angleMap, line, Circle.exp_add, mul_assoc, mul_comm, mul_left_comm] using hst
  · have hd : HasDerivAt (fun u : ℝ => v + u • ((2 * π * p, 2 * π * q) : ℝ × ℝ))
        ((2 * π * p, 2 * π * q) : ℝ × ℝ) t :=
      (((hasDerivAt_id t).smul_const _).const_add v).congr_deriv (one_smul ℝ _)
    rw [hd.deriv]
    intro h0
    have : p = 0 ∧ q = 0 := by simpa [Prod.ext_iff, pi_ne_zero] using h0
    exact not_isCoprime_zero_zero (this.1 ▸ this.2 ▸ h)

/-- The flat lift of the curve of slope `(p, q)` through the point of angles `v`, in angle
coordinates. -/
lemma flatLift_curve_angleMap {p q : ℤ} (h : IsCoprime p q) (v : ℝ × ℝ) :
    (curve (angleMap 1 v) p q h).flatLift = angleLink 1 one_ne_zero
      (isAngleLink_line h v (z := 1 / 2) (by norm_num)) := by
  have hb : ∀ t, (curve (angleMap 1 v) p q h).flatBand t =
      framedPoint 1 (v + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ)) (1 / 2) := fun t => by
    have h1 : line (angleMap 1 v) p q t =
        angleMap 1 (v + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ)) := by
      simp [line, angleMap, Circle.exp_add, mul_comm t]
    have h2 : middleHeight = toHeight (1 / 2) := Subtype.ext (coe_toHeight (by norm_num)).symm
    show (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
      (⟨line (angleMap 1 v) p q t, 0⟩, ⟨middleHeight, (1 : ℝ)⟩) = _
    rw [h2, h1]
    rfl
  unfold SimpleClosedCurve.flatLift angleLink
  congr 1
  funext i t
  exact hb t

/-- The flat lift of the curve of slope `(p, q)` through the origin, in angle coordinates. -/
lemma flatLift_curve {p q : ℤ} (h : IsCoprime p q) :
    (curve 1 p q h).flatLift = angleLink 1 one_ne_zero
      (isAngleLink_line h 0 (z := 1 / 2) (by norm_num)) := by
  rw [← flatLift_curve_angleMap h 0, show angleMap 1 0 = 1 by simp [angleMap]]

end Canon.Skein.Torus
