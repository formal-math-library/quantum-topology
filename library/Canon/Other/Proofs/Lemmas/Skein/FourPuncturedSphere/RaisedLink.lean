import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Collar
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Generation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot

/-!
# Vertically framed loops over embedded loops of the plane

A loop of the upper handlebody over an embedded loop of the plane, with the vertical framing of the
collar, is a framed link. It may be moved by its height alone as long as it misses the straightened
circles, which lie at `y = ±1`, `|x| ≤ 1` and below `z = 1`.

## Main results

* `Canon.PlatModel.IsRaisedLoop.skein_eq_of_family`
* `Canon.PlatModel.markedAction_skein_empty`
-/

noncomputable section

open Set Function Real MulOpposite
open scoped Manifold ContDiff Topology
open Canon.Skein (IsSpaceKnot spaceFramedPoint contMDiff_spaceFramedPoint)
open Canon.Skein.FourPuncturedSphere (markedPlane)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The circles as obstacles -/

/-- Off the planes `y = ±1`, outside `|x| ≤ 1`, above height `1`, and near the plane off the four
points, there are no straightened circles. -/
lemma mem_upperHandlebody_of_clear {q : E} (hz : 0 < q 2)
    (h : q 1 ^ 2 = 1 → 1 < q 2 ∨ 1 < q 0 ^ 2 ∨ (q 2 ≤ 1 / 4 ∧ q 0 ^ 2 ≠ 1)) :
    q ∈ upperHandlebody := by
  refine ⟨hz, fun hc => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hc
  have h1 : straighten a 1 ^ 2 = 1 := by rw [straighten_apply_one]; exact ha.2
  rcases h h1 with hh | hh | ⟨h4, hne⟩
  · rw [straighten_apply_two] at hh
    nlinarith [ha.1, sq_nonneg (a 0)]
  · have hle : straighten a 0 ^ 2 ≤ 1 := by
      rw [show straighten a 0 = verticalStretch (a 2) * a 0 from rfl, verticalStretch, mul_pow,
        inv_pow, Real.sq_sqrt (one_sub_heightCutoff_pos _).le,
        inv_mul_le_iff₀ (one_sub_heightCutoff_pos _), mul_one]
      have : heightCutoff (a 2 ^ 2) ≤ a 2 ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) (smoothTransition.le_one _)
      linarith [ha.1]
    linarith
  · exact hne ((mem_straighten_cups_iff (by rwa [abs_of_pos hz])).1 (mem_image_of_mem _ ha)).1

/-! ### Vertically framed loops -/

/-- The point of space over a point of the plane at a height. -/
def raisedPoint (p : ℝ × ℝ) (z : ℝ) : E := !₂[p.1, p.2, z]

lemma raisedPoint_mem {p : ℝ × ℝ} {z : ℝ} (hz : 0 < z)
    (h : p.2 ^ 2 = 1 → 1 < z ∨ 1 < p.1 ^ 2 ∨ (z ≤ 1 / 4 ∧ p.1 ^ 2 ≠ 1)) :
    raisedPoint p z ∈ upperHandlebody :=
  mem_upperHandlebody_of_clear (by simpa [raisedPoint] using hz) (by simpa [raisedPoint] using h)

lemma contDiff_raisedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : F → ℝ × ℝ}
    {z : F → ℝ} (hp : ContDiff ℝ ∞ p) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun x => raisedPoint (p x) (z x) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [raisedPoint] <;> fun_prop

/-- A loop in the upper handlebody over an embedded loop of the plane. -/
structure IsRaisedLoop (p : ℝ → ℝ × ℝ) (z : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  smooth_height : ContDiff ℝ ∞ z
  mem : ∀ t, raisedPoint (p t) (z t) ∈ upperHandlebody
  periodic : Periodic p 1
  periodic_height : Periodic z 1
  injective : ∀ s t, p s = p t → ∃ n : ℤ, t = s + n
  immersion : ∀ t, deriv p t ≠ 0

/-- The framing vector of the flat lifts of the collar. -/
def collarVertical : E := EuclideanSpace.single 2 (1 / 16)

/-- A point of space as a point of the upper handlebody, with a fixed value outside it. -/
def toUpper (q : E) : upperHandlebody :=
  open Classical in
  if h : q ∈ upperHandlebody then ⟨q, h⟩ else
    ⟨raisedPoint (0, 0) (1 / 32), raisedPoint_mem (by norm_num) fun h => by norm_num at h⟩

lemma toUpper_of_mem {q : E} (h : q ∈ upperHandlebody) : toUpper q = ⟨q, h⟩ := dif_pos h

lemma contMDiffOn_toUpper : ContMDiffOn (𝓡 3) (𝓡 3) ∞ toUpper upperHandlebody := fun q hq =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ q).1
    ((contMDiff_id (I := 𝓡 3) q).contMDiffWithinAt.congr
      (fun y hy => by rw [Function.comp_apply, toUpper_of_mem hy]; rfl)
      (by rw [Function.comp_apply, toUpper_of_mem hq]; rfl))

lemma mfderiv_toUpper {q : E} (h : q ∈ upperHandlebody) :
    mfderiv (𝓡 3) (𝓡 3) toUpper q = ContinuousLinearMap.id ℝ E := by
  have he : Subtype.val ∘ toUpper =ᶠ[𝓝 q] id :=
    Filter.eventually_of_mem (upperHandlebody.isOpen.mem_nhds h) fun y hy => by
      rw [comp_apply, toUpper_of_mem hy]; rfl
  have hc := mfderiv_comp q ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiffOn_toUpper.contMDiffAt (upperHandlebody.isOpen.mem_nhds h)).mdifferentiableAt
      (by simp)) (g := (Subtype.val : upperHandlebody → E))
  rw [mfderiv_opens_val, he.mfderiv_eq, mfderiv_id] at hc
  exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun hc v).symm

/-- The vertically framed point of the upper handlebody. -/
def upperFramed (q : E) : TangentBundle (𝓡 3) upperHandlebody :=
  tangentMap (𝓡 3) (𝓡 3) toUpper (spaceFramedPoint q collarVertical)

lemma upperFramed_eq {q : E} (h : q ∈ upperHandlebody) :
    upperFramed q = ⟨⟨q, h⟩, (collarVertical : E)⟩ :=
  Bundle.TotalSpace.ext (toUpper_of_mem h)
    (heq_of_eq (DFunLike.congr_fun (mfderiv_toUpper h) collarVertical))

lemma contMDiff_upperFramed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : F → E}
    (hq : ContDiff ℝ ∞ q) (hm : ∀ x, q x ∈ upperHandlebody) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞ fun x => upperFramed (q x) := fun x =>
  (Canon.contMDiffAt_tangentMap upperHandlebody.isOpen contMDiffOn_toUpper
    (p := spaceFramedPoint (q x) collarVertical) (hm x)).comp x
      (contMDiff_spaceFramedPoint hq contDiff_const x)

variable {p : ℝ → ℝ × ℝ} {z : ℝ → ℝ}

lemma IsRaisedLoop.isSpaceKnot (h : IsRaisedLoop p z) :
    IsSpaceKnot (fun t => raisedPoint (p t) (z t)) fun _ => collarVertical := by
  refine ⟨contDiff_raisedPoint h.smooth h.smooth_height, contDiff_const,
    fun t => ⟨by simp only [h.periodic t, h.periodic_height t], rfl⟩, fun s t e => ?_, fun t => ?_⟩
  · exact h.injective s t (Prod.ext (by simpa [raisedPoint] using congrArg (fun q : E => q 0) e)
      (by simpa [raisedPoint] using congrArg (fun q : E => q 1) e))
  · have hd := ((contDiff_raisedPoint h.smooth h.smooth_height).differentiable (by simp)
      t).hasDerivAt
    have hp := (h.smooth.differentiable (by simp) t).hasDerivAt
    have e0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hp).congr_of_eventuallyEq
        (.of_forall fun u => by simp [raisedPoint]))
    have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hp).congr_of_eventuallyEq
        (.of_forall fun u => by simp [raisedPoint]))
    simp only [EuclideanSpace.coe_proj, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at e0 e1
    rcases eq_or_ne (deriv p t).1 0 with h0 | h0
    · have h1 : (deriv p t).2 ≠ 0 := fun h1 => h.immersion t (Prod.ext h0 h1)
      refine Skein.linearIndependent_pair_of_minor 1 2 ?_
      simp [collarVertical, e1, h1]
    · refine Skein.linearIndependent_pair_of_minor 0 2 ?_
      simp [collarVertical, e0, h0]

lemma IsRaisedLoop.isFramedLinkBand (h : IsRaisedLoop p z) :
    IsFramedLinkBand fun (_ : Fin 1) t => upperFramed (raisedPoint (p t) (z t)) :=
  Canon.isFramedLinkBand_mapOn h.isSpaceKnot.isFramedLinkBand upperHandlebody.isOpen
    contMDiffOn_toUpper
    (fun a ha b hb e => by
      rw [toUpper_of_mem ha, toUpper_of_mem hb] at e
      exact congrArg Subtype.val e)
    (fun q hq => by rw [mfderiv_toUpper hq]; exact injective_id) fun _ t => h.mem t

/-- The vertically framed link of a raised loop. -/
def IsRaisedLoop.link (h : IsRaisedLoop p z) : FramedLink (𝓡 3) upperHandlebody :=
  ⟨1, fun _ t => upperFramed (raisedPoint (p t) (z t)), h.isFramedLinkBand⟩

lemma IsRaisedLoop.support_link (h : IsRaisedLoop p z) :
    h.link.support = range fun t => upperFramed (raisedPoint (p t) (z t)) := by
  ext x
  simp only [FramedLink.support, IsRaisedLoop.link, mem_iUnion, exists_const]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a raised loop. -/
def IsRaisedLoop.skein (h : IsRaisedLoop p z) : SkeinModule upperOrientation R A :=
  SkeinModule.mk upperOrientation R A h.link

variable {R A}

/-- The ends of a family of raised loops have one class. -/
theorem IsRaisedLoop.skein_eq_of_family {p' : ℝ → ℝ × ℝ} {z' : ℝ → ℝ} (h : IsRaisedLoop p z)
    (h' : IsRaisedLoop p' z') (P : ℝ → ℝ → ℝ × ℝ) (Z : ℝ → ℝ → ℝ)
    (hP : ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 x.2) (hZ : ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 x.2)
    (hloop : ∀ u ∈ Icc (0 : ℝ) 1, IsRaisedLoop (P u) (Z u))
    (h0 : ∀ t, P 0 t = p t ∧ Z 0 t = z t) (h1 : ∀ t, P 1 t = p' t ∧ Z 1 t = z' t) :
    h.skein R A = h'.skein R A := by
  have hs : ∀ s, IsRaisedLoop (P (smoothTransition s)) (Z (smoothTransition s)) := fun s =>
    hloop _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => (smoothTransition x.1, x.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ ⟨Equiv.refl _, fun _ => false, fun _ x =>
    upperFramed (raisedPoint (P (smoothTransition x.1) x.2) (Z (smoothTransition x.1) x.2)),
    fun _ => contMDiff_upperFramed (contDiff_raisedPoint (hP.comp hc) (hZ.comp hc))
      fun x => (hs x.1).mem x.2, fun s => (hs s).isFramedLinkBand, fun _ t => ?_, fun _ t => ?_⟩)
  · show upperFramed _ = upperFramed (raisedPoint (p t) (z t))
    rw [smoothTransition.zero, (h0 t).1, (h0 t).2]
  · show upperFramed _ = upperFramed (raisedPoint (p' t) (z' t))
    rw [smoothTransition.one, (h1 t).1, (h1 t).2]

/-- A loop of the marked plane at the middle of the collar. -/
lemma isRaisedLoop_collar (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) :
    IsRaisedLoop (fun t => (γ t : ℝ × ℝ)) fun _ => 1 / 32 where
  smooth := contDiff_coe γ
  smooth_height := contDiff_const
  mem t := mem_upperHandlebody_of_le (by simp [raisedPoint]) (by simp [raisedPoint]; norm_num)
    (by simpa [raisedPoint, fourPuncturedPlane] using markedPlane_le (γ t).2)
  periodic t := congrArg Subtype.val (γ.periodic t)
  periodic_height _ := rfl
  injective s t e := γ.injective_mod s t (Subtype.ext e)
  immersion := deriv_coe_ne_zero γ

/-- A loop of the marked plane acts on the empty skein as the loop in the collar. -/
theorem markedAction_skein_empty (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) :
    markedAction R A (op (γ.skein Skein.FourPuncturedSphere.orientation R A))
      (handlebodyVacuum R A) = (isRaisedLoop_collar γ).skein R A := by
  have hl := isPlaneLoop_coe γ
  let δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane :=
    (IsPlaneLoop.mk (U := fourPuncturedPlane) hl.smooth (fun t => markedPlane_le (hl.mem t))
      hl.periodic hl.injective hl.immersion).curve
  rw [markedAction_apply, inclusionHom_skein γ δ rfl, collarUnion_handlebodyVacuum]
  refine (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_))
  show upperFramed (raisedPoint (γ t : ℝ × ℝ) (1 / 32)) =
    tangentMap _ _ (layerMap isLayer_collar) ⟨(δ t, middleHeight), (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩
  rw [tangentMap_layerMap_vertical, upperFramed_eq ((isRaisedLoop_collar γ).mem t)]
  refine Bundle.TotalSpace.ext (Subtype.ext ?_) HEq.rfl
  ext i
  fin_cases i <;> simp [layerMap, layerSpace, raisedPoint, middleHeight, δ]
  norm_num

end Canon.PlatModel

end
