import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TubeStretch
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Blowup
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Two exteriors of tubes glued along their tori

Two closed manifolds with a tube each and maps of the exteriors of the cores to a third, matching
the punctured tubes by inverting the radius, present the third as the exterior of the first tube,
turned round, glued to that of the second: both are stretched off the core, so that their tori land
on the common torus of radius one.

## Main definitions

* `Canon.TubeExterior.stretchedMap`: a map of the exterior of a core, read on the blown up tube
  through the stretching.

## Main results

* `Canon.TubeExterior.exists_diffeomorph_blowup_splice`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

open Canon.Manifold (halfLineCoord halfLineMk stretchedRadius)

variable {W : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {τ : Fin 1 → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

/-- A closed manifold, seen as a bordism, consists of interior points. -/
theorem mem_interior_closed (w : W.carrier) : w ∈ (collarModel 2).interior W.carrier := by
  rw [← ModelWithCorners.compl_boundary, W.boundary_eq]
  rintro (⟨p, -, -⟩ | ⟨p, -, -⟩) <;> exact isEmptyElim p.1

theorem range_subset_interior_closed (i : Fin 1) :
    range (τ i) ⊆ (collarModel 2).interior W.carrier := fun w _ => mem_interior_closed w

/-- The blown up tube of a closed manifold, a bordism out of the torus. -/
abbrev tubeBlowup : Bordism (tori 1) (ClosedOrientedManifold.empty 2) :=
  blowup W (Equiv.refl (Fin 1)) h range_subset_interior_closed

/-- The radial stretching of the solid torus off its core. -/
def stretchPoint (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, (stretchedRadius ‖p.2‖ / ‖p.2‖) • p.2)

/-- The stretching carried to the manifold along the tube. -/
def pushStretch (θ : Circle × ℂ → W.carrier) : W.carrier → W.carrier :=
  Function.extend θ (θ ∘ stretchPoint) id

/-- The stretched radius over a point of the collar of the torus. -/
def stretchPolar (b : (tori 1).carrier × ℝ) : Circle × ℂ :=
  tubePolar ((toriIndex b.1).2, halfLineMk (stretchedRadius b.2))

@[simp] theorem norm_stretchPolar_snd (b : (tori 1).carrier × ℝ) :
    ‖(stretchPolar b).2‖ = stretchedRadius b.2 := by
  simp [stretchPolar, (Manifold.stretchedRadius_pos b.2).le]

theorem stretchPoint_tubePolar (p : FlatTorus.Space 2) {t : EuclideanHalfSpace 1}
    (ht : 0 < halfLineCoord t) :
    stretchPoint (tubePolar (p, t)) =
      tubePolar (p, halfLineMk (stretchedRadius (halfLineCoord t))) := by
  refine Prod.ext rfl ?_
  show (_ / ‖(tubePolar (p, t)).2‖) • (halfLineCoord t • _) = _ • _
  rw [norm_tubePolar_snd, smul_smul, Manifold.halfLineCoord_mk,
    max_eq_left (Manifold.stretchedRadius_pos _).le, div_mul_cancel₀ _ ht.ne']

theorem stretchPoint_of_le {p : Circle × ℂ} (hp : 2 ≤ ‖p.2‖) : stretchPoint p = p := by
  refine Prod.ext rfl ?_
  show (_ / ‖p.2‖) • p.2 = p.2
  rw [Manifold.stretchedRadius_of_le hp, div_self (by linarith), one_smul]

variable {N : Type*}

/-- A map of the exterior of the core read on the blown up tube through the stretching. -/
def stretchedMap (f : W.carrier → N) : (tubeBlowup h).carrier → N :=
  Sum.elim (fun a : exterior W h => f (pushStretch (τ 0) a.1))
    fun b => f (τ 0 (stretchPolar (b.1.1, halfLineCoord b.1.2)))

variable {f : W.carrier → N}

include h in
theorem pushStretch_of_notMem {w : W.carrier} (hw : w ∉ τ 0 '' {p | ‖p.2‖ < 2}) :
    pushStretch (τ 0) w = w := by
  by_cases hr : ∃ p, τ 0 p = w
  · obtain ⟨p, rfl⟩ := hr
    rw [pushStretch, (h.isEmbeddedTubeFamily.isOpenEmbedding 0).injective.extend_apply, comp_apply,
      stretchPoint_of_le (not_lt.1 fun hp => hw ⟨p, hp, rfl⟩)]
  · exact extend_apply' _ _ _ hr

theorem stretchedMap_left (a : exterior W h) :
    stretchedMap h f (OpenGluing.left (gluingMap W (Equiv.refl _) h) a) =
      f (pushStretch (τ 0) a.1) :=
  rfl

theorem stretchedMap_right (b : (tori 1).Collar) :
    stretchedMap h f (OpenGluing.right (gluingMap W (Equiv.refl _) h) b) =
      f (τ 0 (stretchPolar (b.1, halfLineCoord b.2))) := by
  by_cases hb : b ∈ (gluingMap W (Equiv.refl _) h).source
  · rw [OpenGluing.right_of_mem hb, stretchedMap_left, gluingMap_apply]
    induction b using forall_collar with | h i p t => ?_
    obtain rfl := Subsingleton.elim i 0
    rw [coe_polarMap_toriIncl W _ h 0 p hb, Equiv.refl_apply, pushStretch,
      (h.isEmbeddedTubeFamily.isOpenEmbedding 0).injective.extend_apply, comp_apply,
      stretchPoint_tubePolar p hb]
    simp [stretchPolar]
  · rw [OpenGluing.right_of_notMem hb]
    rfl

theorem stretchedMap_inCollar (y : (tori 1).carrier) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 8) :
    stretchedMap h f ((tubeBlowup h).inCollar (y, halfLineMk s)) =
      f (τ 0 (stretchPolar (y, s))) := by
  show stretchedMap h f (OpenGluing.right _ (y, Manifold.shrinkCoord 1 (halfLineMk s))) = _
  rw [Manifold.shrinkCoord_of_le one_pos (by simp [h0]; linarith), stretchedMap_right]
  simp [h0]

/-- A point of the blown up tube is one off the tube or one of the collar. -/
theorem exists_outside_or_right (x : (tubeBlowup h).carrier) :
    (∃ a : exterior W h, a.1 ∉ range (τ 0) ∧ OpenGluing.left _ a = x) ∨
      ∃ b, OpenGluing.right (gluingMap W (Equiv.refl _) h) b = x := by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hr : a.1 ∈ range (τ 0)
    · obtain ⟨w, hw⟩ := hr
      have hw0 : w.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hw ▸ a.2)
      obtain ⟨q, hq⟩ := exists_tubePolar_eq hw0
      have hpos : 0 < halfLineCoord (halfLineMk ‖w.2‖) := by simp [hw0]
      refine .inr ⟨(toriIncl 0 q, halfLineMk ‖w.2‖), ?_⟩
      rw [OpenGluing.right_of_mem hpos]
      refine congrArg _ (Subtype.ext ?_)
      rw [gluingMap_apply, coe_polarMap_toriIncl W _ h 0 q hpos, Equiv.refl_apply, hq, hw]
    · exact .inl ⟨a, hr, rfl⟩
  · exact .inr ⟨b, rfl⟩

theorem pushStretch_of_notMem_range {w : W.carrier} (hw : w ∉ range (τ 0)) :
    pushStretch (τ 0) w = w :=
  extend_apply' _ _ _ hw

include h in
theorem mem_coresExterior_stretchPolar (b : (tori 1).carrier × ℝ) :
    τ 0 (stretchPolar b) ∈ coresExterior τ :=
  h.isEmbeddedTubeFamily.mem_coresExterior_iff.2 (norm_ne_zero_iff.1
    (by rw [norm_stretchPolar_snd]; exact (Manifold.stretchedRadius_pos _).ne'))

/-- The stretched map is injective if the map is so off the core. -/
theorem injective_stretchedMap (hfi : InjOn f (coresExterior τ)) :
    Injective (stretchedMap h f) := fun x y e => by
  have hinj := (h.isEmbeddedTubeFamily.isOpenEmbedding 0).injective
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_outside_or_right h x <;>
    obtain ⟨a', ha', rfl⟩ | ⟨b', rfl⟩ := exists_outside_or_right h y
  · rw [stretchedMap_left, stretchedMap_left, pushStretch_of_notMem_range ha,
      pushStretch_of_notMem_range ha'] at e
    exact congrArg _ (Subtype.ext (hfi a.2 a'.2 e))
  · rw [stretchedMap_left, stretchedMap_right, pushStretch_of_notMem_range ha] at e
    exact absurd ⟨_, (hfi a.2 (mem_coresExterior_stretchPolar h _) e).symm⟩ ha
  · rw [stretchedMap_left, stretchedMap_right, pushStretch_of_notMem_range ha'] at e
    exact absurd ⟨_, hfi (mem_coresExterior_stretchPolar h _) a'.2 e⟩ ha'
  · rw [stretchedMap_right, stretchedMap_right] at e
    have e' := hinj (hfi (mem_coresExterior_stretchPolar h _)
      (mem_coresExterior_stretchPolar h _) e)
    obtain ⟨hp, ht⟩ := Prod.ext_iff.1 (injOn_tubePolar
      (x₁ := ((toriIndex b.1).2, _)) (by simp [Manifold.stretchedRadius_pos])
      (x₂ := ((toriIndex b'.1).2, _)) (by simp [Manifold.stretchedRadius_pos]) e')
    have ht' := congrArg halfLineCoord ht
    simp only [Manifold.halfLineCoord_mk, max_eq_left (Manifold.stretchedRadius_pos _).le] at ht'
    refine congrArg _ (Prod.ext ?_ (Manifold.halfLineCoord_injective
      (Manifold.strictMono_stretchedRadius.injective ht')))
    rw [← toriIncl_toriIndex b.1, ← toriIncl_toriIndex b'.1,
      Subsingleton.elim (toriIndex b.1).1 (toriIndex b'.1).1]
    exact congrArg _ hp

/-- The stretched map reaches the image of what lies at radius one or more. -/
theorem range_stretchedMap :
    range (stretchedMap h f) = f '' (τ 0 '' {p | ‖p.2‖ < 1})ᶜ := by
  have hinj := (h.isEmbeddedTubeFamily.isOpenEmbedding 0).injective
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_outside_or_right h x
    · rw [stretchedMap_left, pushStretch_of_notMem_range ha]
      exact ⟨a.1, fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩, rfl⟩
    · rw [stretchedMap_right]
      refine ⟨_, ?_, rfl⟩
      rintro ⟨p, hp, he⟩
      obtain rfl := hinj he
      exact (not_lt.2 ((Manifold.stretchedRadius_zero).ge.trans
        (Manifold.strictMono_stretchedRadius.monotone (Manifold.halfLineCoord_nonneg b.2))))
        (by simpa using hp)
  · rintro _ ⟨w, hw, rfl⟩
    by_cases hr : w ∈ range (τ 0)
    · obtain ⟨p, rfl⟩ := hr
      have hp : 1 ≤ ‖p.2‖ := not_lt.1 fun hp => hw ⟨p, hp, rfl⟩
      obtain ⟨q, hq⟩ := exists_tubePolar_eq (w := p) (norm_ne_zero_iff.1 (by linarith))
      obtain ⟨s, hs0, hs⟩ : ∃ s, 0 ≤ s ∧ stretchedRadius s = ‖p.2‖ := by
        rcases hp.eq_or_lt with hp | hp
        · exact ⟨0, le_rfl, Manifold.stretchedRadius_zero.trans hp⟩
        · exact (Manifold.exists_stretchedRadius_eq hp).imp fun s hs => ⟨hs.1.le, hs.2⟩
      refine ⟨OpenGluing.right _ (toriIncl 0 q, halfLineMk s), ?_⟩
      rw [stretchedMap_right]
      simp [stretchPolar, hs0, hs, hq]
    · refine ⟨OpenGluing.left _ ⟨w, fun hc => hr ?_⟩, ?_⟩
      · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact ⟨(z, 0), by rw [Subsingleton.elim (0 : Fin 1) i]; exact hz⟩
      · rw [stretchedMap_left, pushStretch_of_notMem_range hr]

/-! ### Smoothness -/

open TubePolar (chartMap)

/-- The coordinates in which the stretching is read: an angle pair and a signed height. -/
def splicePoint (v : TorusTranslation.PlaneLine) : (tori 1).carrier × ℝ :=
  (toriIncl 0 (FlatTorus.quot v.1), v.2)

theorem stretchPolar_splicePoint (v : TorusTranslation.PlaneLine) :
    stretchPolar (splicePoint v) = tubePolar (chartMap (Prod.map id stretchedRadius v)) := by
  simp [stretchPolar, splicePoint, chartMap, Prod.map]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  (hf : ∀ w ∈ coresExterior τ, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f w)
  {oN : ManifoldOrientation (𝓡 3) N}
  (ho : ∀ w ∈ coresExterior τ, PreservesOrientationAt W.orientation oN f w)

omit [IsManifold (𝓡 3) ∞ N] in
include h hf in
theorem isLocalDiffeomorphAt_comp_splicePoint (v : TorusTranslation.PlaneLine) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun u => f (τ 0 (stretchPolar (splicePoint u)))) v := by
  have hr : 0 < stretchedRadius v.2 := Manifold.stretchedRadius_pos _
  refine ((((((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph v.1).prodMap
    (Manifold.isLocalDiffeomorph_stretchedRadius v.2)).comp _ _
      (TubePolar.isLocalDiffeomorphAt_chartMap (p := Prod.map id stretchedRadius v) hr)).comp _ _
    (isLocalDiffeomorphAt_tubePolar (by simpa [chartMap] using hr))).comp _ _
    (((h.tube 0).isLocalDiffeomorph _).comp _ _ (hf _ ?_))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => congrArg (f ∘ τ 0) (stretchPolar_splicePoint u))
  exact h.isEmbeddedTubeFamily.mem_coresExterior_iff.2 (tubePolar_snd_ne_zero
    (by simpa [chartMap] using hr))

omit [IsManifold (𝓡 3) ∞ N] in
include h hf in
/-- The map of the signed collar of the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stretchPolar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun b => f (τ 0 (stretchPolar b)) := by
  rintro ⟨y, s⟩
  obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq y
  obtain rfl := Subsingleton.elim i 0
  rw [show ((toriIncl 0 p, s) : (tori 1).carrier × ℝ) = splicePoint (FlatTorus.lift p, s) by
    simp [splicePoint, FlatTorus.quot_lift]]
  exact IsLocalDiffeomorphAt.of_comp_right
    (((TorusTranslation.isLocalDiffeomorph_quot _).comp _ _
        (isLocalDiffeomorph_toriIncl 0 _)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s))
    (isLocalDiffeomorphAt_comp_splicePoint h hf (FlatTorus.lift p, s))

include h hf ho in
/-- Off its boundary the stretched map is an orientation preserving local diffeomorphism. -/
theorem isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap
    {x : (tubeBlowup h).carrier} (hx : ∀ y, (tubeBlowup h).inCollar (y, 0) ≠ x) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (stretchedMap h f) x ∧
      PreservesOrientationAt (tubeBlowup h).orientation oN (stretchedMap h f) x := by
  set Φ := gluingMap W (Equiv.refl _) h
  have hleft : IsOrientationPreserving (W.orientation.restrict (exterior W h))
      (tubeBlowup h).orientation (OpenGluing.left Φ) :=
    OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap W (Equiv.refl _) h)
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  swap
  · refine absurd ?_ (hx b.1)
    show OpenGluing.right Φ (b.1, Manifold.shrinkCoord 1 0) = OpenGluing.right Φ b
    rw [Manifold.shrinkCoord_zero one_pos]
    exact congrArg _ (Prod.ext rfl (Manifold.halfLineCoord_injective
      (by simpa using le_antisymm (Manifold.halfLineCoord_nonneg b.2) (not_lt.1 hb))))
  by_cases ha : a.1 ∈ τ 0 '' {p | ‖p.2‖ ≤ 2}
  swap
  · have hev : stretchedMap h f ∘ OpenGluing.left Φ =ᶠ[𝓝 a] f ∘ Subtype.val := by
      filter_upwards [((((isCompact_univ (X := Circle)).prod
        (isCompact_closedBall (0 : ℂ) 2)).image
          (h.isEmbeddedTubeFamily.isOpenEmbedding 0).continuous).isClosed.isOpen_compl.preimage
            continuous_subtype_val).mem_nhds (show a ∈ _ ⁻¹' _ from fun ⟨p, hp, he⟩ =>
              ha ⟨p, by simpa using hp.2, he⟩)] with a' ha'
      exact (stretchedMap_left h a').trans (congrArg f (pushStretch_of_notMem h fun ⟨p, hp, he⟩ =>
        ha' ⟨p, ⟨mem_univ _, by simpa using le_of_lt hp⟩, he⟩))
    have hd := ((((exterior W h).isLocalDiffeomorph_val (n := ∞) a).comp _ _
      (hf _ a.2))).congr_of_eventuallyEq hev
    refine ⟨(OpenGluing.isLocalDiffeomorph_left a).of_comp_right hd, ?_⟩
    refine PreservesOrientationAt.of_comp_right (hleft a)
      (((ho _ a.2).comp (W.orientation.isOrientationPreserving_restrict (exterior W h) a)
        ((hf _ a.2).mdifferentiableAt (by simp))
        (((exterior W h).isLocalDiffeomorph_val (n := ∞) a).mdifferentiableAt (by simp))).congr
          hev) ?_ ((OpenGluing.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))
    exact ((OpenGluing.isLocalDiffeomorph_left a).of_comp_right hd).mdifferentiableAt (by simp)
  -- inside the tube: the collar with a positive height
  obtain ⟨w, -, hw⟩ := ha
  have hw0 : w.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hw ▸ a.2)
  obtain ⟨q, hq⟩ := exists_tubePolar_eq hw0
  set v : TorusTranslation.PlaneLine := (FlatTorus.lift q, ‖w.2‖)
  have hv : 0 < v.2 := norm_pos_iff.2 hw0
  let ψ : TorusTranslation.PlaneLine → (tori 1).Collar := Prod.map (toriIncl 0) id ∘ chartMap
  have hψv : ψ v = (toriIncl 0 q, halfLineMk ‖w.2‖) := by
    simp [ψ, v, chartMap, FlatTorus.quot_lift]
  have hψpos : ψ v ∈ Φ.source := by
    rw [hψv]
    show 0 < halfLineCoord _
    simp [hw0]
  have hx' : OpenGluing.right Φ (ψ v) = OpenGluing.left Φ a := by
    rw [OpenGluing.right_of_mem hψpos]
    refine congrArg _ (Subtype.ext ?_)
    rw [hψv, gluingMap_apply, coe_polarMap_toriIncl W _ h 0 q (by simp [hw0]), Equiv.refl_apply,
      hq, hw]
  have hψd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ ψ v :=
    (TubePolar.isLocalDiffeomorphAt_chartMap hv).comp _ _
      ((isLocalDiffeomorph_toriIncl 0 _).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _))
  have hψo : PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      (tori 1).collarOrientation ψ v :=
    PreservesOrientationAt.comp
      (((isOrientationPreserving_toriIncl 0).prodMap (isOrientationPreserving_id _)
        ((isLocalDiffeomorph_toriIncl 0).mdifferentiable (by simp)) mdifferentiable_id) _)
      (TubePolar.preservesOrientationAt_chartMap hv)
      (((isLocalDiffeomorph_toriIncl 0 _).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _)).mdifferentiableAt
          (by simp))
      ((TubePolar.isLocalDiffeomorphAt_chartMap hv).mdifferentiableAt (by simp))
  have hRd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (OpenGluing.right Φ ∘ ψ) v :=
    hψd.comp _ _ (OpenGluing.isLocalDiffeomorph_right _)
  have hRo : PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      (tubeBlowup h).orientation (OpenGluing.right Φ ∘ ψ) v :=
    PreservesOrientationAt.comp
      (OpenGluing.isOrientationPreserving_right
        (preservesOrientationAt_gluingMap W (Equiv.refl _) h) _) hψo
      ((OpenGluing.isLocalDiffeomorph_right _).mdifferentiableAt (by simp))
      (hψd.mdifferentiableAt (by simp))
  have hev : stretchedMap h f ∘ OpenGluing.right Φ ∘ ψ =ᶠ[𝓝 v]
      fun u => f (τ 0 (stretchPolar (splicePoint u))) := by
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hv] with u hu
    show stretchedMap h f (OpenGluing.right Φ (ψ u)) = _
    rw [stretchedMap_right]
    simp [ψ, chartMap, splicePoint, Prod.map, max_eq_left (le_of_lt hu : (0 : ℝ) ≤ u.2)]
  have hd := (isLocalDiffeomorphAt_comp_splicePoint h hf v).congr_of_eventuallyEq hev
  rw [← hx']
  have hd' : IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (stretchedMap h f)
      ((OpenGluing.right Φ ∘ ψ) v) := hRd.of_comp_right hd
  let R : TorusTranslation.PlaneLine → (tubeBlowup h).carrier := OpenGluing.right Φ ∘ ψ
  refine ⟨hd', PreservesOrientationAt.of_comp_right (f := R) hRo ?_
    (hd'.mdifferentiableAt (by simp)) (hRd.mdifferentiableAt (by simp))⟩
  refine PreservesOrientationAt.congr ?_ hev
  have hr : 0 < stretchedRadius v.2 := Manifold.stretchedRadius_pos _
  have hτo := (h.tube 0).preservesOrientationAt_tubePolar
    (q := chartMap (Prod.map id stretchedRadius v)) (by simpa [chartMap] using hr)
  have hτd : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (τ 0 ∘ tubePolar)
      (chartMap (Prod.map id stretchedRadius v)) :=
    (isLocalDiffeomorphAt_tubePolar (by simpa [chartMap] using hr)).comp _ _
      ((h.tube 0).isLocalDiffeomorph _)
  have hmem : τ 0 (tubePolar (chartMap (Prod.map id stretchedRadius v))) ∈ coresExterior τ :=
    h.isEmbeddedTubeFamily.mem_coresExterior_iff.2
      (tubePolar_snd_ne_zero (by simpa [chartMap] using hr))
  have hPd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (id : EuclideanSpace ℝ (Fin 2) → _) stretchedRadius) v :=
    mdifferentiableAt_id.prodMap
      (Manifold.contDiff_stretchedRadius.contMDiff.mdifferentiableAt (by simp))
  have hPo := ((isOrientationPreserving_id (standardOrientation 2)).prodMap
    Manifold.isOrientationPreserving_stretchedRadius mdifferentiable_id
    (Manifold.contDiff_stretchedRadius.contMDiff.mdifferentiable (by simp))) v
  have hCd := (TubePolar.isLocalDiffeomorphAt_chartMap
    (p := Prod.map id stretchedRadius v) hr).mdifferentiableAt (n := ∞) (by simp)
  refine PreservesOrientationAt.congr
    (f := f ∘ ((τ 0 ∘ tubePolar) ∘ (chartMap ∘
      Prod.map (id : EuclideanSpace ℝ (Fin 2) → _) stretchedRadius))) ?_
    (Eventually.of_forall fun u => congrArg (f ∘ τ 0) (stretchPolar_splicePoint u))
  exact PreservesOrientationAt.comp (ho _ hmem)
    (PreservesOrientationAt.comp hτo
      ((TubePolar.preservesOrientationAt_chartMap (p := Prod.map id stretchedRadius v) hr).comp
        hPo hCd hPd) (hτd.mdifferentiableAt (by simp)) (hCd.comp _ hPd))
    ((hf _ hmem).mdifferentiableAt (by simp))
    ((hτd.mdifferentiableAt (by simp)).comp v (hCd.comp v hPd))

/-! ### The two exteriors glued -/

/-- Two closed manifolds with a tube each, mapped off the cores onto a third so that the punctured
tubes are matched by inverting the radius, one map reversing and the other preserving
orientations: the exteriors of the tubes glued along the tori are the third manifold, by the
stretched maps. -/
theorem exists_diffeomorph_blowup_splice
    {W₁ W₂ : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {θ₁ : Fin 1 → Circle × ℂ → W₁.carrier} (h₁ : IsFramedLinkTubes W₁.orientation θ₁)
    {θ₂ : Fin 1 → Circle × ℂ → W₂.carrier} (h₂ : IsFramedLinkTubes W₂.orientation θ₂)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : ManifoldOrientation (𝓡 3) N}
    {f₁ : W₁.carrier → N} {f₂ : W₂.carrier → N}
    (hf₁ : ∀ w ∈ coresExterior θ₁, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₁ w)
    (hf₂ : ∀ w ∈ coresExterior θ₂, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₂ w)
    (ho₁ : ∀ w ∈ coresExterior θ₁, PreservesOrientationAt W₁.orientation (-oN) f₁ w)
    (ho₂ : ∀ w ∈ coresExterior θ₂, PreservesOrientationAt W₂.orientation oN f₂ w)
    (hi₁ : InjOn f₁ (coresExterior θ₁)) (hi₂ : InjOn f₂ (coresExterior θ₂))
    (hseam : ∀ p : Circle × ℂ, p.2 ≠ 0 → f₁ (θ₁ 0 p) = f₂ (θ₂ 0 (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2)))
    (hmeet : ∀ a ∈ coresExterior θ₁, ∀ b ∈ coresExterior θ₂, f₁ a = f₂ b → a ∈ range (θ₁ 0))
    (hcover : f₁ '' coresExterior θ₁ ∪ f₂ '' coresExterior θ₂ = univ) :
    ∃ Ψ : ((tubeBlowup h₁).reverse.comp (tubeBlowup h₂)).carrier
        ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N,
      IsOrientationPreserving ((tubeBlowup h₁).reverse.comp (tubeBlowup h₂)).orientation oN Ψ ∧
      (∀ w, Ψ (((tubeBlowup h₁).reverse.gluing (tubeBlowup h₂)).inl w) = stretchedMap h₁ f₁ w) ∧
      ∀ w, Ψ (((tubeBlowup h₁).reverse.gluing (tubeBlowup h₂)).inr w) = stretchedMap h₂ f₂ w := by
  set G := (tubeBlowup h₁).reverse.gluing (tubeBlowup h₂)
  have hi₁' := (h₁.isEmbeddedTubeFamily.isOpenEmbedding 0).injective
  have hi₂' := (h₂.isEmbeddedTubeFamily.isOpenEmbedding 0).injective
  -- inverting a stretched radius near the tori
  have hinv : ∀ (y : (tori 1).carrier) (s : ℝ), |s| ≤ 1 / 3 →
      f₁ (θ₁ 0 (stretchPolar (y, -s))) = f₂ (θ₂ 0 (stretchPolar (y, s))) := fun y s hs => by
    have hp := Manifold.stretchedRadius_pos s
    have hne : (stretchPolar (y, -s)).2 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_stretchPolar_snd]; exact (Manifold.stretchedRadius_pos _).ne')
    rw [hseam _ hne, norm_stretchPolar_snd, Manifold.stretchedRadius_neg hs]
    refine congrArg (f₂ ∘ θ₂ 0) (Prod.ext rfl ?_)
    show _ • (halfLineCoord _ • _) = halfLineCoord _ • _
    rw [smul_smul, Manifold.halfLineCoord_mk, Manifold.halfLineCoord_mk,
      max_eq_left (Manifold.stretchedRadius_pos _).le, max_eq_left hp.le,
      Manifold.stretchedRadius_neg hs]
    congr 1
    field_simp
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := Bordism.exists_diffeomorph_comp_of_closed
    (tubeBlowup h₁).reverse (tubeBlowup h₂) (f := stretchedMap h₁ f₁) (g := stretchedMap h₂ f₂)
    (fun w hw => (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap h₁ hf₁ ho₁
      fun y he => hw ⟨y, he⟩).1)
    (fun w hw => (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap h₂ hf₂ ho₂
      fun y he => hw ⟨y, he⟩).1)
    (F := fun p => f₂ (θ₂ 0 (stretchPolar p)))
    (fun y => isLocalDiffeomorph_stretchPolar h₂ hf₂ (y, 0))
    (fun y s h0 hs => (stretchedMap_inCollar h₁ y h0 (by linarith)).trans (by
      simpa using hinv y (-s) (by rw [abs_neg, abs_of_nonneg h0]; linarith)))
    (fun y s h0 hs => stretchedMap_inCollar h₂ y h0 (by linarith))
    (injective_stretchedMap h₁ hi₁) (injective_stretchedMap h₂ hi₂)
    (fun a b e => by
      obtain ⟨u, hu, hua⟩ := (range_stretchedMap h₁ (f := f₁)).le ⟨a, rfl⟩
      obtain ⟨u', hu', hub⟩ := (range_stretchedMap h₂ (f := f₂)).le ⟨b, rfl⟩
      have hue : u ∈ coresExterior θ₁ := fun hc => hu (by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact ⟨(z, 0), by simp, by rw [Subsingleton.elim (0 : Fin 1) i]; exact hz⟩)
      have hue' : u' ∈ coresExterior θ₂ := fun hc => hu' (by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact ⟨(z, 0), by simp, by rw [Subsingleton.elim (0 : Fin 1) i]; exact hz⟩)
      have hee : f₁ u = f₂ u' := hua.trans (e.trans hub.symm)
      obtain ⟨p, rfl⟩ := hmeet u hue u' hue' hee
      have hp0 : p.2 ≠ 0 := h₁.isEmbeddedTubeFamily.mem_coresExterior_iff.1 hue
      rw [hseam p hp0] at hee
      have hu'' := hi₂ (h₂.isEmbeddedTubeFamily.mem_coresExterior_iff.2
        (smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hp0))) hp0)) hue' hee
      have h1 : 1 ≤ ‖p.2‖ := not_lt.1 fun hlt => hu ⟨p, hlt, rfl⟩
      have h2 : 1 ≤ ‖p.2‖⁻¹ := by
        have : 1 ≤ ‖(‖p.2‖ ^ 2)⁻¹ • p.2‖ := not_lt.1 fun hlt => hu' ⟨_, hlt, hu''⟩
        refine this.trans_eq ?_
        rw [norm_smul, norm_inv, norm_pow, norm_norm]
        field_simp
      have hp1 : ‖p.2‖ = 1 := le_antisymm ((one_le_inv₀ (by linarith)).1 h2) h1
      obtain ⟨q, hq⟩ := exists_tubePolar_eq hp0
      have hy : stretchPolar (toriIncl 0 q, (0 : ℝ)) = p := by
        simp [stretchPolar, Manifold.stretchedRadius_zero, ← hp1, hq]
      refine ⟨toriIncl 0 q, injective_stretchedMap h₁ hi₁ (Eq.symm ?_),
        injective_stretchedMap h₂ hi₂ (Eq.symm ?_)⟩
      · show stretchedMap h₁ f₁ ((tubeBlowup h₁).inCollar (_, 0)) = _
        rw [← Manifold.halfLineMk_of_nonpos le_rfl, stretchedMap_inCollar h₁ _ le_rfl (by norm_num),
          hy, hua]
      · show stretchedMap h₂ f₂ ((tubeBlowup h₂).inCollar (_, 0)) = _
        rw [← Manifold.halfLineMk_of_nonpos le_rfl, stretchedMap_inCollar h₂ _ le_rfl (by norm_num),
          ← hub, ← hu'', ← hinv _ 0 (by norm_num), neg_zero, hy, hseam p hp0])
    (fun z => by
      refine ((congrArg₂ (· ∪ ·) (range_stretchedMap h₁ (f := f₁))
        (range_stretchedMap h₂ (f := f₂))).trans (eq_univ_iff_forall.2 fun z => ?_)).ge (mem_univ z)
      rcases hcover.ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · by_cases hr : a ∈ θ₁ 0 '' {p | ‖p.2‖ < 1}
        · obtain ⟨p, hp, rfl⟩ := hr
          have hp0 : p.2 ≠ 0 := h₁.isEmbeddedTubeFamily.mem_coresExterior_iff.1 ha
          refine .inr ⟨_, ?_, (hseam p hp0).symm⟩
          rintro ⟨p', hp', he⟩
          obtain rfl := hi₂' he
          simp only [mem_ofPred_eq, norm_smul, norm_inv, norm_pow, norm_norm] at hp'
          rw [inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.2 hp0) 2)] at hp'
          have hp1 : ‖p.2‖ < 1 := hp
          nlinarith [norm_pos_iff.2 hp0]
        · exact .inl ⟨a, hr, rfl⟩
      · by_cases hr : a ∈ θ₂ 0 '' {p | ‖p.2‖ < 1}
        · obtain ⟨p, hp, rfl⟩ := hr
          have hp0 : p.2 ≠ 0 := h₂.isEmbeddedTubeFamily.mem_coresExterior_iff.1 ha
          have hn := norm_pos_iff.2 hp0
          refine .inl ⟨θ₁ 0 (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2), ?_, ?_⟩
          · rintro ⟨p', hp', he⟩
            obtain rfl := hi₁' he
            simp only [mem_ofPred_eq, norm_smul, norm_inv, norm_pow, norm_norm] at hp'
            rw [inv_mul_lt_iff₀ (pow_pos hn 2)] at hp'
            have hp1 : ‖p.2‖ < 1 := hp
            nlinarith [hn]
          · rw [hseam _ (smul_ne_zero (inv_ne_zero (pow_ne_zero _ hn.ne')) hp0)]
            refine congrArg (f₂ ∘ θ₂ 0) (Prod.ext rfl ?_)
            show (‖(‖p.2‖ ^ 2)⁻¹ • p.2‖ ^ 2)⁻¹ • (‖p.2‖ ^ 2)⁻¹ • p.2 = p.2
            rw [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
            conv_rhs => rw [← one_smul ℝ p.2]
            congr 1
            field_simp
        · exact .inr ⟨a, hr, rfl⟩)
  refine ⟨Ψ, Manifold.CollarGluing.isOrientationPreserving_of_away G
    (hc₁ := (tubeBlowup h₁).reverse.isOrientationPreserving_gluing₁ (tubeBlowup h₂))
    (hc₂ := (tubeBlowup h₁).reverse.isOrientationReversing_gluing₂ (tubeBlowup h₂))
    Ψ.isLocalDiffeomorph (fun w hw => ?_) (fun w hw => ?_), hΨ₁, hΨ₂⟩
  · refine PreservesOrientationAt.congr (preservesOrientationAt_neg_neg_iff.1 ?_) (.of_forall hΨ₁)
    rw [show -(tubeBlowup h₁).reverse.orientation = (tubeBlowup h₁).orientation from neg_neg _]
    exact (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap h₁ hf₁ ho₁
      fun y he => hw ⟨y, he⟩).2
  · exact PreservesOrientationAt.congr
      (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedMap h₂ hf₂ ho₂
        fun y he => hw ⟨y, he⟩).2 (.of_forall hΨ₂)

end Canon.TubeExterior

end
