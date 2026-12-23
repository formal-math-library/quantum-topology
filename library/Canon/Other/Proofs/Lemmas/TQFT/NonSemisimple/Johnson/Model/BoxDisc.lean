import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward

/-!
# The disc where a box crosses the top sheet

The middle slice of a box across the top sheet of the model is a disc of the surface, positive for
the orientation of the surface as the boundary of the handlebody.

## Main definitions

* `Canon.JohnsonModel.OnTopSheet`: a box over the flat part of the top sheet.
* `Canon.JohnsonModel.boxDisc`: the disc.

## Main results

* `Canon.JohnsonModel.param_boxDisc`, `Canon.JohnsonModel.isLocalDiffeomorph_boxDisc`,
  `Canon.JohnsonModel.isOrientationPreserving_boxDisc`
* `Canon.JohnsonModel.boxDisc_eq_crossPoint_iff`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface rounded regular)
open RegularFunction (incl contMDiff_incl contMDiff_of_incl isEmbedding_incl)
open SphereThree
open SphereHandle (slice slice_apply slice_injective planeHeight planeHeight_apply
  preservesOrientation_planeHeight differential_apply_eq_zero)
open StandardSurface (Space)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The box with middle `mid` and step `w` is over the flat part of the top sheet. -/
structure OnTopSheet (g : ℕ) (mid w : ℝ) : Prop where
  genus_pos : 0 < g
  width_pos : 0 < w
  left_le : -(1 / 2) ≤ mid - 3 / 2 * w
  le_right : mid + 3 / 2 * w ≤ 1

variable {g : ℕ} {mid w : ℝ} (h : OnTopSheet g mid w)

namespace OnTopSheet

include h

theorem sign_level_boxMap (y : Space) :
    SignType.sign (level g (toSphereThree (boxMap mid w y))) = SignType.sign (y 0) := by
  rw [← sign_spaceLevel_boxMap h.genus_pos h.width_pos h.left_le h.le_right y]
  rcases lt_trichotomy (spaceLevel g (boxMap mid w y)) 0 with hs | hs | hs
  · rw [level_toSphereThree, cutLevel_of_nonpos g hs.le]
  · rw [level_toSphereThree, cutLevel_of_nonpos g hs.le]
  · rw [level_toSphereThree, sign_pos hs, sign_pos (cutLevel_pos g hs)]

theorem spaceLevel_boxMap_slice (x : E2) : spaceLevel g (boxMap mid w (slice x)) = 0 := by
  have := sign_spaceLevel_boxMap h.genus_pos h.width_pos h.left_le h.le_right (slice x)
  simpa [slice_apply] using this

end OnTopSheet

/-- The disc where the box crosses the surface. -/
def boxDisc (x : E2) : Surface g :=
  ⟨turn.symm (boxMap mid w (slice x)), (neg_eq_zero.1 (h.spaceLevel_boxMap_slice x) :)⟩

theorem turn_incl_boxDisc (x : E2) : turn (incl (boxDisc h x)) = boxMap mid w (slice x) :=
  turn.apply_symm_apply _

/-- The disc is the middle slice of the box. -/
theorem param_boxDisc (x : E2) :
    param g (boxDisc h x) = toSphereThree (boxMap mid w (slice x)) := by
  rw [param, turn_incl_boxDisc]

theorem injective_boxDisc : Injective (boxDisc h) := fun x y e =>
  slice_injective (injective_boxMap h.width_pos (by
    rw [← turn_incl_boxDisc h, e, turn_incl_boxDisc]))

theorem contMDiff_boxDisc : ContMDiff (𝓡 2) (𝓡 2) ∞ (boxDisc h) := by
  refine contMDiff_of_incl ?_
  exact turn.symm.contDiff.contMDiff.comp
    ((boxMap_chart h.width_pos).1.contMDiff.comp slice.contDiff.contMDiff)

/-- The differential of the disc followed by the inclusion is that of the slice in the box. -/
theorem differential_param_boxDisc (x u : E2) :
    differential (𝓡 2) (𝓡 3) (param g) (boxDisc h x)
        (differential (𝓡 2) (𝓡 2) (boxDisc h) x u) =
      differential (𝓡 3) (𝓡 3) (toSphereThree ∘ boxMap mid w) (slice x) (slice u) := by
  have hp := (contMDiff_param g).mdifferentiableAt (x := boxDisc h x) (by simp)
  have hd := (contMDiff_boxDisc h).mdifferentiableAt (x := x) (by simp)
  have hF : MDifferentiableAt (𝓡 3) (𝓡 3) (toSphereThree ∘ boxMap mid w) (slice x) :=
    (contMDiff_toSphereThree.comp (boxMap_chart h.width_pos).1.contMDiff).mdifferentiableAt
      (by simp)
  have hs : MDifferentiableAt (𝓡 2) (𝓡 3) slice x := slice.differentiableAt.mdifferentiableAt
  have e : param g ∘ boxDisc h = (toSphereThree ∘ boxMap mid w) ∘ slice :=
    funext (param_boxDisc h)
  have h1 := DFunLike.congr_fun (differential_comp (I := 𝓡 2) hp hd) u
  have h2 := DFunLike.congr_fun (differential_comp (I := 𝓡 2) hF hs) u
  rw [e] at h1
  refine h1.symm.trans (h2.trans ?_)
  show differential (𝓡 3) (𝓡 3) _ _ (mfderiv (𝓡 2) (𝓡 3) slice x u) = _
  rw [mfderiv_eq_fderiv, slice.fderiv]
  rfl

/-- The box in the sphere is a positive chart. -/
theorem boxChart_sphere {mid w : ℝ} (hw : 0 < w) (y : Space) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (toSphereThree ∘ boxMap mid w) y ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
        (toSphereThree ∘ boxMap mid w) y := by
  have ho : ∀ z, PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
      (toSphereThree ∘ boxMap mid w) z := fun z =>
    PreservesOrientationAt.comp (preservesOrientationAt_toSphereThree _)
      ((boxMap_chart hw).2 z) (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((boxMap_chart hw).1.contMDiff.mdifferentiableAt (by simp))
  exact ⟨isLocalDiffeomorphAt_of_injOn isOpen_univ
    (contMDiff_toSphereThree.comp (boxMap_chart hw).1.contMDiff).contMDiffOn
    (toSphereThree_injective.comp (injective_boxMap hw)).injOn
    (fun z _ => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (ho z)) (mem_univ y), ho y⟩

theorem injective_differential_boxDisc (x : E2) :
    Injective (differential (𝓡 2) (𝓡 2) (boxDisc h) x) := fun u v huv => by
  refine slice_injective ?_
  have hF := (boxChart_sphere (mid := mid) h.width_pos (slice x)).1
  refine (bijective_differential hF (by simp)).1 ?_
  rw [← differential_param_boxDisc h, huv, differential_param_boxDisc h]

theorem isLocalDiffeomorph_boxDisc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (boxDisc h) := fun x =>
  isLocalDiffeomorphAt_of_injOn isOpen_univ (contMDiff_boxDisc h).contMDiffOn
    (injective_boxDisc h).injOn (fun y _ => ⟨injective_differential_boxDisc h y,
      (LinearMap.injective_iff_surjective (f := (differential (𝓡 2) (𝓡 2) (boxDisc h)
        y).toLinearMap)).1 (injective_differential_boxDisc h y)⟩) (mem_univ x)

/-- A function with the sign of the parameter grows through zero. -/
lemma deriv_nonneg_of_sign {φ : ℝ → ℝ} {D : ℝ} (hφ : HasDerivAt φ D 0)
    (hsign : ∀ t, SignType.sign (φ t) = SignType.sign t) : 0 ≤ D := by
  refine ge_of_tendsto (hφ.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h0 : φ 0 = 0 := by simpa using hsign 0
  have h1 : 0 < φ t := sign_eq_one_iff.1 (by rw [hsign, sign_pos ht])
  rw [slope_def_field, h0, sub_zero, sub_zero]
  positivity

/-- The level grows along the first coordinate of the box. -/
theorem differential_level_boxMap_pos (x : E2) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (param g (boxDisc h x))
      (differential (𝓡 3) (𝓡 3) (toSphereThree ∘ boxMap mid w) (slice x)
        (planeHeight (0, 1))) := by
  set F := toSphereThree ∘ boxMap mid w
  set p := param g (boxDisc h x)
  have hp : F (slice x) = p := (param_boxDisc h x).symm
  have hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (slice x) :=
    (boxChart_sphere h.width_pos _).1
  set dF := differential (𝓡 3) (𝓡 3) F (slice x)
  set dl := differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) p
  have hl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (level g) (F (slice x)) :=
    (contMDiff_level g).mdifferentiableAt (by simp)
  have hFd := hF.mdifferentiableAt (by simp)
  have hgF : HasFDerivAt (level g ∘ F) ((differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) p).comp dF)
      (slice x) := by
    have h2 := (hl.comp _ hFd).hasMFDerivAt
    have h3 : differential (𝓡 3) 𝓘(ℝ, ℝ) (level g ∘ F) (slice x) = dl.comp dF := by
      rw [differential_comp hl hFd, hp]
    exact hasMFDerivAt_iff_hasFDerivAt.1 (h3 ▸ h2)
  have hline : HasDerivAt (fun t : ℝ => slice x + t • planeHeight ((0 : E2), (1 : ℝ)))
      (planeHeight ((0 : E2), (1 : ℝ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (planeHeight ((0 : E2), (1 : ℝ)))).const_add (slice x)
  have hd : HasDerivAt (fun t : ℝ => (level g ∘ F) (slice x + t • planeHeight ((0 : E2), (1 : ℝ))))
      (dl (dF (planeHeight (0, 1)))) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => slice x + t • planeHeight ((0 : E2), (1 : ℝ)))
      0 (by simpa using hgF) hline
  refine (deriv_nonneg_of_sign hd fun t => ?_).lt_of_ne fun he => ?_
  · simpa [F, planeHeight_apply, slice_apply] using
      h.sign_level_boxMap (slice x + t • planeHeight ((0 : E2), (1 : ℝ)))
  · refine differential_level_ne_zero g (boxDisc h x) (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (bijective_differential hF (by simp)).2 v
    have hu : u = slice !₂[u 1, u 2] + u 0 • planeHeight ((0 : E2), (1 : ℝ)) := by
      ext i
      fin_cases i <;> simp [slice_apply, planeHeight_apply]
    change dl (dF u) = 0
    rw [hu, map_add, map_add, map_smul, map_smul, ← he, smul_zero, add_zero]
    show dl (differential (𝓡 3) (𝓡 3) F (slice x) (slice _)) = 0
    rw [← differential_param_boxDisc h]
    exact differential_apply_eq_zero ((contMDiff_level g).mdifferentiableAt (by simp))
      ((contMDiff_param g).mdifferentiableAt (by simp))
      (.of_forall fun z => by
        have : param g z ∈ level g ⁻¹' {0} := range_param g ▸ mem_range_self z
        exact this) _

/-- The disc is positive on the surface. -/
theorem isOrientationPreserving_boxDisc :
    IsOrientationPreserving (standardOrientation 2) (surface g).orientation (boxDisc h) :=
  fun x => by
  set F := toSphereThree ∘ boxMap mid w
  set A := differential (𝓡 2) (𝓡 2) (boxDisc h) x
  set v := differential (𝓡 3) (𝓡 3) F (slice x) (planeHeight (0, 1))
  set oS := (surface g).orientation.orient (boxDisc h x)
  have hcap := outward g (boxDisc h x) v (differential_level_boxMap_pos h x)
  have hFo := (boxChart_sphere (mid := mid) h.width_pos (slice x)).2
  have hplane : PreservesOrientation
      ((differential (𝓡 3) (𝓡 3) F (slice x)).toLinearMap ∘ₗ planeHeight.toLinearMap)
      (prodOrientation (euclideanOrientation 2) realOrientation)
      ((ManifoldOrientation.sphere 3).orient (param g (boxDisc h x))) := by
    rw [param_boxDisc]
    exact preservesOrientation_planeHeight.comp hFo
  have key : ((differential (𝓡 2) (𝓡 3) (param g) (boxDisc h x)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap ∘ₗ
        A.toLinearMap.prodMap LinearMap.id =
      (differential (𝓡 3) (𝓡 3) F (slice x)).toLinearMap ∘ₗ planeHeight.toLinearMap :=
    LinearMap.ext fun q => by
      show differential (𝓡 2) (𝓡 3) (param g) (boxDisc h x) (A q.1) + q.2 • v =
        differential (𝓡 3) (𝓡 3) F (slice x) (planeHeight q)
      rw [differential_param_boxDisc h x q.1, ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp [slice_apply, planeHeight_apply]
  have hprod : PreservesOrientation (A.toLinearMap.prodMap LinearMap.id)
      (prodOrientation (euclideanOrientation 2) realOrientation)
      (prodOrientation oS realOrientation) := hcap.of_comp_left (key ▸ hplane)
  refine (preservesOrientation_or_neg ⟨injective_differential_boxDisc h x,
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1
      (injective_differential_boxDisc h x)⟩ _ _).resolve_right fun hn => ?_
  have := PreservesOrientation.prodMap hn (preservesOrientation_id realOrientation)
  rw [prodOrientation_neg_left] at this
  exact hprod.not_neg this

/-- The crossing of a leg is on the disc exactly at the place of its track. -/
theorem boxDisc_eq_crossPoint_iff {l : Layout} (h : OnTopSheet l.genus mid w)
    (j : Fin l.points) (x : E2) :
    boxDisc h x = crossPoint l j ↔
      x 1 = 0 ∧ l.pointTrack j = mid + 3 / 2 * w * boxSpan (x 0) := by
  rw [← (injective_param l.genus).eq_iff, param_boxDisc, param_crossPoint,
    toSphereThree_injective.eq_iff]
  simp only [boxMap, crossPlace, slice_apply]
  constructor
  · intro e
    have e0 := congrArg (fun q : Space => q 0) e
    have e1 := congrArg (fun q : Space => q 1) e
    simp [boxRise] at e0 e1
    exact ⟨e1.resolve_right (by positivity), e0.symm⟩
  · rintro ⟨h1, h0⟩
    ext i
    fin_cases i <;> simp [boxRise, h1, h0, lift_three_tenths]

end Canon.JohnsonModel

end
