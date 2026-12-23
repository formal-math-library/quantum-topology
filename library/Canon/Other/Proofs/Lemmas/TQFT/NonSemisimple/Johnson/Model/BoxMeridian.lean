import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Knot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# A meridian of the circle in a box

The circle of a disc of the tube round the middle slice of a box across the top sheet is a positive
meridian of that circle together with the model graph: its upper half is outside the handlebody,
its lower half inside, its ends are on the surface, and it is below all charts round legs.

## Main results

* `Canon.JohnsonModel.boxTube_notMem_graph`, `Canon.JohnsonModel.boxKnot_notMem_graph`
* `Canon.JohnsonModel.exists_boxMeridian`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space holeAbscissa)
open SphereHandle (boxTube boxKnot isTubeSystem_boxTube)

universe u v

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon) {mid w : ℝ}

/-- The middle plane of a box round the tube: a ring about the unit circle. -/
lemma tube_ring (p : ℝ × ℂ) :
    SliceBox.tube p 1 ^ 2 + SliceBox.tube p 2 ^ 2 ∈ Ioo (1 / 4 : ℝ) (9 / 4) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (SliceBox.squeeze_re_abs_lt p.2).1
  rw [SliceBox.tube, SliceBox.sq_add_sq_cylinder]
  constructor <;> nlinarith

/-- The tube of a box misses the graph. -/
theorem boxTube_notMem_graph (hw : 0 < w)
    (hgap : ∀ j < l.points, ∃ n : ℤ, l.pointTrack j = mid + n * w) (i : Fin 1) (p : ℝ × ℂ) :
    boxTube (boxMap mid w) i p ∉ (graph C B).1.image := fun h => by
  obtain ⟨h2, h1 | h1 | h1⟩ := eq_of_boxMap_mem_graph C B hw hgap h <;>
    · have := (tube_ring p).1
      rw [h1, h2] at this
      norm_num at this

/-- The circle of a box misses the graph. -/
theorem boxKnot_notMem_graph (hw : 0 < w)
    (hgap : ∀ j < l.points, ∃ n : ℤ, l.pointTrack j = mid + n * w) :
    Disjoint (boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).toLink.image
      (graph C B).1.image := by
  refine disjoint_left.2 fun x hx hg => ?_
  obtain ⟨i, t, rfl⟩ : ∃ i t,
      (boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).toLink.curve i t = x := by
    simpa [Link.image] using hx
  exact boxTube_notMem_graph C B hw hgap i (t, 0)
    ((((isTubeSystem_boxTube (boxMap_chart (mid := mid) hw).1
      (injective_boxMap hw)).isOpenTubeFamily).core i t).symm ▸ hg)

/-- The coordinates of the tube about the middle of its first disc, the discs run backwards. -/
def tubeCoord (x : Space) : Space :=
  SliceBox.tube (arctan (x 2) / (2 * π), ⟨x 0, -1 * x 1⟩)

lemma tubeCoord_eq (x : Space) :
    tubeCoord x = !₂[1 / 2 / √(1 + (x 0 ^ 2 + x 1 ^ 2)) * -x 1,
      (1 + 1 / 2 / √(1 + (x 0 ^ 2 + x 1 ^ 2)) * x 0) * cos (arctan (x 2)),
      (1 + 1 / 2 / √(1 + (x 0 ^ 2 + x 1 ^ 2)) * x 0) * sin (arctan (x 2))] := by
  have hn : ‖(⟨x 0, -1 * x 1⟩ : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have ht : 2 * π * (arctan (x 2) / (2 * π)) = arctan (x 2) := by field_simp
  simp only [tubeCoord, SliceBox.tube, SliceBox.cylinder]
  rw [squeeze_eq (by norm_num : (0 : ℝ) < 1 / 2), hn, ht]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv]

/-- The half turn of space about the third axis. -/
def discTurn : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[-p 0, -p 1, p 2]
      invFun := fun p => !₂[-p 0, -p 1, p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

lemma discTurn_apply (p : Space) : discTurn p = !₂[-p 0, -p 1, p 2] := rfl

lemma isOrientationPreserving_discTurn :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) discTurn := fun x => by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [differential, mfderiv_eq_fderiv, discTurn.fderiv]
  show 0 < LinearMap.det (discTurn : Space →L[ℝ] Space).toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, discTurn_apply]

/-- The coordinates of the tube keep the orientation at the middle of the disc. -/
lemma det_fderiv_tubeCoord :
    0 < LinearMap.det (fderiv ℝ tubeCoord 0).toLinearMap := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) 0 := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  set k : Space → ℝ := fun x => 1 / 2 / √(1 + (x 0 ^ 2 + x 1 ^ 2))
  have hk : HasFDerivAt k (fderiv ℝ k 0) 0 := DifferentiableAt.hasFDerivAt <| by
    simp only [k]
    fun_prop (disch := simp)
  have hk0 : k 0 = 1 / 2 := by simp [k]
  let R : Fin 3 → Space →L[ℝ] ℝ :=
    ![-((1 / 2 : ℝ) • EuclideanSpace.proj 1), (1 / 2 : ℝ) • EuclideanSpace.proj 0,
      EuclideanSpace.proj 2]
  set D : Space →L[ℝ] Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi R)
  have hD : HasFDerivAt tubeCoord D 0 := by
    rw [funext tubeCoord_eq, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases i
    · refine (hk.mul (hp 1).fun_neg).congr_fderiv ?_
      ext v
      simp [D, R, hk0]
    · refine (((hk.mul (hp 0)).const_add 1).mul (hp 2).arctan.cos).congr_fderiv ?_
      ext v
      simp [D, R, hk0]
    · refine (((hk.mul (hp 0)).const_add 1).mul (hp 2).arctan.sin).congr_fderiv ?_
      ext v
      simp [D, R, hk0]
  rw [hD.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, D, R]

/-- The circle of the first disc of the tube of a box is a positive meridian of the circle of the
box with the graph; outside on its upper half, inside on its lower half, below the charts round
legs, with ends on the surface. -/
theorem exists_boxMeridian (hw : 0 < w) (hlo : -(1 / 2) ≤ mid - 3 / 2 * w)
    (hhi : mid + 3 / 2 * w ≤ 1)
    (hgap : ∀ j < l.points, ∃ n : ℤ, l.pointTrack j = mid + n * w) (i : Fin 1) :
    let K := (boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).toLink
    ∃ γ : C(Circle, ↥(K.image ∪ (graph C B).1.image)ᶜ),
      IsMeridianLoop (standardOrientation 3) (K.image ∪ (graph C B).1.image) (K.curve i) univ γ ∧
      (∀ z : Circle, 0 ≤ (z : ℂ).im → 0 ≤ spaceLevel l.genus (γ z)) ∧
      (∀ z : Circle, (z : ℂ).im ≤ 0 → spaceLevel l.genus (γ z) ≤ 0) ∧
      (∀ (z : Circle) (g k : ℕ) (s : Bool),
        (γ z : Space) ∉ range (discChart g k s)) ∧
      (γ 1 : Space) = boxMap mid w !₂[0, 1 - √2 / 4, 0] ∧
      (γ (Circle.exp π) : Space) = boxMap mid w !₂[0, 1 + √2 / 4, 0] := by
  intro K
  set hΦ := (boxMap_chart (mid := mid) hw).1
  set hτ := (isTubeSystem_boxTube hΦ (injective_boxMap hw)).isOpenTubeFamily
  have hdet : 0 < LinearMap.det (fderiv ℝ (fun x : Space =>
      boxTube (boxMap mid w) i (arctan (x 2) / (2 * π), ⟨x 0, -1 * x 1⟩)) 0).toLinearMap := by
    show 0 < LinearMap.det (fderiv ℝ (boxMap mid w ∘ tubeCoord) 0).toLinearMap
    have hd : DifferentiableAt ℝ tubeCoord 0 :=
      differentiableAt_of_fderiv_injective <| by
        have hne := det_fderiv_tubeCoord.ne'
        exact (LinearMap.equivOfDetNeZero _ hne).injective
    rw [fderiv_comp 0 ((contMDiff_iff_contDiff.1 hΦ.contMDiff).differentiable (by simp) _) hd,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ det_fderiv_tubeCoord
    have ho := (boxMap_chart (mid := mid) hw).2 (tubeCoord 0)
    have := (preservesOrientation_self_iff_det_pos _ _).1 ho
    simpa [differential, mfderiv_eq_fderiv] using this
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hτ.axisChart_tube i (by norm_num : (-1 : ℝ) ≠ 0) hdet
  let φ : Space → Space := fun x =>
    boxMap mid w (tubeCoord (discTurn x))
  have hφK : ∀ x, φ x ∈ K.image ∪ (graph C B).1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    have hng : φ x ∉ (graph C B).1.image := boxTube_notMem_graph C B hw hgap i _
    rw [mem_union, or_iff_left hng]
    refine (hmem (discTurn x)).trans ?_
    simp [discTurn_apply]
  have hcont : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact ((hloc (discTurn x)).contMDiffAt.continuousAt.comp (by fun_prop))
  refine ⟨⟨fun z => ⟨φ !₂[(z : ℂ).re, (z : ℂ).im, 0], fun h => ?_⟩,
    (hcont.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))).subtype_mk _⟩,
    ⟨φ, ?_, ?_, ?_, hφK, ⟨fun z => arctan z / (2 * π),
      arctan_strictMono.div_const two_pi_pos, by fun_prop, fun z => ⟨mem_univ _, ?_⟩⟩,
      fun z => rfl⟩, fun z hz => ?_, fun z hz => ?_, fun z g k s => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := (hφK _).1 h
    simp at h0 h1
    exact Circle.coe_ne_zero z (Complex.ext h0 h1)
  · exact fun x =>
    (((discTurn.toDiffeomorph.isLocalDiffeomorph x)).comp (hg := hloc (discTurn x)) :)
  · exact hinj.comp fun x y h => by
      ext j
      have := congrArg (fun q : Space => q j) h
      fin_cases j <;> simp [discTurn_apply] at this <;> simpa using this
  · exact hor.comp isOrientationPreserving_discTurn
      (fun x => (hloc x).mdifferentiableAt (by simp))
      (fun x => ((discTurn.toDiffeomorph.isLocalDiffeomorph x)).mdifferentiableAt (by simp))
  · show boxMap mid w (tubeCoord (discTurn !₂[0, 0, z])) = _
    rw [show discTurn !₂[0, 0, z] = !₂[0, 0, z] by simp [discTurn_apply]]
    exact haxis z
  · have hs := sign_spaceLevel_boxMap (g := l.genus) (Nat.lt_of_le_of_lt (Nat.zero_le _) l.pair_lt)
      hw hlo hhi (tubeCoord (discTurn !₂[(z : ℂ).re, (z : ℂ).im, 0]))
    have h0 : 0 ≤ tubeCoord (discTurn !₂[(z : ℂ).re, (z : ℂ).im, 0]) 0 := by
      rw [tubeCoord_eq]
      simp [discTurn_apply]
      positivity
    by_contra hn
    rw [sign_neg (show spaceLevel l.genus (boxMap mid w _) < 0 from not_le.1 hn), eq_comm,
      sign_eq_neg_one_iff] at hs
    linarith
  · have hs := sign_spaceLevel_boxMap (g := l.genus) (Nat.lt_of_le_of_lt (Nat.zero_le _) l.pair_lt)
      hw hlo hhi (tubeCoord (discTurn !₂[(z : ℂ).re, (z : ℂ).im, 0]))
    have h0 : tubeCoord (discTurn !₂[(z : ℂ).re, (z : ℂ).im, 0]) 0 ≤ 0 := by
      rw [tubeCoord_eq]
      simp [discTurn_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
    by_contra hn
    rw [sign_pos (show 0 < spaceLevel l.genus (boxMap mid w _) from not_le.1 hn), eq_comm,
      sign_eq_one_iff] at hs
    linarith
  · exact disjoint_left.1 (disjoint_range_boxMap_discChart hw g k s) ⟨_, rfl⟩
  · show boxMap mid w _ = _
    rw [tubeCoord_eq]
    congr 1
    ext j
    fin_cases j <;> simp [discTurn_apply]
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · show boxMap mid w _ = _
    rw [tubeCoord_eq]
    congr 1
    ext j
    fin_cases j <;> simp [discTurn_apply, Circle.coe_exp]
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Canon.JohnsonModel

end
