import Canon.TangleGeneral.Higher.Proofs.Birth.Restart
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Shearing planes onto the rows to planes through their axes

Over a plane onto the rows, taking off the coordinates which are not rows of a lift of the rows
shears it, without moving the rows, to the plane through their axes with the same intersection
with the kernel of the rows.  This depends smoothly on the frame.  So each path of frames from a
plane onto the rows deforms, by putting more and more of the shear before it, to one from a plane
through the axes.

## Main definitions

* `TangleGeneral.Higher.shearOf p D`: the shear of a frame.
* `TangleGeneral.Higher.rowShear p`: the shear as a deformation of starting frames, so that
  restarting the paths is homotopic to the identity.
* `TangleGeneral.Higher.shearedFrames p`: the sheared families as families of smooth starts.

## Main results

* `TangleGeneral.Higher.hasRowAxes_add_shearOf`: **the sheared plane contains the axes.**
* `TangleGeneral.Higher.hasRowAxes_shearedFrames`: the planes of the sheared families.
-/

open CategoryTheory Function HigherBord HigherCat Opposite
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The horizontal coordinates which are not rows. -/
def offRowPart (p : Fin (n + 2)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ if IsRow p r then 0 else ContinuousLinearMap.proj r

/-- The coordinates which are not rows, one by one. -/
theorem offRowPart_apply (x : Fin (k + (n + 1)) → ℝ) (r : Fin (k + (n + 1))) :
    offRowPart p x r = if IsRow p r then 0 else x r := by
  show (if IsRow p r then (0 : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ)
    else ContinuousLinearMap.proj r) x = _
  split_ifs <;> rfl

/-- The map whose inverse lifts the rows: the rows times their transpose, completed by the
coordinates without a row. -/
def pairRowGram (p : Fin (n + 2)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  ((readRows p).comp D).comp (pairing ((readRows p).comp D)) + offRows p

/-- A lift of the rows along a frame. -/
def rowLift (p : Fin (n + 2)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  (pairing ((readRows p).comp D)).comp (Ring.inverse (pairRowGram p D))

/-- **The shear of a frame**: minus the coordinates which are not rows of the lifts of its
rows. -/
def shearOf (p : Fin (n + 2)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  -(((offRowPart p).comp D).comp ((rowLift p D).comp ((readRows p).comp D)))

variable {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- A row is read at its coordinate. -/
theorem readRows_rowCoord {r : Fin (k + (n + 1))} (hr : IsRow p r) (x : Fin (k + (n + 1)) → ℝ) :
    readRows p x (rowCoord p r) = x r :=
  readRows_apply (show HasRow p (rowCoord p r) from
      ⟨Fin.le_def.2 (by simp; omega), by simp; have := hr.1; omega⟩) x r
    (by simp; have := hr.2; omega)

/-- The Gram map of the rows of a frame onto them is invertible. -/
theorem isUnit_pairRowGram (hD : IsOntoRows p D) : IsUnit (pairRowGram p D) := by
  set S := (readRows p).comp D with hS
  have hinj : Injective (pairRowGram p D) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    have hrow : ∀ a, HasRow p a → S (pairing S z) a = 0 := fun a ha ↦ by
      simpa [pairRowGram, ← hS, offRows_of_hasRow ha] using congrFun hz a
    have hoff : ∀ a, ¬ HasRow p a → z a = 0 := fun a ha ↦ by
      have h := congrFun hz a
      simpa [pairRowGram, hS, readRows_of_not_hasRow ha, offRows_of_not_hasRow ha] using h
    have hadj : ∀ τ, ∑ j, τ j * pairing S z j = ∑ i, S τ i * z i := fun τ ↦ by
      have h : ∀ i, S τ i = ∑ j, τ j * S (Pi.single j 1) i := fun i ↦ by
        conv_lhs => rw [pi_eq_sum_univ' τ]
        simp
      calc ∑ j, τ j * pairing S z j = ∑ i, ∑ j, τ j * S (Pi.single j 1) i * z i := by
            rw [Finset.sum_comm]
            simp [pairing, Finset.mul_sum, mul_assoc]
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← h i]
    have hzero : pairing S z = 0 := by
      have h := hadj (pairing S z)
      rw [Finset.sum_eq_zero (f := fun i ↦ S (pairing S z) i * z i) fun i _ ↦ by
        by_cases hi : HasRow p i
        · simp [hrow i hi]
        · simp [hoff i hi]] at h
      exact funext fun j ↦ mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1 h j (Finset.mem_univ j))
    obtain ⟨τ, hτ⟩ := hD z
    have h := hadj τ
    simp only [hzero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    have h' : ∑ i, z i * z i = 0 := h.symm ▸ Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : HasRow p i
      · rw [show S τ i = z i from hτ i hi]
      · simp [hoff i hi]
    exact funext fun i ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1 h' i (Finset.mem_univ i))
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective (f := (pairRowGram p D).toLinearMap).1 hinj⟩

/-- Lifts of rows have these rows. -/
theorem readRows_rowLift (hD : IsOntoRows p D) {y : Fin (n + 2) → ℝ}
    (hy : ∀ a, ¬ HasRow p a → y a = 0) : readRows p (D (rowLift p D y)) = y := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_pairRowGram hD)) y
  set z := Ring.inverse (pairRowGram p D) y with hz
  change pairRowGram p D z = y at h
  funext a
  have ha := congrFun h a
  by_cases hrow : HasRow p a
  · rw [show rowLift p D y = pairing ((readRows p).comp D) z from rfl]
    simpa [pairRowGram, offRows_of_hasRow hrow] using ha
  · rw [readRows_of_not_hasRow hrow, hy a hrow]

/-- The shear does not move the rows. -/
theorem readRows_shearOf (v : Fin (n + 2) → ℝ) : readRows p (shearOf p D v) = 0 := by
  funext a
  by_cases ha : HasRow p a
  · have hlt : k + (n + 1) + a - (p + 1) < k + (n + 1) := by
      have := Fin.le_def.1 ha.1; omega
    have hr : IsRow p (⟨_, hlt⟩ : Fin (k + (n + 1))) := by
      have := Fin.le_def.1 ha.1
      have := ha.2
      exact ⟨by simp; omega, by simp; omega⟩
    rw [readRows_apply ha _ ⟨_, hlt⟩ (by have := Fin.le_def.1 ha.1; have := ha.2; simp; omega)]
    simp [shearOf, offRowPart, if_pos hr]
  · exact readRows_of_not_hasRow ha _

/-- Frames with some of the shear have the same rows. -/
theorem readRows_add_smul_shearOf (u : ℝ) (v : Fin (n + 2) → ℝ) :
    readRows p ((D + u • shearOf p D) v) = readRows p (D v) := by
  simp [readRows_shearOf]

/-- They are injective. -/
theorem injective_add_smul_shearOf (hD : Injective D) (u : ℝ) :
    Injective (D + u • shearOf p D) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hD ?_
  have h : readRows p (D v) = 0 := by rw [← readRows_add_smul_shearOf u v, hv, map_zero]
  rw [map_zero]
  simpa [shearOf, h] using hv

/-- **The sheared plane contains the axes of the rows.** -/
theorem hasRowAxes_add_shearOf (hD : IsOntoRows p D) : HasRowAxes p (D + shearOf p D) := by
  intro r hr
  have hrow : HasRow p (rowCoord p r) :=
    ⟨Fin.le_def.2 (by simp; omega), by simp; have := hr.1; omega⟩
  set y : Fin (n + 2) → ℝ := Pi.single (rowCoord p r) 1 with hy
  have h := readRows_rowLift hD (y := y) fun a ha ↦
    Pi.single_eq_of_ne (show a ≠ rowCoord p r from fun e ↦ ha (e.symm ▸ hrow)) _
  refine ⟨rowLift p D y, funext fun i ↦ ?_⟩
  have hv : shearOf p D (rowLift p D y) i = -offRowPart p (D (rowLift p D y)) i := by
    simp [shearOf, h]
  by_cases hi : IsRow p i
  · have h₁ := congrFun h (rowCoord p i)
    rw [readRows_rowCoord hi] at h₁
    have e : rowCoord p i = rowCoord p r ↔ i = r := by
      have := hi.2
      have := hr.2
      simp only [Fin.ext_iff]
      omega
    rw [add_apply, Pi.add_apply, hv, h₁]
    simp [offRowPart, if_pos hi, hy, Pi.single_apply, e]
  · have hne : i ≠ r := fun e ↦ hi (e ▸ hr)
    rw [add_apply, Pi.add_apply, hv]
    simp [offRowPart, if_neg hi, Pi.single_eq_of_ne hne]

/-- **The shear depends smoothly on the frame.** -/
theorem contDiffAt_shearOf (hD : IsOntoRows p D) : ContDiffAt ℝ ∞ (shearOf (k := k) p) D := by
  have hS : ContDiffAt ℝ ∞ (fun D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
      (readRows p).comp D) D := (contDiff_const.clm_comp contDiff_id).contDiffAt
  have hP : ContDiffAt ℝ ∞ (fun D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
      pairing ((readRows p).comp D)) D := (contDiff_pairing.contDiffAt).comp D hS
  have hI : ContDiffAt ℝ ∞ (fun D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
      Ring.inverse (pairRowGram p D)) D := by
    obtain ⟨u, hu⟩ := isUnit_pairRowGram hD
    exact ContDiffAt.comp (g := Ring.inverse) (f := pairRowGram p) D
      (by rw [← hu]; exact contDiffAt_ringInverse ℝ u)
      ((hS.clm_comp hP).add contDiffAt_const)
  exact (((contDiff_const.clm_comp contDiff_id).contDiffAt).clm_comp
    ((hP.clm_comp hI).clm_comp hS)).neg

/-- The shear of the starts is continuous in the paths of frames onto the rows. -/
theorem continuous_shearOf_startDir (p : Fin (n + 2)) :
    Continuous fun f : RowFrames k (n + 1) p ↦ shearOf p (startDir f.1) :=
  continuous_iff_continuousAt.2 fun f ↦
    ContinuousAt.comp (g := shearOf p) (f := fun f : RowFrames k (n + 1) p ↦ startDir f.1)
      (contDiffAt_shearOf f.2).continuousAt (startDir.continuous.comp
        continuous_subtype_val).continuousAt

/-- The sheared starts at a stage. -/
def shearedStart (p : Fin (n + 2)) :
    C(I × RowFrames k (n + 1) p, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
  ⟨fun q ↦ startDir q.2.1 + (q.1 : ℝ) • shearOf p (startDir q.2.1),
    (startDir.continuous.comp (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_shearOf_startDir p).comp continuous_snd))⟩

/-- **The shear as a deformation of the starting frames** onto the rows. -/
def rowShear (p : Fin (n + 2)) :
    StartChange {L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) | IsOntoRows p L} where
  start := shearedStart p
  start_zero f := by simp [shearedStart]
  injective q := injective_add_smul_shearOf
    (injective_of_horizontalIncl (horizontalIncl_comp_startDir q.2.1 ▸ q.2.1.2.1 0)) _
  mem q w := by
    obtain ⟨τ, hτ⟩ := q.2.2 w
    exact ⟨τ, fun a ha ↦ (congrFun (readRows_add_smul_shearOf (q.1 : ℝ) τ) a).trans (hτ a ha)⟩
  smooth {l} x w hx hw := by
    obtain ⟨G, hG, hG'⟩ := hx
    obtain ⟨W, hW, hW'⟩ := hw
    have hc : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ ↦ (toSimplex y).1 := by
      show ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ ↦ y + Pi.single 0 (1 - ∑ i, y i)
      exact contDiff_id.add
        ((ContinuousLinearMap.single ℝ (fun _ : Fin (l + 1) ↦ ℝ) 0).contDiff.comp
          (contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i)))
    refine ⟨fun y ↦ G (toSimplex y).1 + W (toSimplex y).1 • shearOf p (G (toSimplex y).1),
      (hG.comp hc).add ((hW.comp hc).smul (contDiff_iff_contDiffAt.2 fun y ↦ ?_)), fun s ↦ ?_⟩
    · refine ContDiffAt.comp (g := shearOf p) y (contDiffAt_shearOf ?_) (hG.comp hc).contDiffAt
      rw [hG' (toSimplex y)]
      exact (x _).2
    · simp only [toSimplex_val, hG' s, hW' s]
      rfl

/-- **The sheared families**, as families of paths of frames with smooth starts. -/
def shearedFrames (p : Fin (n + 2)) :
    (rowFrameSet k (n + 1) p : SSet.{0}) ⟶ (smoothFrameSet k (n + 1) : SSet.{0}) :=
  (rowShear p).map ≫
    { app := fun L ↦ ↾fun x ↦
        ⟨((⟨Subtype.val, continuous_subtype_val⟩ :
            C(RowFrames k (n + 1) p, CapFrames k (n + 1))).comp (smoothPoint x) :
          C(ExtSimplex L.unop.len, CapFrames k (n + 1))), x.2⟩
      naturality := fun _ _ _ ↦ rfl }

/-- **Their planes contain the axes of the rows.** -/
theorem hasRowAxes_shearedFrames {L : SimplexCategoryᵒᵖ}
    (x : (rowFrameSet k (n + 1) p : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    HasRowAxes p (frameDir ((shearedFrames p).app L x).1 s.1) := by
  unfold frameDir
  rw [toSimplex_val]
  show HasRowAxes p (startDir (smoothPoint ((rowShear p).map.app L x) s).1)
  rw [(rowShear p).startDir_map x s]
  show HasRowAxes p (startDir (smoothPoint x s).1 +
    ((1 : I) : ℝ) • shearOf p (startDir (smoothPoint x s).1))
  rw [Set.Icc.coe_one, one_smul]
  exact hasRowAxes_add_shearOf (smoothPoint x s).2

end TangleGeneral.Higher
