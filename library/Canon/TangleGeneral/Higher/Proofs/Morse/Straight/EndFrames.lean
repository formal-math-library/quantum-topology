import Canon.Lemmas.TangleGeneral.PlaneShear
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Ends
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Frame

/-!
# Paths of frames sheared to a new starting frame

A path of frames of a cap, a shear which fades along it and a frame with the image of the sheared
start, near to it, give a path of frames which starts at that frame: the sheared frames after
bases fading to the identity.  Its planes are those of the path pushed along the shears.

## Main definitions

* `TangleGeneral.Higher.EndData k n`: the paths with shears and near frames.
* `TangleGeneral.Higher.CapFrames.tilted`: the new paths of frames.

## Main results

* `TangleGeneral.Higher.CapFrames.tilted_zero`: they start at the given frames.
* `TangleGeneral.Higher.CapFrames.plane_tilted`: their planes are pushed along the shears.
-/

open Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The shear of a map of box coordinates on Euclidean vectors. -/
def euclidShift {d : ℕ} (N : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  (euclidVectorL d).comp (N.comp (boxCoords d))

/-- It is read on coordinates. -/
theorem euclidShift_euclidVectorL {d : ℕ} (N : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (w : Fin d → ℝ) : euclidShift N (euclidVectorL d w) = euclidVectorL d (N w) := by
  have h : boxCoords d (euclidVectorL d w) = w := funext fun i ↦ by simp [boxCoords]
  simp [euclidShift, h]

/-- Its square vanishes with that of the map. -/
theorem euclidShift_mul_self {d : ℕ} {N : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (h : ∀ w, N (N w) = 0) :
    euclidShift N * euclidShift N = 0 :=
  ContinuousLinearMap.ext fun x ↦ by
    show euclidShift N (euclidVectorL d (N (boxCoords d x))) = 0
    rw [euclidShift_euclidVectorL, h, map_zero]

variable (k n) in
/-- A path of frames, a shear of square zero with horizontal values and a frame near the sheared
start with the same image. -/
abbrev EndData : Type :=
  {q : CapFrames k n × ((Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) //
    (∀ w, q.2.1 (q.2.1 w) = 0) ∧ (∀ w, q.2.1 w (Fin.last (k + n)) = 0) ∧
      ‖(leftInverse ((1 - q.2.1).comp (q.1.1 0))).comp q.2.2 - 1‖ < 1 ∧
        ∀ v, ∃ u, q.1.1 0 u - q.2.1 (q.1.1 0 u) = q.2.2 v}

namespace EndData

variable (q : EndData k n)

/-- The frames sheared back, less at later times. -/
def sheared (t : I) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (1 + (-(1 - (t : ℝ))) • q.1.2.1).comp (q.1.1.1 t)

/-- The bases from the change to the identity. -/
def base (t : I) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  1 + (1 - (t : ℝ)) • ((leftInverse ((1 - q.1.2.1).comp (q.1.1.1 0))).comp q.1.2.2 - 1)

/-- The sheared frames are frames. -/
theorem injective_sheared (t : I) : Injective (q.sheared t) :=
  (injective_shear (N := q.1.2.1) (ContinuousLinearMap.ext q.2.1) _).comp (q.1.1.2.1 t)

/-- The start is sheared back fully. -/
theorem sheared_zero : q.sheared 0 = (1 - q.1.2.1).comp (q.1.1.1 0) := by
  exact ContinuousLinearMap.ext fun v ↦ by simp [sheared, sub_eq_add_neg]

/-- The bases are injective. -/
theorem injective_base (t : I) : Injective (q.base t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  set a := (leftInverse ((1 - q.1.2.1).comp (q.1.1.1 0))).comp q.1.2.2 - 1
  have e : v = -((1 - (t : ℝ)) • a v) := eq_neg_of_add_eq_zero_left hv
  have h : ‖v‖ ≤ ‖a‖ * ‖v‖ := by
    refine le_trans (le_of_eq (congrArg norm e)) ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans (a.le_opNorm v)
  nlinarith [norm_nonneg v, show ‖a‖ < 1 from q.2.2.2.1]

/-- **After the bases the sheared start is the given frame.** -/
theorem sheared_comp_base_zero : (q.sheared 0).comp (q.base 0) = q.1.2.2 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨u, hu⟩ := q.2.2.2.2 v
  have hinj : Injective ((1 - q.1.2.1).comp (q.1.1.1 0)) := q.sheared_zero ▸ q.injective_sheared 0
  have hb : q.base 0 v = u := by
    simp only [base, Set.Icc.coe_zero, sub_zero, one_smul, add_sub_cancel,
      ContinuousLinearMap.comp_apply, ← hu]
    exact leftInverse_apply hinj u
  rw [ContinuousLinearMap.comp_apply, hb, q.sheared_zero]
  exact hu

end EndData

/-- **The sheared paths of frames after the bases.** -/
def CapFrames.tilted : C(EndData k n, CapFrames k n) :=
  let F : C(EndData k n, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨fun p => (p.1.sheared p.2).comp (p.1.base p.2), by
      have hq : Continuous fun p : EndData k n × I => p.1.1 :=
        continuous_subtype_val.comp continuous_fst
      have ht : Continuous fun p : EndData k n × I => 1 - (p.2 : ℝ) :=
        continuous_const.sub (continuous_subtype_val.comp continuous_snd)
      have h0 : Continuous fun p : EndData k n × I => p.1.1.1.1 0 :=
        (continuous_eval_const 0).comp (continuous_subtype_val.comp hq.fst)
      have hs : Continuous fun p : EndData k n × I => p.1.sheared p.2 :=
        (continuous_const.add (ht.neg.smul hq.snd.fst)).clm_comp
          ((continuous_subtype_val.comp hq.fst).eval continuous_snd)
      have hi : Continuous fun p : EndData k n × I =>
          leftInverse ((1 - p.1.1.2.1).comp (p.1.1.1.1 0)) :=
        continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := leftInverse)
          (f := fun p : EndData k n × I => (1 - p.1.1.2.1).comp (p.1.1.1.1 0))
          (continuousAt_leftInverse (p.1.sheared_zero ▸ p.1.injective_sheared 0))
          ((continuous_const.sub hq.snd.fst).clm_comp h0).continuousAt
      exact hs.clm_comp (continuous_const.add
        (ht.smul ((hi.clm_comp hq.snd.snd).sub continuous_const)))⟩ :
      C(EndData k n × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry
  ⟨fun q => ⟨F q, fun t => (q.injective_sheared t).comp (q.injective_base t), fun v => by
      show (q.sheared 0).comp (q.base 0) v (Fin.last (k + n)) = 0
      simp [EndData.sheared, q.1.1.2.2.1, q.2.2.1], by
      show (q.sheared 1).comp (q.base 1) = _
      simp [EndData.sheared, EndData.base, q.1.1.2.2.2, ContinuousLinearMap.one_def]⟩,
    F.continuous.subtype_mk _⟩

/-- **They start at the given frames.** -/
theorem CapFrames.tilted_zero (q : EndData k n) : (CapFrames.tilted q).1 0 = q.1.2.2 :=
  q.sheared_comp_base_zero

/-- So do their starting frames. -/
theorem CapFrames.startDir_tilted (q : EndData k n) :
    startDir (CapFrames.tilted q) = (horizontal k n).comp q.1.2.2 :=
  congrArg (horizontal k n).comp (CapFrames.tilted_zero q)

/-- **Their planes are those of the path pushed along the fading shears.** -/
theorem CapFrames.plane_tilted (q : EndData k n) (t : I) :
    (CapFrames.plane (CapFrames.tilted q)).1 t =
      pushPlane (1 + (-(1 - (t : ℝ))) • euclidShift q.1.2.1) ((CapFrames.plane q.1.1).1 t)
        (fun _ _ hv ↦ injective_shear (euclidShift_mul_self q.2.1) _
          (hv.trans (map_zero _).symm)) := by
  rw [CapFrames.plane_apply, CapFrames.plane_apply]
  refine Eq.trans ?_ (pushPlane_normalPlaneOf (q.1.1.2.1 t) (q.injective_sheared t) _
    fun w ↦ by simp [EndData.sheared, euclidShift_euclidVectorL]).symm
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf _).2.1
    (normalPlaneOf _).2.1).2 ?_)
  refine (toSubmodule_normalPlaneOf _).trans (Eq.trans ?_ (toSubmodule_normalPlaneOf _).symm)
  congr 1
  have hsurj : Surjective (q.base t) :=
    LinearMap.injective_iff_surjective.1 (q.injective_base t)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨q.base t v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨w, rfl⟩

end TangleGeneral.Higher

end
