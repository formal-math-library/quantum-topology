import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Links

/-!
# The plane compressed onto the open disc

The radial compression `v ↦ v / √(1 + |v|²)` of the plane onto the open disc, with and without a
quarter turn, and the maps to the marked disc that it gives.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.discSurface

open SmoothDisc MarkedSurface

/-- The radial compression of the plane onto the open disc. -/
def compress (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) (v 1 / √(1 + v 0 ^ 2 + v 1 ^ 2))

/-- The inverse of the radial compression, on the open disc. -/
def expand (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (z 0 / √(1 - z 0 ^ 2 - z 1 ^ 2)) (z 1 / √(1 - z 0 ^ 2 - z 1 ^ 2))

lemma sqrt_pos_plane (v : EuclideanSpace ℝ (Fin 2)) : 0 < √(1 + v 0 ^ 2 + v 1 ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma one_sub_compress_sq (v : EuclideanSpace ℝ (Fin 2)) :
    1 - compress v 0 ^ 2 - compress v 1 ^ 2 = (√(1 + v 0 ^ 2 + v 1 ^ 2))⁻¹ ^ 2 := by
  have hs := sqrt_pos_plane v
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + v 0 ^ 2 + v 1 ^ 2 by positivity)
  simp only [compress, planePoint_zero, planePoint_one]
  field_simp
  linarith

lemma norm_compress_lt (v : EuclideanSpace ℝ (Fin 2)) : ‖compress v‖ < 1 := by
  have h : 0 < 1 - compress v 0 ^ 2 - compress v 1 ^ 2 := by
    rw [one_sub_compress_sq]; have := sqrt_pos_plane v; positivity
  exact lt_of_pow_lt_pow_left₀ 2 one_pos.le (by rw [norm_sq_plane, one_pow]; linarith)

lemma expand_compress (v : EuclideanSpace ℝ (Fin 2)) : expand (compress v) = v := by
  have hs := sqrt_pos_plane v
  have h : √(1 - compress v 0 ^ 2 - compress v 1 ^ 2) = (√(1 + v 0 ^ 2 + v 1 ^ 2))⁻¹ := by
    rw [one_sub_compress_sq, Real.sqrt_sq (inv_nonneg.2 hs.le)]
  refine plane_ext ?_ ?_ <;> simp only [expand, planePoint_zero, planePoint_one, h] <;>
    simp only [compress, planePoint_zero, planePoint_one] <;> field_simp

lemma compress_injective : Function.Injective compress :=
  Function.LeftInverse.injective expand_compress

lemma compress_expand {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    compress (expand z) = z := by
  have h2 := norm_sq_plane z
  have hd : 0 < 1 - z 0 ^ 2 - z 1 ^ 2 := by nlinarith [norm_nonneg z]
  have hs := Real.sqrt_pos.2 hd
  have h : 1 + expand z 0 ^ 2 + expand z 1 ^ 2 = (√(1 - z 0 ^ 2 - z 1 ^ 2))⁻¹ ^ 2 := by
    have hq := Real.sq_sqrt hd.le
    simp only [expand, planePoint_zero, planePoint_one]
    field_simp
    linarith
  have h' : √(1 + expand z 0 ^ 2 + expand z 1 ^ 2) = (√(1 - z 0 ^ 2 - z 1 ^ 2))⁻¹ := by
    rw [h, Real.sqrt_sq (inv_nonneg.2 hs.le)]
  refine plane_ext ?_ ?_ <;> simp only [compress, planePoint_zero, planePoint_one, h'] <;>
    simp only [expand, planePoint_zero, planePoint_one] <;> field_simp

lemma contDiff_compress : ContDiff ℝ ∞ compress := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  have h0 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => √(1 + v 0 ^ 2 + v 1 ^ 2)) v :=
    ((contDiffAt_const.add (h0.pow 2)).add (h1.pow 2)).sqrt
      (ne_of_gt (show 0 < 1 + v 0 ^ 2 + v 1 ^ 2 by positivity))
  exact contDiffAt_planePoint (h0.div hs (sqrt_pos_plane v).ne')
    (h1.div hs (sqrt_pos_plane v).ne')

/-- The derivative of the radial compression. -/
lemma fderiv_compress (v e : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ compress v e =
    planePoint
      ((e 0 * (1 + v 0 ^ 2 + v 1 ^ 2) - v 0 * (v 0 * e 0 + v 1 * e 1)) /
        ((1 + v 0 ^ 2 + v 1 ^ 2) * √(1 + v 0 ^ 2 + v 1 ^ 2)))
      ((e 1 * (1 + v 0 ^ 2 + v 1 ^ 2) - v 1 * (v 0 * e 0 + v 1 * e 1)) /
        ((1 + v 0 ^ 2 + v 1 ^ 2) * √(1 + v 0 ^ 2 + v 1 ^ 2))) := by
  have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
  have hf := ((contDiff_compress.differentiable (by simp)) v).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => compress (v + s • e)) (fderiv ℝ compress v e) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  refine h1.unique ?_
  have hA : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e i)).const_add (v i)
  have hN : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have hs := sqrt_pos_plane v
  have h2 := Real.sq_sqrt hN.le
  have hS : HasDerivAt (fun s : ℝ => √(1 + (v + s • e) 0 ^ 2 + (v + s • e) 1 ^ 2))
      ((v 0 * e 0 + v 1 * e 1) / √(1 + v 0 ^ 2 + v 1 ^ 2)) 0 := by
    have := ((((hA 0).fun_pow 2).const_add 1).fun_add ((hA 1).fun_pow 2)).sqrt
      (by simpa using hN.ne')
    refine this.congr_deriv ?_
    simp
    field_simp
  have hd : ∀ i, HasDerivAt
      (fun s : ℝ => (v + s • e) i / √(1 + (v + s • e) 0 ^ 2 + (v + s • e) 1 ^ 2))
      ((e i * (1 + v 0 ^ 2 + v 1 ^ 2) - v i * (v 0 * e 0 + v 1 * e 1)) /
        ((1 + v 0 ^ 2 + v 1 ^ 2) * √(1 + v 0 ^ 2 + v 1 ^ 2))) 0 := fun i => by
    refine ((hA i).div hS (by simpa using hs.ne')).congr_deriv ?_
    simp only [zero_smul, add_zero]
    field_simp
    rw [h2]
  exact hasDerivAt_planePoint (hd 0) (hd 1)

lemma cross_fderiv_compress (v a b : EuclideanSpace ℝ (Fin 2)) :
    cross (fderiv ℝ compress v a) (fderiv ℝ compress v b) =
      cross a b / (1 + v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
  have hN : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have hs := sqrt_pos_plane v
  have h2 := Real.sq_sqrt hN.le
  rw [fderiv_compress, fderiv_compress]
  simp only [cross, planePoint_zero, planePoint_one]
  field_simp
  rw [h2]
  ring

/-- The quarter turn of the plane. -/
def quarterTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := planeTurn 0 1

lemma quarterTurn_apply (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn v = planePoint (-v 1) (v 0) := by
  simp [quarterTurn, planeTurn_apply]

/-- The window at the centre. -/
def centerWindow (v : EuclideanSpace ℝ (Fin 2)) : SmoothDisc := clamp (compress v)

/-- The window at the centre after a quarter turn: its first axis is vertical. -/
def turnedWindow (v : EuclideanSpace ℝ (Fin 2)) : SmoothDisc := centerWindow (quarterTurn v)

lemma val_centerWindow (v : EuclideanSpace ℝ (Fin 2)) : (centerWindow v).val = compress v :=
  val_clamp (norm_compress_lt v).le

lemma mfderiv_centerWindow (v e : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) centerWindow v e =
      chartJac (centerWindow v) (fderiv ℝ compress v e) := by
  have he : SmoothDisc.val ∘ centerWindow = compress := funext val_centerWindow
  have hd : DifferentiableAt ℝ (SmoothDisc.val ∘ centerWindow) v := by
    rw [he]; exact (contDiff_compress.differentiable (by simp)) v
  rw [mfderiv_of_plane hd, he]
  rfl

lemma mfderiv_turnedWindow (v e : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) turnedWindow v e =
      chartJac (turnedWindow v) (fderiv ℝ compress (quarterTurn v) (quarterTurn e)) := by
  have he : SmoothDisc.val ∘ turnedWindow = compress ∘ quarterTurn :=
    funext fun v => val_centerWindow (quarterTurn v)
  have hd : DifferentiableAt ℝ (SmoothDisc.val ∘ turnedWindow) v := by
    rw [he]
    exact ((contDiff_compress.differentiable (by simp)) _).comp v quarterTurn.differentiableAt
  rw [mfderiv_of_plane hd, he, fderiv_comp v ((contDiff_compress.differentiable (by simp)) _)
    quarterTurn.differentiableAt, quarterTurn.fderiv]
  rfl

variable {P : Finset SmoothDisc}

lemma centerWindow_mem (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : centerWindow v ∉ P := fun h =>
  (norm_compress_lt v).ne (val_centerWindow v ▸ hP _ h)

/-- A point is in the image of a set under the window exactly when it is inside and its expansion
is in the set. -/
lemma mem_image_centerWindow (x : SmoothDisc) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    x ∈ centerWindow '' A ↔ ‖x.val‖ < 1 ∧ expand x.val ∈ A := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [val_centerWindow, expand_compress]
    exact ⟨norm_compress_lt v, hv⟩
  · rintro ⟨hx, hA⟩
    exact ⟨_, hA, SmoothDisc.val_injective (by rw [val_centerWindow, compress_expand hx])⟩

end Canon.discSurface
