import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Frames, windows and vertically framed links in space

Facts about the witness links that do not mention the skein module: which affine maps carry the
standard frame to a positive one, the window around a round circle, and a sixth root of unity.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.Skein.Closure

lemma differential_eq_fderiv (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : differential (𝓡 3) (𝓡 3) φ p = fderiv ℝ φ p := by
  rw [differential, mfderiv_eq_fderiv]

/-- The standard orientation is the one in which the standard frame has positive determinant. -/
lemma isPositiveFrame_std (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :
    IsPositiveFrame ((standardOrientation 3).orient x) (fun i => v (Fin.cast h i)) ↔
      0 < Matrix.det (Matrix.of fun i j => v j i) := by
  rw [show (standardOrientation 3).orient x = euclideanOrientation 3 from rfl, euclideanOrientation,
    Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply]
  refine Iff.of_eq (congrArg (fun M => 0 < Matrix.det M) ?_)
  ext i j
  simp [Basis.toMatrix_apply]

/-- An affine map carries the standard frame to a positive frame if its determinant is positive. -/
lemma isPositiveFrame_affine (c : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < Matrix.det (Matrix.of fun i j => L (EuclideanSpace.single j 1) i))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) (p : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame ((standardOrientation 3).orient (c + L p)) fun i =>
      differential (𝓡 3) (𝓡 3) (fun q => c + L q) p
        (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  have hd : ∀ v, differential (𝓡 3) (𝓡 3) (fun q => c + L q) p v = L v := fun v => by
    rw [differential_eq_fderiv, (L.hasFDerivAt.const_add c).fderiv]
    rfl
  exact (isPositiveFrame_std _ (fun j => differential (𝓡 3) (𝓡 3) (fun q => c + L q) p
    (EuclideanSpace.single j (1 : ℝ))) h).2 (by simpa only [hd] using hdet)

/-- The identity carries the standard frame to a positive frame. -/
lemma isPositiveFrame_id (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (p : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame ((standardOrientation 3).orient (id p)) fun i =>
      differential (𝓡 3) (𝓡 3) id p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  have h' := isPositiveFrame_affine 0 (.refl ℝ _) (by simp [Matrix.det_fin_three]) h p
  rw [show (fun q : EuclideanSpace ℝ (Fin 3) => 0 + ContinuousLinearEquiv.refl ℝ _ q) = id by
    funext q; simp] at h'
  simpa using h'

/-- All framing vectors of the link are vertical. -/
def IsVertical (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ i t, L.band i t = lift (L.band i t).proj

lemma IsVertical.support {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsVertical L) :
    L.support = lift '' L.image := by
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨_, L.proj_band_mem_image i t, (h i t).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact Set.mem_iUnion.2 ⟨i, t, h i t⟩

lemma proj_image_lift (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Bundle.TotalSpace.proj '' (lift '' S) = S := by
  rw [Set.image_image]
  exact Set.image_id' S

lemma isVertical_kink : IsVertical kink := fun _ _ => rfl

lemma isVertical_oneCircle : IsVertical oneCircle := fun _ _ => rfl

lemma isVertical_twoCircles : IsVertical twoCircles := fun _ _ => rfl

/-- The linear part of a coordinate window: `(x, y, z)` goes to `(u, w) = (8x, 8y)` at height `z`.
-/
def windowLinear : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => pt (8 * p 0) (8 * p 1) (p 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[(p 0 - p 1) / 8, (p 0 + p 1) / 8, p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

/-- The window with centre `(u, w) = (a, 0)`. -/
def window (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt a 0 0 + windowLinear p

lemma window_eq (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    window a p = pt (a + 8 * p 0) (8 * p 1) (p 2) := by
  show pt a 0 0 + pt (8 * p 0) (8 * p 1) (p 2) = _
  ext i; fin_cases i <;> simp <;> ring

/-- The window carries the standard frame to a positive frame. -/
lemma det_windowLinear_pos :
    0 < Matrix.det (Matrix.of fun i j => windowLinear (EuclideanSpace.single j 1) i) := by
  have h : ∀ j, windowLinear (EuclideanSpace.single j 1) =
      pt (8 * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0)
        (8 * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1)
        ((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2) := fun _ => rfl
  simp [Matrix.det_fin_three, h]
  norm_num

lemma windowLinear_single :
    windowLinear (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  show pt (8 * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0)
    (8 * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1)
    ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2) = _
  ext i; fin_cases i <;> simp

lemma image_circle (a δ : ℝ) : (circle a δ).image =
    {p | p 2 = 0 ∧ (p 0 - p 1 - a) ^ 2 + (p 0 + p 1) ^ 2 = 16} := by
  ext p
  rw [exists_pt p]
  generalize p 0 - p 1 = u, p 0 + p 1 = w, p 2 = z
  simp only [FramedLink.mem_image, Set.mem_ofPred_eq, pt_zero, pt_one, pt_two,
    show (u + w) / 2 - (w - u) / 2 = u by ring, show (u + w) / 2 + (w - u) / 2 = w by ring]
  constructor
  · rintro ⟨i, t, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := pt_eq_iff.1
      (h : pt (a + 4 * sn (t + δ)) (4 * cn (t + δ)) 0 = pt u w z)
    exact ⟨rfl, by linear_combination 16 * sn_sq_add_cn_sq (t + δ)⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := (u - a) / 4) (C := w / 4)
      (by linear_combination (1 / 16 : ℝ) * h)
    refine ⟨⟨0, Nat.one_pos⟩, t - δ,
      (pt_eq_iff.2 ⟨?_, ?_, rfl⟩ : pt (a + 4 * sn (t - δ + δ)) (4 * cn (t - δ + δ)) 0 = pt u w 0)⟩
    · rw [sub_add_cancel, hs]; ring
    · rw [sub_add_cancel, hc]; ring

lemma image_window_unknot (a δ : ℝ) :
    window a '' ({p | p 0 ^ 2 + p 1 ^ 2 = 1 / 4 ∧ p 2 = 0} ∩ modelBox) = (circle a δ).image := by
  rw [image_circle]
  ext p
  constructor
  · rintro ⟨q, ⟨⟨hq, hz⟩, -⟩, rfl⟩
    refine ⟨by simp [window_eq, hz], ?_⟩
    simp [window_eq]
    linear_combination 64 * hq
  · rintro ⟨hz, h⟩
    refine ⟨!₂[(p 0 - p 1 - a) / 8, (p 0 + p 1) / 8, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, ?_⟩
    · simp
      linear_combination (1 / 64 : ℝ) * h
    · have h1 : (p 0 - p 1 - a) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (p 0 + p 1)]
      have h2 : (p 0 + p 1) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (p 0 - p 1 - a)]
      fin_cases i <;> simp [abs_lt] <;> constructor <;> nlinarith
    · rw [window_eq, exists_pt p, hz]
      refine pt_eq_iff.2 ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma image_twoRound :
    twoRound.image = (circle 9 (-(1 / 4))).image ∪ (circle (-9) (1 / 4)).image := by
  ext p
  rw [Set.mem_union]
  simp only [FramedLink.mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    revert i
    exact Fin.forall_fin_two.2
      ⟨.inl ⟨⟨0, Nat.one_pos⟩, t, rfl⟩, .inr ⟨⟨0, Nat.one_pos⟩, t, rfl⟩⟩
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    · exact ⟨(0 : Fin 2), t, rfl⟩
    · exact ⟨(1 : Fin 2), t, rfl⟩

/-- A primitive sixth root of unity. -/
def hexRoot : ℂˣ := Units.mk0 ⟨1 / 2, √3 / 2⟩ fun h => by simpa using congrArg Complex.re h

lemma hexRoot_inv : ((hexRoot⁻¹ : ℂˣ) : ℂ) = ⟨1 / 2, -(√3 / 2)⟩ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine hexRoot.inv_eq_of_mul_eq_one_right ?_
  refine Complex.ext ?_ ?_ <;>
    simp only [hexRoot, Units.val_mk0, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im] <;>
    first | linear_combination (1 / 4 : ℝ) * h3 | ring

lemma hexRoot_add_inv : (hexRoot : ℂ) + ((hexRoot⁻¹ : ℂˣ) : ℂ) = 1 := by
  rw [hexRoot_inv]; apply Complex.ext <;> simp [hexRoot]
  norm_num

lemma hexRoot_sq_add_inv : (hexRoot : ℂ) ^ 2 + ((hexRoot⁻¹ : ℂˣ) : ℂ) ^ 2 = -1 := by
  linear_combination ((hexRoot : ℂ) + ((hexRoot⁻¹ : ℂˣ) : ℂ) + 1) * hexRoot_add_inv -
    2 * hexRoot.mul_inv

end Canon.Skein.Closure
