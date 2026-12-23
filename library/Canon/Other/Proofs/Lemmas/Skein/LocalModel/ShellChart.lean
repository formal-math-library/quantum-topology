import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Charts of a shell by stereographic coordinates

The cube of the local models is mapped onto a window of a spherical shell about the origin of
space: two axes are stereographic coordinates of the sphere from a pole and the third moves along
the radius. Seen from the opposite pole the same window is such a window with inverted
coordinates, in which a round circle about the first pole bounds a disc.

## Main definitions

* `Canon.Skein.Shell.capPoint`, `Canon.Skein.Shell.shellMap`

## Main results

* `Canon.Skein.Shell.isPositiveEmbedding_shellMap`
* `Canon.Skein.Shell.exists_turn`
* `Canon.Skein.Shell.capPoint_inversion`
-/

noncomputable section

open Set Function Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Shell

open LineKink (Space hasDerivAt_of_coords)

/-- The point of the unit sphere with stereographic coordinates `(a, b)`, at the scale `c`, from
the pole on the negative third axis. -/
def capPoint (c a b : ℝ) : Space :=
  !₂[2 * c * a / (a ^ 2 + b ^ 2 + c ^ 2), 2 * c * b / (a ^ 2 + b ^ 2 + c ^ 2),
    (c ^ 2 - a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2 + c ^ 2)]

variable {c : ℝ}

lemma den_pos (hc : 0 < c) (a b : ℝ) : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by positivity

lemma norm_capPoint (hc : 0 < c) (a b : ℝ) : ‖capPoint c a b‖ = 1 := by
  have hd := (den_pos hc a b).ne'
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [capPoint]
  field_simp
  simp only [sq_abs]
  ring

/-- The third coordinate of a point of the sphere is not minus one. -/
lemma one_add_capPoint_pos (hc : 0 < c) (a b : ℝ) : 0 < 1 + capPoint c a b 2 := by
  have hd := den_pos hc a b
  have e : 1 + capPoint c a b 2 = 2 * c ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) := by
    simp [capPoint]
    field_simp
    ring
  rw [e]
  positivity

/-- The stereographic coordinates of a point of the sphere. -/
lemma capPoint_coord (hc : 0 < c) (a b : ℝ) :
    c * capPoint c a b 0 / (1 + capPoint c a b 2) = a ∧
      c * capPoint c a b 1 / (1 + capPoint c a b 2) = b := by
  have hd := (den_pos hc a b).ne'
  have h1 := (one_add_capPoint_pos hc a b).ne'
  constructor <;>
  · rw [div_eq_iff h1]
    simp [capPoint]
    field_simp
    ring

/-- Every point of the unit sphere but the pole has stereographic coordinates. -/
lemma capPoint_of_norm_one (hc : 0 < c) {y : Space} (hy : ‖y‖ = 1) (h2 : y 2 ≠ -1) :
    capPoint c (c * y 0 / (1 + y 2)) (c * y 1 / (1 + y 2)) = y := by
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq y
    rw [hy, Fin.sum_univ_three] at h
    simpa using h.symm
  have h1 : (1 : ℝ) + y 2 ≠ 0 := fun h => h2 (by linarith)
  have hden : (c * y 0 / (1 + y 2)) ^ 2 + (c * y 1 / (1 + y 2)) ^ 2 + c ^ 2 =
      2 * c ^ 2 / (1 + y 2) := by
    field_simp
    nlinarith [hsum]
  ext i
  fin_cases i <;> simp only [capPoint] <;> simp [hden] <;>
    field_simp
  nlinarith [hsum]

/-- In the coordinates from the other pole a point is given by inverted coordinates. -/
lemma capPoint_inversion {K a b : ℝ} (hc : 0 < c) (hK : 0 < K) (h : a ^ 2 + b ^ 2 ≠ 0) :
    capPoint c (K * b / (a ^ 2 + b ^ 2)) (K * a / (a ^ 2 + b ^ 2)) =
      !₂[capPoint (K / c) a b 1, capPoint (K / c) a b 0, -(capPoint (K / c) a b 2)] := by
  have h1 : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have h2 : a ^ 2 + b ^ 2 + (K / c) ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [capPoint] <;> field_simp <;> ring

/-- A window of a shell: stereographic coordinates on two axes and the radius, from `s` with
steps of `ε`, on the third, turned by an isometry. -/
def shellMap (O : Space ≃ₗᵢ[ℝ] Space) (c s ε : ℝ) (p : Space) : Space :=
  (s + ε * Torus.squash (p 2)) • O (capPoint c (Torus.squash (p 0)) (Torus.squash (p 1)))

variable {O : Space ≃ₗᵢ[ℝ] Space} {s ε : ℝ}

lemma shellMap_of_mem {p : Space} (hp : p ∈ modelBox) :
    shellMap O c s ε p = (s + ε * p 2) • O (capPoint c (p 0) (p 1)) := by
  simp [shellMap, Torus.squash_eq_self (hp _).le]

/-- The radius stays positive. -/
lemma radius_pos (hε : 0 < ε) (hs : 3 * ε ≤ s) (t : ℝ) : 0 < s + ε * Torus.squash t := by
  have := abs_lt.1 (Torus.squash_abs_lt t)
  nlinarith

lemma norm_shellMap (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s) (p : Space) :
    ‖shellMap O c s ε p‖ = s + ε * Torus.squash (p 2) := by
  rw [shellMap, norm_smul, O.norm_map, norm_capPoint hc, mul_one, Real.norm_eq_abs,
    abs_of_pos (radius_pos hε hs _)]

lemma contDiff_shellMap (hc : 0 < c) : ContDiff ℝ ∞ (shellMap O c s ε) := by
  have hs : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space => Torus.squash (p j) := fun j =>
    Torus.contDiff_squash.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine (contDiff_const.add (contDiff_const.mul (hs 2))).smul (O.contDiff.comp ?_)
  have hden : ∀ p : Space,
      Torus.squash (p 0) ^ 2 + Torus.squash (p 1) ^ 2 + c ^ 2 ≠ 0 := fun p => (den_pos hc _ _).ne'
  refine contDiff_euclidean.2 fun i => ?_
  have hd := (((hs 0).pow 2).add ((hs 1).pow 2)).add (contDiff_const (c := c ^ 2))
  fin_cases i
  · exact ((contDiff_const.mul (hs 0)).div hd hden)
  · exact ((contDiff_const.mul (hs 1)).div hd hden)
  · exact (((contDiff_const.sub ((hs 0).pow 2)).sub ((hs 1).pow 2)).div hd hden)

/-- The untwisted window has the coordinates as a left inverse. -/
lemma coord_shellMap (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s) (p : Space) :
    (fun y : Space => !₂[c * y 0 / (‖y‖ + y 2), c * y 1 / (‖y‖ + y 2), (‖y‖ - s) / ε])
        (shellMap (.refl ℝ Space) c s ε p) =
      !₂[Torus.squash (p 0), Torus.squash (p 1), Torus.squash (p 2)] := by
  set a := Torus.squash (p 0)
  set b := Torus.squash (p 1)
  set r := s + ε * Torus.squash (p 2) with hr
  have hr0 : r ≠ 0 := (radius_pos hε hs _).ne'
  obtain ⟨h0, h1⟩ := capPoint_coord hc a b
  have hk : ∀ k, shellMap (.refl ℝ Space) c s ε p k = r * capPoint c a b k := fun k => by
    simp [shellMap, a, b, r]
  simp only [norm_shellMap (O := .refl ℝ Space) hc hε hs p, hk]
  rw [← hr]
  ext i
  fin_cases i
  · refine Eq.trans ?_ h0
    simp
    field_simp
  · refine Eq.trans ?_ h1
    simp
    field_simp
  · simp [hr, hε.ne']

lemma injective_shellMap (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s) :
    Injective (shellMap O c s ε) := by
  have h0 : Injective (shellMap (.refl ℝ Space) c s ε) := fun p q e => by
    have h : (!₂[Torus.squash (p 0), Torus.squash (p 1), Torus.squash (p 2)] : Space) =
        !₂[Torus.squash (q 0), Torus.squash (q 1), Torus.squash (q 2)] := by
      rw [← coord_shellMap hc hε hs p, ← coord_shellMap hc hε hs q, e]
    ext i
    have hi := congrArg (fun y : Space => y i) h
    fin_cases i <;> exact Torus.squash_injective (by simpa using hi)
  have e : shellMap O c s ε = O ∘ shellMap (.refl ℝ Space) c s ε := funext fun p => by
    simp [shellMap]
  rw [e]
  exact O.injective.comp h0

/-- The untwisted window is an immersion. -/
lemma injective_fderiv_shellMap_refl (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s) (p : Space) :
    Injective (fderiv ℝ (shellMap (.refl ℝ Space) c s ε) p) := by
  set y₀ := shellMap (.refl ℝ Space) c s ε p with hy₀
  set G : Space → Space :=
    fun y => !₂[c * y 0 / (‖y‖ + y 2), c * y 1 / (‖y‖ + y 2), (‖y‖ - s) / ε]
  have hnorm : ‖y₀‖ = s + ε * Torus.squash (p 2) := norm_shellMap hc hε hs p
  have hr := radius_pos hε hs (p 2)
  have hne : y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; linarith
  have hden : ‖y₀‖ + y₀ 2 ≠ 0 := by
    have := one_add_capPoint_pos hc (Torus.squash (p 0)) (Torus.squash (p 1))
    rw [hnorm, show y₀ 2 = (s + ε * Torus.squash (p 2)) *
      capPoint c (Torus.squash (p 0)) (Torus.squash (p 1)) 2 by simp [hy₀, shellMap]]
    nlinarith
  have hG : DifferentiableAt ℝ G y₀ := by
    have hn : DifferentiableAt ℝ (fun y : Space => ‖y‖) y₀ :=
      (differentiableAt_id).norm ℝ hne
    have hj : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Space => y j) y₀ := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have h0 : DifferentiableAt ℝ (fun y : Space => c * y 0 / (‖y‖ + y 2)) y₀ := by
      simp only [div_eq_mul_inv]
      exact ((hj 0).const_mul c).fun_mul ((hn.fun_add (hj 2)).fun_inv hden)
    have h1 : DifferentiableAt ℝ (fun y : Space => c * y 1 / (‖y‖ + y 2)) y₀ := by
      simp only [div_eq_mul_inv]
      exact ((hj 1).const_mul c).fun_mul ((hn.fun_add (hj 2)).fun_inv hden)
    have h2 : DifferentiableAt ℝ (fun y : Space => (‖y‖ - s) / ε) y₀ := by
      simp only [div_eq_mul_inv]
      exact (hn.sub_const s).mul_const _
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h0, h1, h2]
  have e : G ∘ shellMap (.refl ℝ Space) c s ε = boxMap 1 1 := funext fun q => by
    refine (coord_shellMap hc hε hs q).trans ?_
    simp [boxMap]
  refine Injective.of_comp (f := fderiv ℝ G y₀) ?_
  rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp p hG
    ((contDiff_shellMap hc).differentiable (by simp) p), e]
  exact (bijective_fderiv_boxMap one_ne_zero one_ne_zero p).injective

/-- The untwisted window keeps the orientation of space at the origin. -/
lemma preservesOrientationAt_shellMap_refl (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (shellMap (.refl ℝ Space) c s ε) 0 := by
  have hd : ∀ v : Space, fderiv ℝ (shellMap (.refl ℝ Space) c s ε) 0 v =
      !₂[2 * s / c * v 0, 2 * s / c * v 1, ε * v 2] := fun v => by
    refine (((contDiff_shellMap hc).differentiable (by simp)
      (0 : Space)).hasFDerivAt.hasLineDerivAt v).unique (hasDerivAt_of_coords fun i => ?_)
    have hsq : ∀ k : Fin 3, HasDerivAt (fun u : ℝ => Torus.squash (u * v k)) (v k) 0 := fun k => by
      have h1 : HasDerivAt Torus.squash 1 ((0 : ℝ) * v k) := by
        rw [zero_mul, ← Torus.deriv_squash_eq_one (x := (0 : ℝ)) (by norm_num)]
        exact (Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt
      exact (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v k))).congr_deriv
        (one_mul _ |>.trans (one_mul _))
    have z : ∀ k : Fin 3, Torus.squash ((0 : ℝ) * v k) = 0 := fun k => by
      rw [zero_mul, Torus.squash_eq_self (by norm_num)]
    have hden : HasDerivAt (fun u : ℝ => Torus.squash (u * v 0) ^ 2 + Torus.squash (u * v 1) ^ 2 +
        c ^ 2) 0 0 := by
      simpa [z, Torus.squash_eq_self (show |(0 : ℝ)| ≤ 1 by norm_num)] using
        (((hsq 0).fun_pow 2).fun_add ((hsq 1).fun_pow 2)).add_const (c ^ 2)
    have hr : HasDerivAt (fun u : ℝ => s + ε * Torus.squash (u * v 2)) (ε * v 2) 0 :=
      ((hsq 2).const_mul ε).const_add s
    have z0 : Torus.squash 0 = 0 := Torus.squash_eq_self (by norm_num)
    have hne : Torus.squash ((0 : ℝ) * v 0) ^ 2 + Torus.squash ((0 : ℝ) * v 1) ^ 2 + c ^ 2 ≠ 0 :=
      (den_pos hc _ _).ne'
    fin_cases i
    · have h := hr.mul (((hsq 0).const_mul (2 * c)).div hden hne)
      refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u => ?_)
      · simp [z0]; field_simp
      · simp [shellMap, capPoint]
    · have h := hr.mul (((hsq 1).const_mul (2 * c)).div hden hne)
      refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u => ?_)
      · simp [z0]; field_simp
      · simp [shellMap, capPoint]
    · have h := hr.mul ((((hasDerivAt_const (0 : ℝ) (c ^ 2)).fun_sub
        ((hsq 0).fun_pow 2)).fun_sub ((hsq 1).fun_pow 2)).div hden hne)
      refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u => ?_)
      · simp [z0]; field_simp
      · simp [shellMap, capPoint]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, hd, e]
  have hs0 : 0 < s := by linarith
  positivity

/-- A window of a shell, turned by a rotation, is a positive embedding of space. -/
theorem isPositiveEmbedding_shellMap (hc : 0 < c) (hε : 0 < ε) (hs : 3 * ε ≤ s)
    (hO : LinearMap.det O.toLinearEquiv.toLinearMap = 1) :
    IsPositiveEmbedding (standardOrientation 3) (shellMap O c s ε) := by
  have hsm := (contDiff_shellMap (O := .refl ℝ Space) (s := s) (ε := ε) hc).contMDiff
  have h0 : IsPositiveEmbedding (standardOrientation 3) (shellMap (.refl ℝ Space) c s ε) := by
    refine isPositiveEmbedding_of_isOrientationPreserving hsm
      (injective_shellMap hc hε hs) fun p => ?_
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hsm y).of_le (by simp)) (fun y _ => ?_) (mem_univ 0)
      (preservesOrientationAt_shellMap_refl hc hε hs) (mem_univ p)
    rw [show differential (𝓡 3) (𝓡 3) (shellMap (.refl ℝ Space) c s ε) y =
        fderiv ℝ (shellMap (.refl ℝ Space) c s ε) y from Closure.differential_eq_fderiv _ _]
    have hinj := injective_fderiv_shellMap_refl hc hε hs y
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (shellMap (.refl ℝ Space) c s ε) y).toLinearMap) hinj⟩
  have e : shellMap O c s ε = O ∘ shellMap (.refl ℝ Space) c s ε := funext fun p => by
    simp [shellMap]
  rw [e]
  refine h0.comp O.contDiff.contMDiff O.injective fun y => ?_
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show (differential (𝓡 3) (𝓡 3) O y).toLinearMap = O.toLinearEquiv.toLinearMap by
    rw [Closure.differential_eq_fderiv, show fderiv ℝ O y = _ from
      O.toContinuousLinearEquiv.hasFDerivAt.fderiv]
    rfl, hO]
  exact one_pos

/-- Some rotation sends the pole to a given point of the unit sphere. -/
theorem exists_turn {w₀ : Space} (hw₀ : ‖w₀‖ = 1) :
    ∃ O : Space ≃ₗᵢ[ℝ] Space, LinearMap.det O.toLinearEquiv.toLinearMap = 1 ∧
      O (!₂[0, 0, -1]) = w₀ := by
  set v : Space := !₂[0, 0, -1]
  by_cases h : v = w₀
  · exact ⟨.refl ℝ Space, by simp, h⟩
  have hv : ‖v‖ = ‖w₀‖ := by
    rw [hw₀, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [v]
  have hdet : ∀ w : Space, w ≠ 0 →
      LinearMap.det ((ℝ ∙ w)ᗮ.reflection).toLinearEquiv.toLinearMap = -1 := fun w hw => by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hw,
      pow_one]
  refine ⟨((ℝ ∙ (!₂[1, 0, 0] : Space))ᗮ.reflection).trans (ℝ ∙ (v - w₀))ᗮ.reflection, ?_, ?_⟩
  · have hne : (!₂[1, 0, 0] : Space) ≠ 0 := fun h => by
      simpa using congrArg (fun y : Space => y 0) h
    rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans, LinearMap.det_comp,
      hdet _ (sub_ne_zero.2 h), hdet _ hne]
    norm_num
  · have hv1 : v ∈ (ℝ ∙ (!₂[1, 0, 0] : Space))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
      simp [v]
    rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_mem_subspace_eq_self hv1,
      Submodule.reflection_sub hv]

end Canon.Skein.Shell
