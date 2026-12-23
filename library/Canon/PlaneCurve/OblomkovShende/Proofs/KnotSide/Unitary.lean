/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Rotation

/-!
# Unitary coordinates give equivalent links

The unitary group of `ℂ²` is connected: the unit vector `w` is joined to `(0, 1)` along unit
vectors, and the first coordinate is turned by half a turn on the way.  So a link of the sphere
and its image in other unitary coordinates are equivalent.

## Main results

* `SkeinStructure.PlaneCurve.equivalent_of_rotate`
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Complex

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

/-- The pair of complex coordinates of a point of `ℝ⁴`, as a linear map. -/
def complexPair : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ where
  toFun p := (complexCoords p 0, complexCoords p 1)
  map_add' p p' := toReal_injective (by simp only [map_add, toReal_complexCoords])
  map_smul' r p := toReal_injective (by
    simp only [map_smul, toReal_complexCoords, RingHom.id_apply])

/-- Unit vectors from `(0, 1)` at time `0` to `w` at time `1`. -/
def unitPath (w : ℂ × ℂ) (u : ℝ) : ℂ × ℂ :=
  (((Real.sin (u * Real.arccos ‖w.2‖) : ℝ) : ℂ) * exp ((arg w.1 : ℂ) * I),
    ((Real.cos (u * Real.arccos ‖w.2‖) : ℝ) : ℂ) * exp (((u * arg w.2 : ℝ) : ℂ) * I))

/-- The path consists of unit vectors. -/
theorem unitPath_spec (w : ℂ × ℂ) (u : ℝ) :
    ‖(unitPath w u).1‖ ^ 2 + ‖(unitPath w u).2‖ ^ 2 = 1 := by
  simp only [unitPath, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

/-- A link of the sphere is equivalent to its image under a unitary change of coordinates. -/
theorem equivalent_of_rotate {k : ℕ} {w : ℂ × ℂ} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    (L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (h : ∀ i t, (L' i t : EuclideanSpace ℝ (Fin 4)) =
      toReal (rotate w (complexCoords (L i t : EuclideanSpace ℝ (Fin 4)) 0,
        complexCoords (L i t : EuclideanSpace ℝ (Fin 4)) 1))) :
    L'.Equivalent L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set c : ℝ → ℂ := fun u => exp ((((1 - u) * Real.pi : ℝ) : ℂ) * I)
  let f : ℝ → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := fun u =>
    (toReal.comp ((rotate (unitPath w u)).restrictScalars ℝ)).toLinearMap.comp
      (((LinearMap.mulLeft ℝ (c u)).prodMap LinearMap.id).comp complexPair)
  have hnorm : ∀ u p, ‖f u p‖ = ‖p‖ := fun u p => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_sq_complexCoords p]
    show ‖toReal (rotate (unitPath w u) (c u * complexCoords p 0, complexCoords p 1))‖ ^ 2 = _
    rw [norm_toReal_sq, herm_rotate (unitPath_spec w u)]
    have hc : conj (c u) * c u = 1 := by
      rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
      simp
    refine congrArg Complex.re ?_
    simp only [herm, map_mul]
    linear_combination (conj (complexCoords p 0) * complexCoords p 0) * hc
  let R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := fun u =>
    ({ f u with norm_map' := hnorm u } : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] _).toLinearIsometryEquiv
      rfl
  have hR : ∀ u p, R u p =
      toReal (rotate (unitPath w u) (c u * complexCoords p 0, complexCoords p 1)) := fun u p => rfl
  have hsin : Real.sin (Real.arccos ‖w.2‖) = ‖w.1‖ := by
    rw [Real.sin_arccos, show (1 : ℝ) - ‖w.2‖ ^ 2 = ‖w.1‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  have hcos : Real.cos (Real.arccos ‖w.2‖) = ‖w.2‖ :=
    Real.cos_arccos (by linarith [norm_nonneg w.2])
      (by nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖])
  have hw1 : unitPath w 1 = w := by
    simp [unitPath, hsin, hcos, Complex.norm_mul_exp_arg_mul_I]
  have hw0 : unitPath w 0 = (0, 1) := by simp [unitPath]
  have hR0 : R 0 = LinearIsometryEquiv.refl ℝ _ := LinearIsometryEquiv.ext fun p => by
    rw [hR, hw0, rotate_apply]
    simp [c, Complex.exp_pi_mul_I, toReal_complexCoords]
  have hcd : ContDiff ℝ ∞ c :=
    (((ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)).mul
      contDiff_const)).cexp
  have hwd : ContDiff ℝ ∞ (unitPath w) := by
    have hu : ContDiff ℝ ∞ fun u : ℝ => u * Real.arccos ‖w.2‖ := contDiff_id.mul contDiff_const
    exact ((ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hu)).mul contDiff_const).prodMk
      ((ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hu)).mul
        ((ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const).cexp)
  have hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2 := by
    simp only [hR, rotate_apply]
    have hp := (LinearMap.toContinuousLinearMap complexPair).contDiff (𝕜 := ℝ) (n := ∞)
    have hX : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => complexCoords q.2 0 :=
      contDiff_fst.comp (hp.comp contDiff_snd)
    have hY : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => complexCoords q.2 1 :=
      contDiff_snd.comp (hp.comp contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (unitPath w q.1).1 :=
      contDiff_fst.comp (hwd.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (unitPath w q.1).2 :=
      contDiff_snd.comp (hwd.comp contDiff_fst)
    have hcX := (hcd.comp contDiff_fst).mul hX
    have hconj := conjCLE.toContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    exact toReal.contDiff.comp ((((hconj.comp h2).neg.mul hcX).add (h1.mul hY)).prodMk
      (((hconj.comp h1).mul hcX).add (h2.mul hY)))
  have hL' : L' = L.rotate (R 1) := by
    ext i t
    rw [h, Knot.Link.coe_rotate_apply, hR, hw1]
    simp [c]
  rw [hL']
  exact (Knot.Link.isotopic_rotate_of_path L hR0 hRs).symm.equivalent

end SkeinStructure.PlaneCurve
