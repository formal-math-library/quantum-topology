import Canon.Published3.Manifold.CornerSmoothing
import Canon.Lemmas.Links3.Manifold.QuarterPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the smoothing of corners

* The homeomorphism `(u, v) ↦ (2 u v, v² - u²)` of the quarter plane onto the half plane smooths the
  corner. In polar coordinates it doubles the angle.
* The smoothed corners are determined by the homeomorphism: they are the points at which it is no
  local diffeomorphism. So a diffeomorphism smooths nothing, and the identity of the quarter plane
  does not smooth its corner.
-/

namespace Published3.CornerSmoothingSanity

open Topology Set
open scoped Manifold ContDiff
open QuarterPlane

/-- In polar coordinates the homeomorphism `square` doubles the angle: the ray at the angle `θ` to
the first edge goes to the ray at the angle `2 θ` to the negative half of the boundary line. -/
theorem square_polar {r θ : ℝ} (p : EuclideanQuadrant 2)
    (hp : p.1 = !₂[r * Real.cos θ, r * Real.sin θ]) :
    (square p).1 = r ^ 2 • !₂[Real.sin (2 * θ), -Real.cos (2 * θ)] := by
  change !₂[2 * p.1 0 * p.1 1, p.1 1 * p.1 1 - p.1 0 * p.1 0] = _
  ext i
  rw [hp, Real.sin_two_mul, Real.cos_two_mul']
  fin_cases i <;> simp <;> ring

/-- The homeomorphism `(u, v) ↦ (2 u v, v² - u²)` of the quarter plane onto the half plane smooths
the corner. -/
theorem quarterPlane :
    SmoothsCorners (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) {0} square where
  isLocalDiffeomorphAt _ hx := isLocalDiffeomorphAt_square hx
  exists_coordinates x hx := ⟨id, id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, hx,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph _,
    .of_forall fun _ => ⟨1, one_pos, (one_smul _ _).symm⟩⟩

section General

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace G Y]

/-- The corners that a homeomorphism smooths are the points at which it is no local
diffeomorphism. -/
theorem mem_iff {C : Set X} {h : X ≃ₜ Y} (hC : SmoothsCorners I J C h) (x : X) :
    x ∈ C ↔ ¬ IsLocalDiffeomorphAt I J ∞ h x := by
  refine ⟨fun hx hd => ?_, fun hd => by_contra fun hx => hd (hC.isLocalDiffeomorphAt x hx)⟩
  obtain ⟨φ, ψ, hφ, hφx, hψ, hev⟩ := hC.exists_coordinates x hx
  have h0 : hφ.localInverse 0 = x :=
    hφx ▸ hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hα : IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2) I ∞ hφ.localInverse 0 :=
    hφx ▸ hφ.localInverse_isLocalDiffeomorphAt
  have hψd : IsLocalDiffeomorphAt I (𝓡∂ 2) ∞ (ψ ∘ h) (hφ.localInverse 0) := by
    rw [h0]
    exact hd.comp (K := 𝓡∂ 2) _ hψ
  refine not_isLocalDiffeomorphAt (g := (ψ ∘ h) ∘ hφ.localInverse) ?_ (hα.comp (K := 𝓡∂ 2) _ hψd)
  have hto := hα.contMDiffAt.continuousAt.tendsto
  rw [h0] at hto
  filter_upwards [hto.eventually hev, hφx ▸ hφ.localInverse_eventuallyEq_right] with z hz hz' h1
  obtain ⟨c, -, hc⟩ := hz
  have hz'' : φ (hφ.localInverse z) = z := hz'
  rw [hz''] at hc
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc).trans (by simp [mul_assoc, h1])

/-- The usual way to smooth corners: away from them the homeomorphism is a diffeomorphism, and near
them it is `(r, θ) ↦ (r, 2 θ)` in polar coordinates, where the angle in the half plane is measured
from the negative half of the boundary line. -/
theorem of_polar {C : Set X} {h : X ≃ₜ Y} (hd : ∀ x ∉ C, IsLocalDiffeomorphAt I J ∞ h x)
    (hC : ∀ x ∈ C, ∃ (φ : X → EuclideanQuadrant 2) (ψ : Y → EuclideanHalfSpace 2),
      IsLocalDiffeomorphAt I (modelWithCornersEuclideanQuadrant 2) ∞ φ x ∧ φ x = 0 ∧
        IsLocalDiffeomorphAt J (𝓡∂ 2) ∞ ψ (h x) ∧
          ∀ᶠ y in 𝓝 x, ∃ r θ : ℝ, 0 ≤ r ∧ (φ y).1 = r • !₂[Real.cos θ, Real.sin θ] ∧
            (ψ (h y)).1 = r • !₂[Real.sin (2 * θ), -Real.cos (2 * θ)]) :
    SmoothsCorners I J C h where
  isLocalDiffeomorphAt := hd
  exists_coordinates x hx := by
    obtain ⟨φ, ψ, hφ, hφx, hψ, hev⟩ := hC x hx
    refine ⟨φ, ψ, hφ, hφx, hψ, hev.mono fun y ⟨r, θ, hr, h1, h2⟩ => ?_⟩
    rw [h1, h2, Real.sin_two_mul, Real.cos_two_mul']
    rcases hr.eq_or_lt with rfl | hr
    · refine ⟨1, one_pos, ?_⟩
      ext i
      fin_cases i <;> simp
    · refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
      ext i
      fin_cases i <;> simp <;> field_simp

/-- A homeomorphism that smooths no corner is a diffeomorphism. -/
theorem empty_iff {h : X ≃ₜ Y} : SmoothsCorners I J ∅ h ↔ IsLocalDiffeomorph I J ∞ h :=
  ⟨fun hC x => hC.isLocalDiffeomorphAt x (notMem_empty x), fun hd =>
    ⟨fun x _ => hd x, fun _ hx => hx.elim⟩⟩

end General

/-- The homeomorphism `(u, v) ↦ (2 u v, v² - u²)` is smooth, and yet it does smooth a corner: its
inverse is not smooth at zero. -/
theorem not_empty_square : ¬ SmoothsCorners (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∅ square :=
  fun h => not_isLocalDiffeomorphAt_square (empty_iff.1 h 0)

/-- The identity of the quarter plane does not smooth the corner. -/
theorem not_refl : ¬ SmoothsCorners (modelWithCornersEuclideanQuadrant 2)
    (modelWithCornersEuclideanQuadrant 2) {0} (Homeomorph.refl (EuclideanQuadrant 2)) := fun h =>
  (mem_iff h 0).1 rfl ((Diffeomorph.refl _ _ _).isLocalDiffeomorph 0)

end Published3.CornerSmoothingSanity
