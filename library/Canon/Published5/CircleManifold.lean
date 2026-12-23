import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Published5.ManifoldSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.FiberBundle.Constructions

/-!
# The framed circle as a closed manifold of the plane

The circle of radius `r > 0` around the origin of the plane, with the framing that sends the tangent
vector `v` at `x` to the number `x₀ v₁ - x₁ v₀`, is a compact manifold with a tangential structure.
-/

open Bundle HigherBord Set
open scoped ContDiff

noncomputable section

namespace Published5

/-- The equation `|x|² - r²` of the circle of radius `r`. -/
def circleEquation (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) : ℝ :=
  ‖x‖ ^ 2 - r ^ 2

theorem hasFDerivAt_circleEquation (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (circleEquation r) (.pi fun _ => 2 • innerSL ℝ x) x :=
  hasFDerivAt_pi.2 fun _ => (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const _

variable {r : ℝ} (hr : 0 < r)

include hr in
/-- It is an equation of the circle at each point of the circle. -/
theorem isLocalEquation_circleEquation {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r) :
    IsLocalEquation {x | ‖x‖ = r} x (circleEquation r) := by
  refine ⟨contDiff_pi.2 fun _ => (contDiff_norm_sq ℝ).sub contDiff_const, fun y =>
    ⟨(y 0 / (2 * r ^ 2)) • x, ?_⟩, univ, isOpen_univ, trivial, ?_⟩
  · rw [(hasFDerivAt_circleEquation r x).fderiv]
    ext i
    simp [Subsingleton.elim i 0, hx]
    field_simp
  · ext y
    simp [circleEquation, funext_iff, sub_eq_zero, pow_left_inj₀ (norm_nonneg y) hr.le]

include hr in
/-- The tangent vectors at a point `x` of the circle are orthogonal to `x`. -/
theorem mem_tangentSpace_circle {x v : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r) :
    v ∈ tangentSpace {x | ‖x‖ = r} x ↔ x 0 * v 0 + x 1 * v 1 = 0 := by
  rw [tangentSpace_eq_ker (isLocalEquation_circleEquation hr hx) hx, LinearMap.mem_ker,
    (hasFDerivAt_circleEquation r x).fderiv]
  simp [funext_iff, PiLp.inner_apply, mul_comm, ← mul_add]

/-- The **framed circle** of radius `r` in the plane. -/
def ManifoldSpace.circle : ManifoldSpace ℝ (Trivial Unit ℝ) 1 (EuclideanSpace ℝ (Fin 2)) where
  manifold := ⟨{x | ‖x‖ = r}, subset_univ _, by
    simpa using (isClosed_eq continuous_norm continuous_const).closure_subset, fun x hx =>
      ⟨1, circleEquation r, by simp, isLocalEquation_circleEquation hr hx⟩⟩
  toFun q := ⟨(), q.1.1 0 * q.1.2 1 - q.1.1 1 * q.1.2 0⟩
  continuous_toFun := (Trivial.isInducing_toProd Unit ℝ).continuous_iff.2
    (continuous_const.prodMk (by fun_prop))
  exists_linearEquiv := by
    rintro ⟨x, hx⟩
    have hr2 : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
      rw [← show ‖x‖ = r from hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hr0 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun v => x 0 * v 1 - x 1 * v 0
        map_add' := fun v w => by simp; ring
        map_smul' := fun c v => by simp; ring }
    refine ⟨(), .ofBijective (f.domRestrict _) ⟨?_, fun c => ?_⟩, fun v => rfl⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
      have h1 := (mem_tangentSpace_circle hr hx).1 v.2
      have h2 : x 0 * v.1 1 - x 1 * v.1 0 = 0 := hv
      ext i
      fin_cases i
      · have : r ^ 2 * v.1 0 = 0 := by rw [← hr2]; linear_combination x 0 * h1 - x 1 * h2
        exact (mul_eq_zero.1 this).resolve_left hr0
      · have : r ^ 2 * v.1 1 = 0 := by rw [← hr2]; linear_combination x 1 * h1 + x 0 * h2
        exact (mul_eq_zero.1 this).resolve_left hr0
    · refine ⟨⟨!₂[-(c / r ^ 2 * x 1), c / r ^ 2 * x 0],
        (mem_tangentSpace_circle hr hx).2 (by simp; ring)⟩, ?_⟩
      change x 0 * (c / r ^ 2 * x 0) - x 1 * -(c / r ^ 2 * x 1) = c
      field_simp
      linear_combination c * hr2

end Published5
