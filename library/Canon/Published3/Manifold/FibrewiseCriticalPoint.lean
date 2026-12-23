/-
Critical points of a function along the fibres of a map.
-/
import Canon.Manifold.Morse

/-!
# Fibrewise critical points

A function on the total space of a submersion `π` is a family of functions, one on each fibre.  Its
fibrewise critical points are the critical points of the members of this family.

## Main definition

* `Published3.IsFibrewiseCriticalPoint`: the differential of the function vanishes along the fibre.
-/

open scoped Manifold

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {T : Type*} [TopologicalSpace T] [ChartedSpace G T]

/-- The point `y` is a **fibrewise critical point** of `ψ : Y → ℝ` for the map `π : Y → T`: both are
differentiable at `y`, and the differential of `ψ` is zero on the kernel of that of `π`.  For a
submersion `π` this kernel is the tangent space of the fibre through `y`.

See more: seidel-smith-link-invariant-symplectic p.21
Convention: `π` is a map of real manifolds, meant to be a submersion; in the source it is holomorphic. Where it is not submersive the kernel may be larger than the tangent space of the fibre. -/
def IsFibrewiseCriticalPoint (π : Y → T) (ψ : Y → ℝ) (y : Y) : Prop :=
  MDifferentiableAt I J π y ∧ MDifferentiableAt I 𝓘(ℝ, ℝ) ψ y ∧
    ∀ v : TangentSpace I y, mfderiv I J π y v = 0 → mfderiv I 𝓘(ℝ, ℝ) ψ y v = 0

end Published3
