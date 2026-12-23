import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Gauss map of a level set

A regular level set of a function on a Euclidean space is a hypersurface, and the function singles
out one of the two unit normal vectors at each of its points.

## Main definition

* `Published2.NormalGaussMap.unitNormal f h`: the Gauss map of a level set of `f`.
-/

open scoped Gradient

namespace Published2.NormalGaussMap

/-- The **Gauss map** of a hypersurface that is given as a regular level set `f x = a` of a function
`f` on a Euclidean space. It sends a point of the hypersurface to the unit normal vector there that
points to the side on which `f` is larger: the gradient of `f`, divided by its length.

See more: standard textbooks
Convention: the sign of the normal vectors is that of the gradient; the gradient does not vanish on the level set. -/
noncomputable def unitNormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (f : V → ℝ) {a : ℝ} (h : ∀ x, f x = a → ∇ f x ≠ 0) (x : f ⁻¹' {a}) :
    Metric.sphere (0 : V) 1 :=
  ⟨‖∇ f (x : V)‖⁻¹ • ∇ f (x : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (h x x.2))⟩

end Published2.NormalGaussMap
