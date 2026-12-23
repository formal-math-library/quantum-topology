import Canon.Manifold3.TorusBundle
import Canon.Published2.TorusBundle.Shear
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests of the shears of the torus

Shears compose as their profiles multiply, and a shear fixes the circles at which its profile is
`1`. The shear whose profile is the identity is the linear map of the transvection `(1, 1; 0, 1)`,
the monodromy of a torus bundle. A Dehn twist along an annulus parallel to the first factor is a
shear.
-/

namespace Published2.TorusBundle.ShearSanity

open scoped MatrixGroups
open Topology

/-- The product of the profiles gives the composite of the shears. -/
theorem shear_mul (τ σ : C(Circle, Circle)) : shear (τ * σ) = shear τ * shear σ :=
  Homeomorph.ext fun p ↦ Prod.ext (by simp [shear, mul_left_comm, mul_comm]) rfl

/-- The powers of the profile give the powers of the shear. -/
theorem shear_zpow (τ : C(Circle, Circle)) (e : ℤ) : shear (τ ^ e) = shear τ ^ e :=
  map_zpow (MonoidHom.mk' shear shear_mul) τ e

/-- A circle on which the profile is `1` is fixed. -/
theorem shear_eq_self {τ : C(Circle, Circle)} {y : Circle} (hy : τ y = 1) (x : Circle) :
    shear τ (x, y) = (x, y) :=
  Prod.ext (by simp [shear, hy]) rfl

/-- The shear with the identity as its profile is the linear map of the matrix `(1, 1; 0, 1)`. -/
theorem shear_id (p : Circle × Circle) :
    shear (.id Circle) p = Manifold3.torusAutomorphism ⟨!![1, 1; 0, 1], by simp⟩ p := by
  change _ = Torus.linMap 1 1 0 1 p
  simp [shear, Torus.linMap]

/-- The Dehn twist along the annulus `S¹ × a(ℝ)`, for an open arc `a` of the second factor, is the
shear whose profile turns once around the circle between `a(0)` and `a(1)` and is `1` elsewhere. -/
theorem dehnTwist_eq_shear {a : ℝ → Circle} {τ : C(Circle, Circle)}
    (ha : IsOpenEmbedding fun p : UnitAddCircle × ℝ ↦ (p.1.toCircle, a p.2))
    (hτ : ∀ t, τ (a t) = Circle.exp (2 * Real.pi * max 0 (min t 1)))
    (hτ' : ∀ y ∉ Set.range a, τ y = 1) : Homeomorph.dehnTwist ha = shear τ := by
  refine Homeomorph.ext fun p ↦ ?_
  by_cases hp : p ∈ Set.range fun p : UnitAddCircle × ℝ ↦ (p.1.toCircle, a p.2)
  · obtain ⟨⟨θ, t⟩, rfl⟩ := hp
    refine (ha.injective.extend_apply _ _ _).trans (Prod.ext ?_ rfl)
    change (θ + ((max 0 (min t 1) : ℝ) : UnitAddCircle)).toCircle = θ.toCircle * τ (a t)
    rw [hτ, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, div_one]
  · refine (Function.extend_apply' _ _ _ hp).trans (shear_eq_self (hτ' _ fun h ↦ hp ?_) _).symm
    obtain ⟨t, ht⟩ := h
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective p.1
    exact ⟨(θ, t), Prod.ext ((AddCircle.homeomorphCircle_apply _ θ).symm.trans hθ) ht⟩

end Published2.TorusBundle.ShearSanity
