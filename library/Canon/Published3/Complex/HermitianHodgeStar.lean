/-
The Hodge star of a positive form of type (1, 1) on a complex vector space.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Canon.Manifold.ComplexOrientation
import Canon.Manifold.HodgeStar

/-!
# The Hodge star of a Hermitian metric

A Hermitian metric on a complex vector space `V`, for instance on a tangent space of a complex
manifold, is given by its fundamental form `ω (u, v) = g (i u, v)`, where `g` is the real inner
product.  With the orientation of the complex structure it has a Hodge star.

## Main definition

* `Published3.IsHermitianHodgeStar ω S`: the linear map `S` of complex forms of degree `k` to forms
  of degree `l` is the Hodge star of the Hermitian metric with the fundamental form `ω`.
-/

open Module

noncomputable section

namespace Published3

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The linear map `S` from the complex alternating forms of degree `k` on the complex vector space
`V` to those of degree `l` is **the Hodge star of the fundamental form `ω`**: some complex linear
isomorphism of `V` with `ℂ^m` carries `ω` to the standard form `∑ⱼ dxⱼ ∧ dyⱼ` and `S` to the Hodge
star of `ℂ^m`, for the standard inner product and the orientation of the basis
`e₁, i e₁, …, e_m, i e_m`.  The isomorphism does not matter, and it exists exactly when `ω` is the
fundamental form of a Hermitian metric.

See more: standard notion (Viaclovsky, Math 245B, Topics in Differential Geometry (lecture notes, 2020), §9.2,
(9.16) and after (9.19); McMullen, Riemann Surfaces)
Convention: `ω (u, v) = g (i u, v)`, which on `ℂ` is the area form `dx ∧ dy`; the star is complex linear and is zero unless `k + l` is twice the complex dimension. -/
def IsHermitianHodgeStar {k l : ℕ} (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (S : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin l]→L[ℝ] ℂ)) : Prop :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℂ (Fin (finrank ℂ V))) = _) := ⟨rfl⟩
  ∃ φ : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)),
    (∀ u v : V, ω ![u, v] = (inner ℂ (φ u) (φ v)).im) ∧
      ∀ (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin l → V),
        S α v = (Manifold.complexRealBasis (finrank ℂ V)).orientation.hodgeStar l
          (α.compContinuousLinearMap (φ.symm.toContinuousLinearMap.restrictScalars ℝ)) (φ ∘ v)

end Published3

end
