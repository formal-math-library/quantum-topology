/-
Relative Spin^c structures of a sutured manifold.
-/
import Canon.Sutured.Basic

/-!
# `Spin^c` structures of a sutured manifold

On the boundary of a sutured manifold there is a preferred kind of nowhere vanishing vector field:
into `M` on `R₋`, out of `M` on `R₊`, and upwards in the annuli.  A `Spin^c` structure is a
class of continuous nowhere vanishing fields on `M` of this kind, two being equal when they are
homotopic, through fields of this kind, away from a point.

## Main definitions

* `Sutured.SuturedManifold.IsBoundaryCompatible γ v`: `v` is a field of this kind.
* `Sutured.SuturedManifold.Spinc γ`: the set `Spin^c(M, γ)`.
* `Sutured.SuturedManifold.Spinc.mk v hv`: the class of the field `v`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured.SuturedManifold

/-- The vector `v` is a positive multiple of `w`. -/
def IsPositiveMultiple {E : Type*} [AddCommGroup E] [Module ℝ E] (v w : E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ v = c • w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The tangent vector `v` at `x` satisfies the boundary condition of `(M, γ)`: on `R₋` off the
annuli it points into `M`, on `R₊` off the annuli it points out of `M`, and on an annulus it is a
positive multiple of the velocity of the coordinate that runs from `R₋` to `R₊`. -/
def IsBoundaryVector (x : M) (v : TangentSpace (𝓡∂ 3) x) : Prop :=
  (x ∈ γ.rPlus \ γ.annuli → Manifold.IsOutwardPointing (𝓡∂ 3) x v) ∧
    (x ∈ γ.rMinus \ γ.annuli → Manifold.IsOutwardPointing (𝓡∂ 3) x (-v)) ∧
    ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → γ.collar i (z, t) = x →
      IsPositiveMultiple (show EuclideanSpace ℝ (Fin 3) from v)
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ))

/-- The vector field `v` is continuous, has no zero and satisfies the boundary condition: along
`R₋` it points into `M`, along `R₊` out of it, and on the annuli it is the gradient of the height.
The notion is for sutured manifolds without tori, as balanced ones are; with tori no field has it.

See more: juhasz-holomorphic-discs-sutured p.14
Convention: on the annuli any positive multiple of the t-velocity of the collar is allowed, off the annuli any strictly transverse vector: a convex condition, so the source's contractible choice of v₀; if γ has tori, outside the source's balanced case, no field is compatible. -/
def IsBoundaryCompatible (v : ∀ x : M, TangentSpace (𝓡∂ 3) x) : Prop :=
  Continuous (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) M)) ∧ (∀ x, v x ≠ 0) ∧
    (∀ x, γ.IsBoundaryVector x (v x)) ∧ γ.tori = ∅

/-- Two fields are homologous: for every interior point `x`, on the component of `x` with `x`
removed they are joined by a homotopy of fields without zeros that keep the boundary condition. -/
def AreHomologousFields (u v : ∀ x : M, TangentSpace (𝓡∂ 3) x) : Prop :=
  ∀ x ∈ (𝓡∂ 3).interior M, ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ (connectedComponent x \ {x})) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x},
      F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
    ∀ y ∈ connectedComponent x \ {x}, F 0 y = u y ∧ F 1 y = v y

/-- The set `Spin^c(M, γ)` of homology classes of nowhere vanishing vector fields with the
boundary condition of `(M, γ)`.

See more: juhasz-holomorphic-discs-sutured p.14
Convention: M may be disconnected; homologous means homotopic, keeping the boundary condition, on each component minus any one interior point, the same as outside an open ball in it; meant for sutured manifolds without tori, as balanced ones are: with tori the set is empty. -/
def Spinc : Type _ :=
  Quot fun u v : {v : ∀ x : M, TangentSpace (𝓡∂ 3) x // γ.IsBoundaryCompatible v} =>
    γ.AreHomologousFields u.1 v.1

/-- The `Spin^c` structure given by a vector field with the boundary condition.

See more: juhasz-holomorphic-discs-sutured p.14 -/
def Spinc.mk (v : ∀ x : M, TangentSpace (𝓡∂ 3) x) (hv : γ.IsBoundaryCompatible v) : γ.Spinc :=
  Quot.mk _ ⟨v, hv⟩

end Sutured.SuturedManifold
