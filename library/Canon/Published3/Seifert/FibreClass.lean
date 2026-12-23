/-
The fibres of a Seifert fibration as closed curves, and the class of a regular fibre.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Manifold3.FibredTube

/-!
# Fibres as closed curves

## Main definitions

* `Published3.Seifert.fibreLoop p q x`: the fibre of the fibred solid torus of type `(p, q)` through
  the point `x`, as a closed curve.
* `Published3.Seifert.coreLoop V`: the core of a fibred solid torus in a Seifert fibred space.
* `Published3.Seifert.boundaryFibre V`: a fibre on the boundary of a fibred solid torus.
* `Published3.Seifert.IsRegularFibreClass S g`: the element `g` of the fundamental group is
  represented by a regular fibre.
-/

open Manifold3

namespace Published3.Seifert

/-- The **fibre** of the fibred solid torus of type `(p, q)` through the point `x = (z, w)` of
`D² × S¹`, as the closed curve `θ ↦ (θ ^ p * z, θ ^ q * w)`, `θ` in the circle.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the fibres are the orbits of the action `θ • (z, w) = (θ ^ p * z, θ ^ q * w)` of the circle on `D² × S¹`, and the curve follows the acting `θ`; for coprime `p`, `q` it runs once around its fibre, but `|q|` times around the core `z = 0`. -/
noncomputable def fibreLoop (p q : ℤ) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    C(Circle, Metric.closedBall (0 : ℂ) 1 × Circle) where
  toFun θ := (⟨(θ ^ p : Circle) * (x.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, θ ^ q * x.2)
  continuous_toFun := by
    have h : Continuous fun θ : Circle => θ ^ p := continuous_zpow p
    exact (((continuous_subtype_val.comp h).mul continuous_const).subtype_mk _).prodMk
      ((continuous_zpow q).mul continuous_const)

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The **core** of a fibred solid torus in a Seifert fibred space, as a closed curve: the image of
`{0} × S¹`, run through once.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the direction is that of the circle factor of the parametrisation. -/
def coreLoop (V : S.FibredTube) : C(Circle, M) where
  toFun w := V.toFun (⟨0, Metric.mem_closedBall_self zero_le_one⟩, w)
  continuous_toFun := V.isClosedEmbedding.continuous.comp (by fun_prop)

/-- The **fibre on the boundary** of a fibred solid torus of type `(p, α)` in a Seifert fibred
space, as a closed curve: the image of the curve `θ ↦ (θ ^ p, θ ^ α)` of the boundary torus
`S¹ × S¹`.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the fibres on the boundary torus are parallel; this is the one through the point `(1, 1)`. -/
noncomputable def boundaryFibre (V : S.FibredTube) : C(Circle, M) where
  toFun θ := V.boundaryPoint (θ ^ V.p, θ ^ V.α)
  continuous_toFun := by
    have h : Continuous fun θ : Circle => θ ^ V.p := continuous_zpow V.p
    exact V.isClosedEmbedding.continuous.comp
      (((continuous_subtype_val.comp h).subtype_mk _).prodMk (continuous_pow V.α))

/-- The element `g` of the fundamental group of `M` is **represented by a regular fibre** of the
Seifert fibration `S`: it represents a simple closed curve whose image is a regular fibre, that is,
the core of a fibred solid torus of multiplicity one.

See more: wilkes-profinite-rigidity-seifert p.23; afw-3-manifold-groups p.27
Convention: the fibre is followed in either direction and joined to the base point along any path, so with `g` its inverse and its conjugates are represented by a regular fibre. -/
def IsRegularFibreClass (S : SeifertFibration M) {x : M} (g : FundamentalGroup M x) : Prop :=
  ∃ (V : S.FibredTube) (γ : C(Circle, M)), V.α = 1 ∧ Function.Injective γ ∧ Set.range γ = V.core ∧
    FundamentalGroup.RepresentsLoop g γ

end Published3.Seifert
