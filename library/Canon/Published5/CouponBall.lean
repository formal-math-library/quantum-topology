/-
Balls that contain a single coupon, as states of the standard decorated spheres.
-/
import Canon.CGP.Pants
import Canon.CGP.StandardSphere
import Canon.CGP.StateSpace

/-!
# Balls with one coupon

For a sequence `U = ((U₁, ε₁), …, (Uₙ, εₙ))` of weight modules with signs, a morphism `f` from the
unit object to `F(U)` gives a decorated cobordism from the empty surface to the standard decorated
sphere `S²_U`: the ball that contains a single coupon coloured by `f`, whose legs run to the marked
points of the sphere.  Its class is a vector of the state space of the sphere.

## Main definitions

* `Published5.signedProduct U`: the object `F(U)`.
* `Published5.IsCouponBall f M`: the decorated cobordism `M` is the ball with the coupon `f`.
* `Published5.IsCouponState f v`: the vector `v` is the class of such a ball.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set CGP
  CGP.DecoratedSurface

noncomputable section

namespace Published5

variable {r : ℕ} [NeZero r] {U : List (WeightModuleB r × Bool)}

/-- The object `F(U) = U₁^ε₁ ⊗ ⋯ ⊗ Uₙ^εₙ` of a sequence `U` of weight modules with signs, where
`V⁺ = V` and `V⁻` is the dual of `V`.

See more: bcgp-non-semisimple-tqft p.17 -/
def signedProduct (U : List (WeightModuleB r × Bool)) : WeightModuleB r :=
  tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ)

/-- The point of the sphere `S² = ℂ ∪ {∞}` given by the real number `t`, at the scale of the
standard sphere of a sequence of `n` terms. -/
def realPoint (n : ℕ) (t : ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨IsStandardSphere.planeVector (IsStandardSphere.scale n) t, by
    rw [IsStandardSphere.planeVector_eq]
    exact mem_sphere_zero_iff_norm.2 (norm_stereoVector _ _)⟩

/-- The figure of a coupon coloured by `f` in the unit ball, with straight legs to the marked points
of `S²_U`.  The coupon is the part of the plane `y = 0` between the distances `1 / 4` and `1 / 2`
from the centre in the directions of the real numbers from `0` to `n + 1`; it faces the side of
negative `y`, and its top base is outside.  The `k`-th leg, coloured by `U_k`, lies on the ray to
the point `p_k`; it is directed to the sphere if the sign is positive, and to the coupon if it is
negative. -/
def couponFigure (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) : Figure (WeightModuleB r) :=
  (⋃ k : Fin U.length, if U[k].2 then
      planarRibbon (Ico 0 1)
        (fun s => spherePoint 0 ((1 + s) / 2) (IsStandardSphere.point U.length k)) U[k].1
    else
      planarRibbon (Ioc 0 1)
        (fun s => spherePoint 0 (1 - s / 2) (IsStandardSphere.point U.length k)) U[k].1,
    {(unitSquare.domRestrict fun q =>
        spherePoint 0 ((1 + q.2) / 4) (realPoint U.length ((U.length + 1) * q.1)), Arrow.mk f)})

variable {S : DecoratedSurface r}

/-- The decorated cobordism `M` from the empty surface to the decorated surface `S` is the **ball
with the coupon `f`**: the surface `S` is the standard sphere `S²_U`, and there is a map `ι` which
identifies the manifold of `M` with the closed unit ball of space, such that the boundary is
parametrised by the unit sphere itself, with radial collars; the graph is a single coupon coloured
by the morphism `f`, from the unit object to `F(U)`, with straight legs to the marked points; and
the weight is `0`.

See more: bcgp-non-semisimple-tqft p.20
See more: bcgp-non-semisimple-tqft p.19
Convention: a single coupon, as on p.20, where p.19 adds a strand coloured by `F(U)`, which is skein equivalent and admissible as soon as `F(U)` is projective; the class is the one compatible with the colours; a relation between representatives, with radial collars, like `CGP.DecoratedCobordism.IsUnitBall`. -/
def IsCouponBall (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U)
    (M : DecoratedCobordism (DecoratedSurface.empty r) S) : Prop :=
  IsStandardSphere U S ∧ ∃ (h : S.surface = .sphere 2) (ι : M.toBordismB.carrier → ℝ × ℝ × ℝ),
    IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε → ∀ x : S.surface.carrier,
      ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) (h ▸ x)) ∧
    M.graph.figure.image ι = couponFigure f ∧ M.weight = 0

/-- The vector `v` of the state space of the standard decorated sphere `S²_U` is the **state of the
coupon `f`**: the class of a ball with the coupon `f`.

See more: bcgp-non-semisimple-tqft p.20
See more: bcgp-non-semisimple-tqft p.19 -/
def IsCouponState (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) (v : StateSpace r S) : Prop :=
  ∃ M : DecoratedCobordism (DecoratedSurface.empty r) S, IsCouponBall f M ∧ StateSpace.of M = v

end Published5
