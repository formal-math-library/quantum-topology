/-
Vertical surfaces of Seifert fibred spaces and their fibred collars.
-/
import Canon.Manifold3.SeifertFibred

/-!
# Vertical surfaces and fibred charts

A surface in a Seifert fibred space is vertical when it is a union of fibres.  Near a vertical torus
the fibration is a product, with the fibres for one factor of the torus.  In a solid torus the model
is the fibred solid torus of type `(p, q)`; a fibration may follow it on a part of the solid torus
only, such as a shell between two concentric tori.

## Main definitions

* `Published3.Seifert.IsVertical S F`: the set `F` is a union of fibres of `S`.
* `Published3.Seifert.IsFibredCollar S c`: the map `c` is a collar `S¹ × S¹ × ℝ` of a vertical torus
  whose fibres are the circles of the second factor.
* `Published3.Seifert.IsLinearOn S e p q A`: in the solid torus `e`, over the radii in `A`, the
  fibres of `S` are those of the fibred solid torus of type `(p, q)`.
-/

namespace Published3.Seifert

variable {M : Type*} [TopologicalSpace M]

/-- The subset `F` of a Seifert fibred space is **vertical**: it is a union of fibres.

See more: lackenby-certification-knottedness p.94
Convention: stated for every subset; the source speaks of properly embedded surfaces. -/
def IsVertical (S : Manifold3.SeifertFibration M) (F : Set M) : Prop :=
  ∀ x ∈ F, ∀ y, S.fibres x y → y ∈ F

/-- The map `c` of `(S¹ × S¹) × ℝ` into a Seifert fibred space is a **fibred collar** of the
vertical torus `c ((S¹ × S¹) × {0})`: it is an open embedding, and the fibre through the point
`c ((u, v), t)` is the circle `c (({u} × S¹) × {t})`.

See more: standard textbooks
Convention: the collar is open, with the whole line for its normal coordinate, and the fibres are the circles of the second factor of the torus. -/
def IsFibredCollar (S : Manifold3.SeifertFibration M) (c : (Circle × Circle) × ℝ → M) : Prop :=
  Topology.IsOpenEmbedding c ∧
    ∀ (u v : Circle) (t : ℝ), {y | S.fibres (c ((u, v), t)) y} = Set.range fun w => c ((u, w), t)

/-- In the solid torus parametrised by `e : D² × S¹ → M` the Seifert fibration `S` is **linear of
type `(p, q)` over the radii in `A`**: the fibre through the image of a point `(z, w)` with
`‖z‖ ∈ A` is the image of the fibre through `(z, w)` of the fibred solid torus of type `(p, q)`, the
orbit of `(z, w)` under the circle action `θ • (z, w) = (θ ^ p * z, θ ^ q * w)`.  When `A` contains
the interval `[0, 1]` the whole solid torus is fibred in this way.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the source has the whole of an embedded solid torus and coprime `p`, `q`; here the condition is also put on a part of it, the union of the concentric tori with radii in `A`, and it is stated for any map `e` and any integers `p`, `q`. -/
def IsLinearOn (S : Manifold3.SeifertFibration M) (e : Metric.closedBall (0 : ℂ) 1 × Circle → M)
    (p q : ℤ) (A : Set ℝ) : Prop :=
  ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ ∈ A →
    {y | S.fibres (e x) y} = e '' {y | Manifold3.fibredSolidTorus p q x y}

end Published3.Seifert
