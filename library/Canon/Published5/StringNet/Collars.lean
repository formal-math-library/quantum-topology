import Canon.Lemmas.FurtherTheorems.AnnularNets.Cylinder

/-!
# Surfaces with parametrised boundary circles

An oriented surface with boundary is drawn as a part of an oriented surface without boundary. A
parametrisation of its boundary circles is kept as an embedding of a cylinder along each circle: the
circle is at the height zero, the surface lies above it, and what lies below it is room for the
loose ends of legs.

## Main definitions

* `Published5.StringNet.IsSurfaceEmbedding`: embeddings of oriented surfaces.
* `Published5.StringNet.Collars`: a surface with parametrised boundary circles.
* `Published5.StringNet.Collars.interior`: its interior.
-/

open Set Function
open BordismPresentation.StringNet FurtherTheorems.AnnularNets

universe s t

namespace Published5.StringNet

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A piecewise-linear embedding of an oriented surface into another one that preserves the
orientation: it is continuous and injective, and read in positive charts it is near every point a
selection among affine maps of positive determinant.

See more: kirillov-string-net-turaev-viro p.2 -/
structure IsSurfaceEmbedding {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
    (τ : SurfaceOrientation T) (σ : SurfaceOrientation S) (φ : T → S) : Prop where
  /-- It is continuous. -/
  continuous : Continuous φ
  /-- It is injective. -/
  injective : Injective φ
  /-- It is piecewise linear and preserves the orientation. -/
  positive : ∀ e ∈ τ.charts, ∀ e' ∈ σ.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
    PL.IsSignedAffineSelectionAt 1 e (e' ∘ φ) x

/-- An oriented surface `Σ` with boundary, whose boundary circles are numbered by `A` and
parametrised by the circle `ℝ/ℤ`. It is drawn in an oriented surface without boundary, that is `Σ`
with an open collar added outside each boundary circle. The parametrisation of a circle is extended
to an embedding of the cylinder: the circle is at the height `0`, where it runs in the direction of
the boundary orientation, above it is the surface `Σ` and below it the added collar.

See more: kirillov-string-net-turaev-viro p.20
Convention: each parametrisation `ψ_a` of a boundary circle is given by its inverse, extended to a cylinder along the circle at the height 0: above the circle lies the surface `Σ`, below it an open collar that is added to `Σ`. -/
structure Collars (σ : SurfaceOrientation S) (A : Type) where
  /-- The cylinders along the boundary circles. -/
  map : A → Cylinder → S
  /-- They are embeddings that preserve the orientation. -/
  isSurfaceEmbedding : ∀ a, IsSurfaceEmbedding orientation σ (map a)
  /-- They do not meet one another. -/
  disjoint : Pairwise fun a b => Disjoint (range (map a)) (range (map b))
  /-- The boundary circles and the added collars form a closed set. -/
  isClosed : IsClosed (⋃ a, map a '' {x | x.2 ≤ 0})

variable {σ : SurfaceOrientation S} {A : Type}

/-- The interior of the surface `Σ`: all points that are neither on its boundary circles nor in the
added collars. -/
def Collars.interior (c : Collars σ A) : Set S :=
  (⋃ a, c.map a '' {x | x.2 ≤ 0})ᶜ

end Published5.StringNet
