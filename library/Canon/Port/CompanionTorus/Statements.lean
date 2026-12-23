/-
Companion tori and product regions between nested solid tori: statements.
-/
import Canon.Knot.Satellite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.Basic

/-!
# Companion tori and product regions

The open solid torus is `Circle × ℂ`, the closed one `Circle × D²` with `D²` the closed unit
disc, and the torus is `Circle × Circle`, included as the boundary of the latter.  The
3-sphere is the unit sphere of Euclidean 4-space.

Handle straightening in dimensions at most three is a theorem of smoothing theory, so none of
the statements assumes it.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace Port

/-- The companion torus is incompressible.  Let `τ` be a tube of a knotted knot `C` of the
3-sphere and let `P` be a compact subset of the interior of the solid torus that lies in the
image of no open embedding of `ℝ³` into the solid torus.  Then `τ` maps the boundary torus into
the complement of `τ '' P`, and this map is injective on fundamental groups at every base point.

Catalogue: qt-thm-w-port-injective-map-companiontorus
Convention: the handle-straightening principle up to dimension three is a theorem and is not assumed, which only strengthens the statement; the tube is a topological one. -/
theorem injective_map_tubeBoundary
    (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (τ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hτ : Knot.IsTube C τ) (hC : Knot.IsKnotted C)
    (P : Set (Circle × closedBall (0 : ℂ) 1)) (hP : IsCompact P)
    (hinterior : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1)
    (hball : ¬ ∃ b : EuclideanSpace ℝ (Fin 3) → Circle × closedBall (0 : ℂ) 1,
      IsOpenEmbedding b ∧ P ⊆ range b) :
    ∃ ι : C(Circle × Circle,
        ((τ '' P)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))),
      (∀ (x : Circle × Circle) (p : Circle × closedBall (0 : ℂ) 1),
        p.1 = x.1 → (p.2 : ℂ) = (x.2 : ℂ) →
          (ι x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = τ p) ∧
        ∀ x, Injective (FundamentalGroup.map ι x) :=
  sorry

/-- Nested solid tori in the 3-sphere.  Let `g` and `f` be open embeddings of `S¹ × ℂ` into the
sphere, with the closed solid torus of `f` inside the open one of `g`, and let `C` be the preimage
under `g` of the core of `f`.  If the inclusion `ι` of the boundary torus into the closed solid
torus without `C` is bijective on fundamental groups at every base point, then the closed solid
torus of `g` without the open one of `f` is a product `T² × [0, 1]`, by a closed embedding that is
`g` on `T² × {0}` and maps `T² × {1}` into the boundary of the torus of `f`.

Catalogue: qt-thm-w-port-exists-product-of-bijective-nested
Convention: the handle-straightening principle up to dimension three is a theorem and is not assumed, which only strengthens the statement. -/
theorem exists_product_nested_solidTori
    (g f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1))
    (C : Set (Circle × ℂ)) (hC : C = g ⁻¹' (f '' (univ ×ˢ {0})))
    (ι : C(Circle × Circle, ((univ ×ˢ closedBall 0 1) \ C : Set (Circle × ℂ))))
    (hι : ∀ x, (ι x : Circle × ℂ) = (x.1, (x.2 : ℂ)))
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ h : (Circle × Circle) × I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsClosedEmbedding h ∧
      (∀ x, h (x, 0) = g (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) :=
  sorry

/-- A pattern tube that is an isomorphism on fundamental groups cobounds a product.  Let `f` be a
smooth open embedding of `S¹ × ℂ` into itself with injective differential and with image in
`S¹ × int D²`.  If the inclusion `ι` of the boundary torus into `S¹ × D²` without the core
`f (S¹ × {0})` is bijective on fundamental groups at every base point, then `S¹ × D²` without
`f (S¹ × int D²)` is a product `T² × [0, 1]`, by a closed embedding that is the inclusion on
`T² × {0}` and maps `T² × {1}` into `f (S¹ × S¹)`.

Catalogue: qt-thm-w-port-exists-product-of-bijective
Convention: the handle-straightening principle up to dimension three is a theorem and is not assumed, which only strengthens the statement. -/
theorem exists_product_pattern_tube (f : Circle × ℂ → Circle × ℂ)
    (hf : IsOpenEmbedding f)
    (hsmooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f)
    (himm : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f p))
    (hrange : range f ⊆ univ ×ˢ ball 0 1)
    (ι : C(Circle × Circle,
      ((univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ {0}) : Set (Circle × ℂ))))
    (hι : ∀ x, (ι x : Circle × ℂ) = (x.1, (x.2 : ℂ)))
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ h : (Circle × Circle) × I → Circle × ℂ,
      IsClosedEmbedding h ∧
      (∀ x, h (x, 0) = (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) :=
  sorry

end Port
