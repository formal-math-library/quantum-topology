/-
Neat immersions of flow categories and their coherent framings.
-/
import Canon.Published3.Khovanov.FlowQuadrant
import Canon.StatementNotions.FlowFraming

/-!
# Neat immersions and coherent framings of flow categories

The flow category of a diagram on the cube has permutohedra as its spaces of morphisms. They are
immersed in Euclidean quadrants, with frames of their normal spaces, in such a way that the
composition puts points and frames side by side. The construction of Cohen, Jones and Segal starts
from these data.

## Main definitions

* `Published3.IsNeatImmersion b ι`: the points `ι f` form a neat immersion of the flow category.
* `Published3.IsCoherentFraming b ι φ`: the vectors `φ f k` form a coherent framing of it.
-/

universe u

open CategoryTheory StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- A **neat immersion** `ι` relative `d` of the flow category of a diagram on the cube: it maps
the space of morphisms from `x` to `y` to the space `E_d[gr y : gr x]`, for all objects `x` and
`y`. On every permutohedron it is a smooth immersion. The preimage of the face `rᵢ = 0` is the
face of the composites through objects of the grading `i`, and the immersion is perpendicular to
it. The image of a composite is `(ι(g), 0, ι(f))`, where `f` is the first morphism and `g` is the
second one.

See more: lipshitz-sarkar-khovanov-homotopy-type p.17
Convention: the flow category is that of a diagram on the cube, with the number of ones plus `b` as the grading; the spaces `E_d[l : m]` lie in one large space, where `(ι(g), 0, ι(f))` is the sum `ι(f) + ι(g)`; a smooth map on a permutohedron is one that extends to a neighbourhood. -/
structure IsNeatImmersion (b : ℕ) (ι : PointMap F d) : Prop where
  /-- A morphism from `x` to `y` goes to the quadrant `E_d[gr y : gr x]`. -/
  mem_flowQuadrant : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    ι f ∈ flowQuadrant d (y.level b) (x.level b)
  /-- The point of a composite consists of the points of its two parts. -/
  map_comp : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ y) (g : y ⟶ z), ι (f ≫ g) = ι f + ι g
  /-- The points in a face of the quadrant are those of the composites through its grading. -/
  eq_zero_iff : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (i : Fin N), y.level b < i → i < x.level b →
    (ι f (.inl i) = 0 ↔ ∃ (z : FlowCategory F) (g : x ⟶ z) (h : z ⟶ y), z.level b = i ∧ g ≫ h = f)
  /-- On every permutohedron the map is a smooth immersion, perpendicular to the faces. -/
  exists_contDiffOn : ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y), ∃ (U : Set (Fin n → ℝ))
    (v : (Fin n → ℝ) → FlowSpace d), IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ p : permutohedron (dropped x.vertex y.vertex), p.1 ∈ U ∧ v p = ι (show x ⟶ y from (s, p)) ∧
        (∀ τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)),
          fderiv ℝ v p τ = 0 → τ = 0) ∧
        ∀ i : Fin N, y.level b < i → i < x.level b → v p (.inl i) = 0 →
          EuclideanSpace.single (.inl i) 1 ∈
            (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
              (fderiv ℝ v p).toLinearMap

/-- A **coherent framing** `φ` of a neat immersion `ι` of the flow category of a diagram on the
cube: for all objects `x` and `y` and every morphism `f` from `x` to `y` the vectors `φₖ(f)` are a
frame of the normal space of the immersion at `f`, which depends smoothly on `f`. The frame of a
composite is the frame of the second morphism followed by that of the first one.

See more: lipshitz-sarkar-khovanov-homotopy-type p.18
Convention: the normal space is the quotient of the space around the immersion by the tangent space; `k` runs through the coordinates of `ℝ^{d_l} × ⋯ × ℝ^{d_{m-1}}` for a morphism from grading `m` to grading `l`, and the other vectors are zero, so that the frame of a composite is the sum `φ(f) + φ(g)`. -/
structure IsCoherentFraming (b : ℕ) (ι : PointMap F d) (φ : FrameMap F d) : Prop where
  /-- The vectors lie in the space between the two gradings. -/
  isBetween : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k),
    (φ f k).IsBetween (y.level b) (x.level b)
  /-- There is one vector for every coordinate `k` between the two gradings. -/
  eq_zero : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k),
    ¬ (y.level b ≤ k.1 ∧ k.1 < x.level b) → φ f k = 0
  /-- The frame of a composite is made up of the frames of its two parts. -/
  map_comp : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ y) (g : y ⟶ z), φ (f ≫ g) = φ f + φ g
  /-- On every permutohedron the vectors are smooth, and a frame of the normal space. -/
  exists_contDiffOn : ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y), ∃ (U : Set (Fin n → ℝ))
    (v : (Fin n → ℝ) → FlowSpace d) (w : (Σ i : Fin N, Fin (d i)) → (Fin n → ℝ) → FlowSpace d),
    IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ (∀ k, ContDiffOn ℝ ∞ (w k) U) ∧
      ∀ p : permutohedron (dropped x.vertex y.vertex), p.1 ∈ U ∧ v p = ι (show x ⟶ y from (s, p)) ∧
        (∀ k, w k p = φ (show x ⟶ y from (s, p)) k) ∧
        LinearIndependent ℝ fun k : {k : Σ i : Fin N, Fin (d i) //
            y.level b ≤ k.1 ∧ k.1 < x.level b} =>
          ((vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
            (fderiv ℝ v p).toLinearMap).mkQ (w k p)

end Published3
