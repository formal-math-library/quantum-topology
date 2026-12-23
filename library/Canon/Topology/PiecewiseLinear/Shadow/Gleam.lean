/-
Turaev's gleams: indices of line fields normal to the regions of a shadow.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Positive
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Sym.Sym2

/-!
# Gleams

Let `D` be a region of a simple polyhedron `X` flatly embedded in an oriented 4-manifold `W`, and
`f : C → X` the cut-open surface `D̄`.  A normal line field is given by a germ of unordered pairs
of points, pushed off the sheet on the two sides of the line; along `∂C` the two points lie in
`X`, on the other two sheets, which are on the two sides of the sheet, and elsewhere off `X`, so
that the line stays rigid next to the triple lines and vertices.  The index of an isolated
singularity is half the winding number of the product of the two normal coordinates, so that
half a turn of the line counts `1/2`.  The gleam is the sum of the indices.

## Main definitions

* `Geometry.SimplicialComplex.RegionLineField`: cut-open surfaces with such line fields.
* `Geometry.SimplicialComplex.RegionLineField.gleam`: the sum of the indices.
* `Geometry.SimplicialComplex.RegionLineField.mobiusCount`: Turaev's number `z`.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The normal coordinates of a point of a chart in which the sheet is `{q 2 = 0, q 3 = 0}`. -/
def normalCoord (q : Fin 4 → ℝ) : ℂ :=
  ⟨q 2, q 3⟩

/-- A chart of `W` at `f x` adapted to the sheet `f`: on the neighbourhood `N` of `x` the sheet is
injective and lies in the plane `q 2 = q 3 = 0`, and `X` lies in the hyperplane `q 3 = 0`. -/
def IsAdaptedChart {k : ℕ} (W X : Set E) (C : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (x : Fin k → ℝ) (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) : Prop :=
  IsPLEmbeddingOn (Icc (-1) 1) g ∧ g '' Icc (-1) 1 ⊆ W ∧ g '' Icc (-1) 1 ∈ 𝓝[W] f x ∧
    g 0 = f x ∧ N ⊆ C ∧ N ∈ 𝓝[C] x ∧ InjOn f N ∧
      (∀ y ∈ N, ∃ q ∈ Icc (-1 : Fin 4 → ℝ) 1, normalCoord q = 0 ∧ g q = f y) ∧
        ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X → q 3 = 0

/-- In the chart `g` the part of `X` on either side of the sheet's plane is connected near the
centre: one of the other two sheets, or at a vertex the sheets round one edge. -/
def IsTwoSided (X : Set E) (g : (Fin 4 → ℝ) → E) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsPreconnected {q | ‖q‖ ≤ δ ∧ g q ∈ X ∧ 0 < q 2} ∧
    IsPreconnected {q | ‖q‖ ≤ δ ∧ g q ∈ X ∧ q 2 < 0}

/-- Near `x` the pairs `P y s` are pushes of the sheet `f` off itself, continuous up to `s = 0`:
two distinct points off `X`, except at points of the boundary `B`, where both lie in `X`, so in the
chart's hyperplane,
on the two sides of the sheet; a chart at a point of `B` has one of the other two sheets on each
side. -/
def IsPushOffAt {k : ℕ} (W X : Set E) (C B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (P : (Fin k → ℝ) → ℝ → Sym2 E) (x : Fin k → ℝ) : Prop :=
  ∃ (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) (ε : ℝ)
    (a b : (Fin k → ℝ) → ℝ → Fin 4 → ℝ),
    IsAdaptedChart W X C f x g N ∧ (x ∈ B → IsTwoSided X g) ∧ 0 < ε ∧
      ContinuousOn (fun z : (Fin k → ℝ) × ℝ => (a z.1 z.2, b z.1 z.2)) (N ×ˢ Icc 0 ε) ∧
        (∀ y ∈ N, a y 0 ∈ Icc (-1) 1 ∧ b y 0 ∈ Icc (-1) 1 ∧ g (a y 0) = f y ∧ g (b y 0) = f y) ∧
          ∀ y ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, a y s ∈ Icc (-1) 1 ∧ b y s ∈ Icc (-1) 1 ∧
            P y s = s(g (a y s), g (b y s)) ∧ normalCoord (a y s) ≠ 0 ∧
              normalCoord (b y s) ≠ 0 ∧
                (y ∈ B → g (a y s) ∈ X ∧ g (b y s) ∈ X ∧ a y s 2 * b y s 2 < 0) ∧
                  (y ∉ B → g (a y s) ∉ X ∧ g (b y s) ∉ X ∧ a y s ≠ b y s)

/-- The pairs `P` have index `c` at `x` in the chart `g`, which is positive for `ω`: round every
circle of radius at most `r` of the sheet about `x`, inside `N`, which misses the boundary `B` and
the other singular points `S`, short pushes make the product of the two normal coordinates turn
by the angle `4 π c`. -/
def HasIndexAt {k : ℕ} {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) (X : Set E)
    (C B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E) (P : (Fin k → ℝ) → ℝ → Sym2 E)
    (S : Finset (Fin k → ℝ)) (x : Fin k → ℝ) (c : ℝ) : Prop :=
  ∃ (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) (r : ℝ),
    IsAdaptedChart W.space X C f x g N ∧ ω.IsPositiveCube g ∧ r ∈ Ioc (0 : ℝ) 1 ∧
      (∀ y ∈ N, y ∉ B ∧ (y ∈ S → y = x)) ∧
        (∀ q ∈ Metric.closedBall (0 : ℂ) r, ∃ y ∈ N, f y = g ![q.re, q.im, 0, 0]) ∧
          ∀ r' ∈ Ioc (0 : ℝ) r, ∀ᶠ s in 𝓝[>] (0 : ℝ),
            ∃ (y : ℝ → Fin k → ℝ) (a b : ℝ → Fin 4 → ℝ) (θ : ℝ → ℝ),
            ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
              θ 1 - θ 0 = 4 * Real.pi * c ∧
                ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ N ∧
                  f (y t) = g ![r' * Real.cos (2 * Real.pi * t),
                    r' * Real.sin (2 * Real.pi * t), 0, 0] ∧
                  a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧ P (y t) s = s(g (a t), g (b t)) ∧
                  normalCoord (a t) * normalCoord (b t) ≠ 0 ∧
                  normalCoord (a t) * normalCoord (b t) =
                    (‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) *
                      Complex.exp ((θ t : ℝ) * Complex.I)

/-- The region `D` of `X ⊆ W` cut open, with a line field normal to it that has isolated
singularities and their indices.  The cut-open surface is a compact PL surface `surface`, mapped
by the immersion `map` so that its interior goes bijectively onto `D` and its boundary into the
singular set.  The line at `y` enters by a germ at `s = 0` of unordered pairs `pair y s` of
distinct points pushed off the sheet: a line gives the pair of opposite pushes along it, and any
pair is read through the product of its two normal vectors, which for opposite vectors determines
their line.  On the boundary the pairs lie in `X` on opposite sides of the sheet, so on its other
two sheets, which fixes the line there, and elsewhere off `X`.  The index of a singular point
counts `1/2` for each half turn of the line, for the orientation of `W` as the sheet followed by
the normal plane, so half the winding of that product.  The clauses make sense for any sets; the
case meant is a region `D` of a simple polyhedron `X` flat in a 4-manifold.

Convention: line fields enter by germs of distinct point pairs off the sheet in charts where it is the q0q1-plane, q2q3 its normal, read through the product of the normal vectors (opposite vectors: their line); half-turns: half that winding; boundary pairs on the other two sheets, others off `X`; any sets.

See more: standard textbooks -/
structure RegionLineField {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) (X D : Set E) where
  /-- The dimension of a space containing the cut-open surface. -/
  ambientDim : ℕ
  /-- The cut-open surface. -/
  surface : SimplicialComplex ℝ (Fin ambientDim → ℝ)
  /-- The map of the cut-open surface to `X`. -/
  map : (Fin ambientDim → ℝ) → E
  /-- The singular points of the line field. -/
  singular : Finset (Fin ambientDim → ℝ)
  /-- The pushed-off pairs of points. -/
  pair : (Fin ambientDim → ℝ) → ℝ → Sym2 E
  /-- The index at each singular point. -/
  index : (Fin ambientDim → ℝ) → ℝ
  surface_manifold : surface.IsCombinatorialManifoldWithBoundary 2
  map_isPL : surface.IsPLMap fun y => map y
  map_immersive : ∀ y ∈ surface.space, ∃ N ∈ 𝓝[surface.space] y, InjOn map N
  map_interior : BijOn map (surface.space \ (surface.boundary 2).space) D
  map_boundary : MapsTo map (surface.boundary 2).space (X \ discPoints X)
  singular_interior : ↑singular ⊆ surface.space \ (surface.boundary 2).space
  isPushOffAt : ∀ y ∈ surface.space, y ∉ singular →
    IsPushOffAt W.space X surface.space (surface.boundary 2).space map pair y
  hasIndexAt : ∀ y ∈ singular,
    HasIndexAt ω X surface.space (surface.boundary 2).space map pair singular y (index y)

variable {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}

/-- Turaev's gleam of the region `D`, computed from a line field on it: the sum of the indices of
the singular points.  The number is that of the field `L`; that the fields on a region of a shadow
all give the same one is a clause of `Geometry.SimplicialComplex.gleam_eq_and_exists_plEquiv`.

Convention: sources differ: Turaev's 4-dimensional gleam, an index sum of a line field on the cut-open region, not Ohtsuki's looser Chern number of an S¹-bundle over a fake surface; existence and independence of the field are theorems, not fields; for other sets, the sum for the given field.

See more: standard textbooks -/
def RegionLineField.gleam (L : RegionLineField ω X D) : ℝ :=
  ∑ y ∈ L.singular, L.index y

/-- The circle `K` of the boundary carries a Möbius band of lines: near it the two pushed-off
points cannot be told apart continuously. -/
def RegionLineField.IsMobiusOn (L : RegionLineField ω X D) (K : Set (Fin L.ambientDim → ℝ)) :
    Prop :=
  ¬∃ ε > (0 : ℝ), ∃ a : (Fin L.ambientDim → ℝ) × ℝ → E,
    ContinuousOn a (K ×ˢ Ioc 0 ε) ∧ ∀ y ∈ K, ∀ s ∈ Ioc (0 : ℝ) ε, a (y, s) ∈ L.pair y s

/-- The number `z` of boundary circles of the cut-open surface over which the line field is a
Möbius band.

See more: standard textbooks -/
def RegionLineField.mobiusCount (L : RegionLineField ω X D) : ℕ :=
  {K | (∃ y ∈ (L.surface.boundary 2).space,
      K = connectedComponentIn (L.surface.boundary 2).space y) ∧ L.IsMobiusOn K}.ncard

end Geometry.SimplicialComplex
