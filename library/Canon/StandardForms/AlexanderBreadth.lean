/-
The surface of Seifert's algorithm, and the Seifert matrices of a given surface.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Presents
import Canon.Diagram.SeifertResolution
import Canon.Knot.SeifertMatrix
import Canon.Knot.SmoothAmbient
import Canon.Knot.StateSurface

/-!
# The surface of Seifert's algorithm

Seifert's algorithm turns an oriented diagram into a surface: every crossing is smoothed along the
directions, each of the resulting Seifert circles is capped by a disc, all discs on one side of the
plane of the diagram, and a half-twisted band is put back at each crossing, so that the boundary of
the surface is the link.

## Main definitions

* `StandardForms.AlexanderBreadth.IsSeifertAlgorithmSurface D o L F`: `F` is a surface built from
  the oriented diagram `(D, o)` for the link `L` by Seifert's algorithm.
* `StandardForms.AlexanderBreadth.IsConnectedSeifertSurface L F g`: `F` is a connected Seifert
  surface of genus `g` of the oriented link `L`.
* `StandardForms.AlexanderBreadth.IsSeifertMatrixOfSurface L F V`: `V` is a Seifert matrix of the
  surface `F`.

The first of these is built from auxiliary definitions: an oriented surface with given boundary,
windows about the crossings, and the position of discs and bands over a plane diagram.
-/

open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

open Diagram Knot
open Diagram.PlaneDiagram (lift square)

variable {n : ℕ}

/-- The set `F` is a smooth surface in `ℝ³` with boundary the link `L`, connected or not, and `ν`
is a smooth unit normal field of `F` for which the orientation of `F` induces the directions of
`L`: a vector `w` tangent to `F` at a point of `L`, pointing into it, gives `det (w, ν, L') ≥ 0`. -/
def IsOrientedBoundedSurface (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ p ∈ F \ L.carrier, IsSurfaceAt F p) ∧
    (∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) ∧
    ContDiff ℝ ∞ ν ∧ (∀ p ∈ F, ‖ν p‖ = 1) ∧
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧
          ∀ i t, γ 0 = L i t →
            0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det

/-- The map `φ` of the model square is a window about the crossing `x` of the plane diagram `P`,
and `w` is the half width of the smoothing in it.  The window is a closed topological square about
`x` which the diagram meets in its two diagonals only, each run through upwards; the smoothing
along the directions consists of the two arcs `(± w y, y)`, which join the corners on each side
and lie strictly between the diagonals and the sides. -/
def IsWindow (P : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (w : ℝ → ℝ) : Prop :=
  ContinuousOn φ square ∧ Set.InjOn φ square ∧ φ (0, 0) = x ∧
    (⋃ i, Set.range (P i)) ∩ φ '' square = φ '' {p ∈ square | |p.1| = |p.2|} ∧
    (∃ (i j : Fin n) (σ τ : ℝ → ℝ),
      StrictMonoOn σ (Set.Icc (-1) 1) ∧ StrictMonoOn τ (Set.Icc (-1) 1) ∧
        ContinuousOn σ (Set.Icc (-1) 1) ∧ ContinuousOn τ (Set.Icc (-1) 1) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, P i (σ y) = φ (y, y) ∧ P j (τ y) = φ (-y, y)) ∧
    ContinuousOn w (Set.Icc (-1) 1) ∧ w (-1) = 1 ∧ w 1 = 1 ∧
    ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |y| < w y ∧ w y ≤ 1

/-- The two arcs of the smoothing of a window. -/
def smoothingArcs (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (w : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun y => φ (w y, y)) '' Set.Icc (-1) 1 ∪ (fun y => φ (-w y, y)) '' Set.Icc (-1) 1

/-- The set `F` consists of discs and bands in the position of Seifert's algorithm for the
oriented code `(D, o)`, the plane diagram `P` and a link `L` lying over it.  Windows about the
crossings are disjoint, and off them `L` has height zero.  There is one closed disc for each
Seifert circle; the discs are disjoint, lie on one side `ε` of the plane and meet it in their
boundary circles, which make up the diagram outside the windows and the arcs of the smoothings.
There is one band for each crossing, a square over its window on the other side of the plane,
which meets the plane only in two opposite sides, the arcs of the smoothing, and whose other two
sides are the two strands of `L` through the crossing; so it has the half twist of the crossing. -/
def IsDiscBandPosition (D : PD) (o : D.Orientation) (P : PlaneDiagram n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (ε : ℝ) (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (w : P.crossings → ℝ → ℝ)
    (Δ : D.Circle (D.seifertResolution o) → Metric.closedBall (0 : ℂ) 1 →
      EuclideanSpace ℝ (Fin 3))
    (β : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    (ε = 1 ∨ ε = -1) ∧ (∀ x : P.crossings, IsWindow P x (φ x) (w x)) ∧
      Pairwise (fun x y => Disjoint (φ x '' square) (φ y '' square)) ∧
      (∀ p ∈ L.carrier, (∀ x, vertProj p ∉ φ x '' square) → p 2 = 0) ∧
      (∀ k, Topology.IsEmbedding (Δ k)) ∧
      Pairwise (fun k l => Disjoint (Set.range (Δ k)) (Set.range (Δ l))) ∧
      (∀ k z, 0 ≤ ε * Δ k z 2 ∧ (Δ k z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) ∧
      (⋃ k, Δ k '' {z | ‖(z : ℂ)‖ = 1}) =
        (fun q => lift q 0) '' (((⋃ i, Set.range (P i)) \ ⋃ x, φ x '' square) ∪
          ⋃ x, smoothingArcs (φ x) (w x)) ∧
      (∀ x, ContinuousOn (β x) square ∧ Set.InjOn (β x) square ∧
        (∀ p ∈ square, vertProj (β x p) ∈ φ x '' square ∧ ε * β x p 2 ≤ 0 ∧
          (β x p 2 = 0 → |p.2| = 1)) ∧
        β x '' (Set.Icc (-1) 1 ×ˢ {1}) =
          (fun y => lift (φ x (w x y, y)) 0) '' Set.Icc (-1) 1 ∧
        β x '' (Set.Icc (-1) 1 ×ˢ {-1}) =
          (fun y => lift (φ x (-w x y, y)) 0) '' Set.Icc (-1) 1 ∧
        β x '' ({-1, 1} ×ˢ Set.Icc (-1) 1) = L.carrier ∩ vertProj ⁻¹' (φ x '' square)) ∧
      F = (⋃ k, Set.range (Δ k)) ∪ ⋃ x, β x '' square

/-- The set `F` is a surface that **Seifert's algorithm** builds from the oriented diagram
`(D, o)` for the link `L`: a smooth oriented surface with oriented boundary `L` which a smooth
ambient isotopy carries, together with `L`, onto a union of discs and bands over a plane diagram
with code `(D, o)`.  There is one disc for each Seifert circle, all on one side of the plane, and
one half-twisted band for each crossing, on the other side, with the two strands of the crossing
for its free edges.  Connectedness and genus are not part of the notion.

See more: kindred-simple-proof-crowell p.3
Convention: link in `ℝ³`, several components allowed, plane for the sphere of the diagram; surface up to smooth ambient isotopy, so with rounded corners; code up to the pictures it records; "oriented with boundary the link, respecting orientation" is part of the notion; discs on either side. -/
def IsSeifertAlgorithmSurface (D : PD) (o : D.Orientation)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∃ ν, IsOrientedBoundedSurface L F ν) ∧
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : PlaneDiagram n),
      SmoothAmbientIsotopic (𝓡 3) id Φ ∧ (∀ i t, L' i t = Φ (L i t)) ∧
        P.IsProjectionOf L' ∧ D.Presents o P ∧ IsDiscBandPosition D o P L' (Φ '' F)

/-- The set `F` is a connected Seifert surface of genus `g` of the oriented link `L`: a compact
connected oriented surface, smoothly embedded in `ℝ³`, whose oriented boundary is `L`, and which
has genus `g`, that is, is a closed surface of genus `g` less one open disc for each component.

See more: kindred-simple-proof-crowell p.3
Convention: as for `Knot.Link.genus`, the surface lies in `ℝ³` and a link with several components has connected surfaces; an orientation is a unit normal field, the outward vector followed by the boundary direction being positive. -/
def IsConnectedSeifertSurface (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (g : ℕ) : Prop :=
  (∃ ν, IsSeifertMatrix.IsOrientedSurface L F ν) ∧ Surface.IsOfType F g n 0

/-- The integer matrix `V` is a Seifert matrix of the Seifert surface `F` of the oriented link
`L`: the matrix `lk (aᵢ, aⱼ⁺)` for curves `aᵢ` in `F` whose classes form a basis of its first
homology, pushed off along the positive normal of `F`.  It is in particular a Seifert matrix
`Knot.IsSeifertMatrix` of `L`, and every one of those is of this kind for some surface.

See more: kindred-simple-proof-crowell p.3
Convention: the link lies in `ℝ³` and may have several components, the surface is then connected; the linking number and the homology are those of `Knot.IsSeifertMatrix`. -/
def IsSeifertMatrixOfSurface (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ ν, IsSeifertMatrix.IsOrientedSurface L F ν ∧ IsSeifertMatrix.OnSurface F ν V

end StandardForms.AlexanderBreadth
