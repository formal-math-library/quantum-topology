/-
The quantum trace of the ideal triangle for SLn.
-/
import Canon.QuantumTrace.SLn.NTriangulation
import Canon.Skein.SLn.Stated
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The triangle map

The quantum transport matrices of a corner of the `n`-triangulated triangle have as entries sums of
Weyl normalised monomials, one for each path in the dual graph that crosses the corner.  They are
the values of Lê and Yu's quantum trace of the ideal triangle on the simple stated arcs at the
corners.

At the corner `a` the small vertices lie on lines `d = 1, …, n` parallel to the opposite side,
`d = n - b a`, and the position on the line `d` is `l = b (a + 2)`, from `0` on the side `a` to
`d` on the side `a + 2`.  A path climbs from a strip to the one above through an edge of the line
`d` that joins the positions `p d - 1` and `p d`, so it is recorded by the function `p`.

## Main definitions

* `Skein.FramedWeb.IsSimpleArc`: a vertically framed simple stated arc.
* `Skein.slnCornerValue`, `Skein.slnReverseCornerValue`: the quantum transport matrices.
* `Skein.IsSLnTriangleMap.HasArcValues`: the values on the simple stated arcs at the corners.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]

/-- The web `W` is a simple stated arc from `A` to `B` with the state `s` at its tail and `t` at
its head: one edge from a point over `A` to a point over `B`, with upward vertical framing, whose
projection to the surface is injective. -/
def FramedWeb.IsSimpleArc {n : ℕ} (W : FramedWeb I D n) (A B : Set D) (s t : Fin n) : Prop :=
  ∃ γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ),
    IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
      W.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
      W.vertices = webVertices (fun _ : Fin 1 => γ) ∧
      W.states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
      (γ 0).proj.1 ∈ A ∧ (γ 1).proj.1 ∈ B ∧ InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ (γ r).2 = ((0, c) : E × ℝ)

variable {n : ℕ}

/-- The records of the paths that climb through the lines `L ≤ d < R`: the path crosses the line `d`
through its `p d`-th edge, counted from the side `a`.  These numbers from `1` to `d` decrease weakly
in `d` if `dec` and increase strictly otherwise; on the other lines `p d` is `0`. -/
def climbingPaths (L R : ℕ) (dec : Bool) : Finset (Fin n → Fin n) :=
  open Classical in
  Finset.univ.filter fun p => ∀ d : Fin n,
    if L ≤ (d : ℕ) ∧ (d : ℕ) < R then
      1 ≤ (p d : ℕ) ∧ (p d : ℕ) ≤ d ∧
        ∀ d' : Fin n, d < d' → (d' : ℕ) < R → bif dec then p d' ≤ p d else p d < p d'
    else (p d : ℕ) = 0

/-- The small vertex `b` lies, seen from the corner `a`, on a line `d` with `L ≤ d < R` and west
of the edge through which the path `p` climbs there. -/
def IsWestOfPath (L R : ℕ) (p : Fin n → Fin n) (a : Fin 3) (b : Surface.SmallVertex n) : Prop :=
  ∃ d : Fin n, (d : ℕ) + b.1 a = n ∧ L ≤ (d : ℕ) ∧ (d : ℕ) < R ∧ (b.1 (a + 2) : ℕ) < p d

variable {F E' : Type*} [Fintype F]

/-- A function of the small vertices of a triangle, as a function of the small vertices of the
surface that the one face gives. -/
def triangleExponent (τ : Surface.IdealTriangulation D F E') (f : F)
    (k : Surface.SmallVertex n → ℤ) : τ.smallVertices n → ℤ :=
  open Classical in fun v => ∑ b, if τ.smallVertex f b = v then k b else 0

variable {R : Type*} [CommRing R]

open Classical in
/-- **The quantum transport matrix `M_a`** of the corner `a` of the triangle `f`: the entry in the
row `s` and the column `t`.  It is `0` for `s < t`, and otherwise the sum over the paths in the dual
graph from the `s`-th segment of the side `a` to the `t`-th segment of the side `a + 2`, segments
counted from the corner, that go towards the side `a + 2` and climb towards the corner.  The summand
is the Weyl normalised monomial with the exponent `n` times the indicator of the vertices left of
the path, less the coordinate `b a`.

See more: le-yu-quantum-traces-sl p.61
See more: le-yu-quantum-traces-sl p.60
Convention: k : Fin n stands for k + 1; the source's corners v₁, v₂, v₃ are 0, 2, 1 here, with the same orientation; in the torus of a surface with several triangles, the exponents off f are 0 and those of identified vertices are added. -/
def slnCornerValue (w : Rˣ) (τ : Surface.IdealTriangulation D F E') (f : F) (a : Fin 3)
    (s t : Fin n) : FockGoncharovTorus R w τ n :=
  if t ≤ s then
    ∑ p ∈ climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true,
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f fun b =>
        (if n ≤ (t : ℕ) + b.1 a ∨ IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a b then (n : ℤ)
          else 0) - (b.1 a : ℤ))
  else 0

open Classical in
/-- **The quantum transport matrix of the corner `a` in the other direction**, Lê and Yu's `M_a`
with an arrow: the entry in the row `t` and the column `s`.  It is `0` for `s < t`, and otherwise
the sum over the paths in the dual graph from the `t`-th segment of the side `a + 2` to the `s`-th
segment of the side `a`, segments counted from the far end, that go towards the side `a` and climb
towards the corner.  The summand is the Weyl normalised monomial with the exponent `n` times the
indicator of the vertices left of the path, less the sum `n - b a` of the two other coordinates.

See more: le-yu-quantum-traces-sl p.61
See more: le-yu-quantum-traces-sl p.60
Convention: k : Fin n stands for k + 1; the column is the first argument and the row the second; the source's corners v₁, v₂, v₃ are 0, 2, 1 here, with the same orientation; in the torus of a surface with several triangles, the exponents off f are 0 and those of identified vertices are added. -/
def slnReverseCornerValue (w : Rˣ) (τ : Surface.IdealTriangulation D F E') (f : F) (a : Fin 3)
    (s t : Fin n) : FockGoncharovTorus R w τ n :=
  if t ≤ s then
    ∑ p ∈ climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false,
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f fun b =>
        (if (b.1 a : ℕ) ≤ t ∨ IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a b then (n : ℤ)
          else 0) - ((n : ℤ) - b.1 a))
  else 0

/-- **The values on the corner arcs**: no two sides of the triangles are glued, and `φ` sends every
simple stated arc at a corner of the face `f`, with the corner on its left or on its right, to the
entry of the quantum transport matrix of the corner in this direction for the states of the arc. -/
def IsSLnTriangleMap.HasArcValues {o : Manifold.Orientation I D} (w : Rˣ)
    (τ : Surface.IdealTriangulation D F E') (f : F)
    (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) : Prop :=
  Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧
    ∀ (a : Fin 3) (s t : Fin n) (W : FramedWeb I D n),
      (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
        φ (StatedSLnSkein.mk o R (w ^ n) W) = slnCornerValue w τ f a s t) ∧
      (W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
        φ (StatedSLnSkein.mk o R (w ^ n) W) = slnReverseCornerValue w τ f a s t)

end Skein
