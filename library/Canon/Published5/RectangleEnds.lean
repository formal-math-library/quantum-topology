/-
The ends of the spaces of holomorphic rectangles.
-/
import Canon.FloerAnalysis.Translation
import Canon.Published5.HolomorphicRectangle

/-!
# The ends of the spaces of holomorphic rectangles

A sequence of holomorphic rectangles can break in six ways.  A holomorphic disk can break off at
each of the four vertices, and the rectangle can become so tall or so flat that it breaks into two
triangles.  The ends of a one-dimensional space of rectangles are modelled on these broken
rectangles.

## Main definitions

* `Published5.BrokenRectangle I P K J T x y v w`: the broken holomorphic rectangles with the
  vertices `x`, `y`, `v` and `w`.
* `Published5.IsRectangleEnd b γ`: the curve `γ` is an end of the space of holomorphic rectangles in
  a class, modelled on the broken rectangle `b`.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace Published5

section Limits

variable {X : Type*} [TopologicalSpace X]

/-- The map `u` of the disk after a quarter turn, `z ↦ u (-i z)`: its value at `-i` is that of `u`
at `-1`. -/
def quarterTurn (u : C(closedBall (0 : ℂ) 1, X)) : C(closedBall (0 : ℂ) 1, X) :=
  u.comp ⟨fun z => ⟨-Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩

/-- The height of the rectangle of height `h` after a quarter turn: the point `i * fourthVertex h`
has the strip coordinates `(0, -dualHeight h)`.  It goes to infinity as `h` goes to zero. -/
def dualHeight (h : ℝ) : ℝ :=
  -Real.log (Real.tanh (Real.pi * h / 2)) / Real.pi

/-- The maps `u n` of the disk converge to `f` off the boundary point `p`, uniformly on compact
sets. -/
def TendstoOff (p : ℂ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (f : C(closedBall (0 : ℂ) 1, X)) :
    Prop :=
  Tendsto (fun n => (u n).restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p}) atTop
    (𝓝 (f.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p}))

/-- The maps `u n` of the strip `[0, 1] × ℝ` break into `f` below and `g` above, at the distance
`r n`: the distances go to infinity, `u n` converges to `f` off the upper end and `u n` moved down
by `r n` to `g` off the lower end, and the long piece between the two is mapped close to the value
of `f` at the upper end. -/
def BreaksInto (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (r : ℕ → ℝ) (f g : C(closedBall (0 : ℂ) 1, X)) :
    Prop :=
  Tendsto r atTop atTop ∧ TendstoOff Complex.I u f ∧
    TendstoOff (-Complex.I) (fun n => translate (r n) (u n)) g ∧
    ∀ U ∈ 𝓝 (diskExtension f Complex.I), ∃ R, ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc R (r n - R), diskExtension (u n) (stripPoint (s, t)) ∈ U

/-- The sequence `p` of rectangles, given by their heights and maps, converges to the rectangle `q`
and the disk `v`, which breaks off at the vertex between the edges `i` and `j`: at `-i`, `-1`,
`fourthVertex h` or `i`. -/
def BreaksAtVertex (v : C(closedBall (0 : ℂ) 1, X)) (q : ℝ × C(closedBall (0 : ℂ) 1, X))
    (p : ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)) : Fin 4 → Fin 4 → Prop
  | 0, 1 => Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧
      ∃ r, BreaksInto (fun n => translate (-r n) (p n).2) r v q.2
  | 1, 2 => Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧
      ∃ r, BreaksInto (fun n => translate (-r n) (quarterTurn (p n).2)) r v (quarterTurn q.2)
  | 2, 3 => Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧
      ∃ r, BreaksInto (fun n => translate (-r n) (quarterTurn (translate (p n).1 (p n).2))) r v
        (quarterTurn (translate q.1 q.2))
  | 0, 3 => Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧ ∃ r, BreaksInto (fun n => (p n).2) r q.2 v
  | _, _ => False

/-- The sequence `p` of rectangles becomes tall and breaks into the triangle `f` below and the
triangle `g` above. -/
def BreaksTall (f g : C(closedBall (0 : ℂ) 1, X)) (p : ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)) : Prop :=
  BreaksInto (fun n => (p n).2) (fun n => (p n).1) f g

/-- The sequence `p` of rectangles becomes flat and breaks into the triangle `f` at the vertices
`-1` and `fourthVertex h` and the triangle `g` at the vertices `-i` and `i`. -/
def BreaksFlat (f g : C(closedBall (0 : ℂ) 1, X)) (p : ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)) : Prop :=
  BreaksInto (fun n => translate (-dualHeight (p n).1) (quarterTurn (p n).2))
    (fun n => dualHeight (p n).1) f (quarterTurn g)

end Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- The holomorphic disks from `x` to `y` for the path `P` between the subsets `Tα` and `Tβ` that
are not constant. -/
def breakingDisks (P : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) (Tα Tβ : Set X)
    (x y : X) : Set C(closedBall (0 : ℂ) 1, X) :=
  {u | (∃ φ, u ∈ moduliSpace I P Tα Tβ x y φ) ∧ ∃ z, u z ≠ u 0}

/-- The holomorphic triangles with the vertices `x`, `y` and `v` for the family `K` between the
subsets `Tα`, `Tβ` and `Tγ`. -/
def holomorphicTriangles (K : ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Tα Tβ Tγ : Set X) (x y v : X) : Set C(closedBall (0 : ℂ) 1, X) :=
  {f | ∃ ψ : TriangleClass Tα Tβ Tγ x y v, f ∈ triangleModuli I K ψ}

/-- The holomorphic rectangles with the vertices `x`, `y`, `v` and `w` for the family `J` between
the subsets `T 0`, …, `T 3`. -/
def holomorphicRectangles (J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (T : Fin 4 → Set X) (x y v w : X) : Set (ℝ × C(closedBall (0 : ℂ) 1, X)) :=
  {q | ∃ φ : RectangleClass (T 0) (T 1) (T 2) (T 3) x y v w, q ∈ rectangleModuli I J φ}

variable (P : Fin 4 → Fin 4 → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
  (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
  (J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) (T : Fin 4 → Set X)

/-- A **broken holomorphic rectangle** with the vertices `x`, `y`, `v` and `w`, in one of the six
ways in which a holomorphic rectangle can break: a holomorphic disk that is not constant has broken
off at one of the four vertices of a holomorphic rectangle, or two holomorphic triangles meet in a
vertex.

The paths `P i j` belong to the disks between `T i` and `T j`, the families `K i j l` to the
triangles between `T i`, `T j` and `T l` and the family `J` to the rectangles.

See more: ozsvath-szabo-holomorphic-disks p.73
See more: ozsvath-szabo-holomorphic-disks p.74
Convention: any manifold, families and subsets, the source's being the tori of a Heegaard quadruple; the disks are parametrised, and of any index; `x` lies between `T 0` and `T 1`, `w` between `T 0` and `T 3`, and the disk at `w` leads to it. -/
inductive BrokenRectangle (x y v w : X)
  /-- A disk from `x` to `z` has broken off at the first vertex. -/
  | first (z : X) (u : ↥(breakingDisks I (P 0 1) (T 0) (T 1) x z))
      (q : ↥(holomorphicRectangles I J T z y v w))
  /-- A disk from `y` to `z` has broken off at the second vertex. -/
  | second (z : X) (u : ↥(breakingDisks I (P 1 2) (T 1) (T 2) y z))
      (q : ↥(holomorphicRectangles I J T x z v w))
  /-- A disk from `v` to `z` has broken off at the third vertex. -/
  | third (z : X) (u : ↥(breakingDisks I (P 2 3) (T 2) (T 3) v z))
      (q : ↥(holomorphicRectangles I J T x y z w))
  /-- A disk from `z` to `w` has broken off at the fourth vertex. -/
  | fourth (z : X) (u : ↥(breakingDisks I (P 0 3) (T 0) (T 3) z w))
      (q : ↥(holomorphicRectangles I J T x y v z))
  /-- Two triangles meet in a vertex `z` between `T 0` and `T 2`. -/
  | tall (z : X) (f : ↥(holomorphicTriangles I (K 0 1 2) (T 0) (T 1) (T 2) x y z))
      (g : ↥(holomorphicTriangles I (K 0 2 3) (T 0) (T 2) (T 3) z v w))
  /-- Two triangles meet in a vertex `z` between `T 1` and `T 3`. -/
  | flat (z : X) (f : ↥(holomorphicTriangles I (K 1 2 3) (T 1) (T 2) (T 3) y v z))
      (g : ↥(holomorphicTriangles I (K 0 1 3) (T 0) (T 1) (T 3) x z w))

variable {I P K J T} {x y v w : X}

/-- The sequence `p` of rectangles, given by their heights and maps, converges to the broken
rectangle. -/
def BrokenRectangle.IsLimit (p : ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)) :
    BrokenRectangle I P K J T x y v w → Prop
  | first _ u q => BreaksAtVertex u q p 0 1
  | second _ u q => BreaksAtVertex u q p 1 2
  | third _ u q => BreaksAtVertex u q p 2 3
  | fourth _ u q => BreaksAtVertex u q p 0 3
  | tall _ f g => BreaksTall f g p
  | flat _ f g => BreaksFlat f g p

/-- The curve `γ` is an **end of the space of holomorphic rectangles** in the class `φ`, **modelled
on the broken rectangle** `b`: it runs through an open part of the space, which is one-dimensional
there, and the rectangles in the class that converge to `b` are those that run out along `γ`.

See more: ozsvath-szabo-holomorphic-disks p.73
See more: ozsvath-szabo-holomorphic-disks p.74
Convention: an end of the topological space, without orientation, at which the parameter of `γ` goes to infinity; any class whose space is one-dimensional at the end, as for formal dimension one; maps converge uniformly on compact sets off the vertex where they break, and the part between two pieces to that vertex. -/
def IsRectangleEnd {φ : RectangleClass (T 0) (T 1) (T 2) (T 3) x y v w}
    (b : BrokenRectangle I P K J T x y v w) (γ : ℝ → ↥(rectangleModuli I J φ)) : Prop :=
  IsOpenEmbedding γ ∧ ∀ p : ℕ → ↥(rectangleModuli I J φ),
    b.IsLimit (fun n => (p n).1) ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ᶠ n in atTop, p n = γ (t n)

end Published5

end
