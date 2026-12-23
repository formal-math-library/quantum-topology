/-
Classical monodromy of Fock–Goncharov coordinates along closed curves, and evaluation of the
classical Fock–Goncharov torus.
-/
import Canon.QuantumTrace.SLn.NTriangulation
import Canon.Skein.SLn.Web
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Fock–Goncharov monodromy

The monodromy of the `SLₙ` local system with Fock–Goncharov coordinates along a closed curve is a
product of matrices: an edge matrix for every crossing of an edge and, for every passage through a
triangle, a left, right or U-turn matrix with a sign that records the full turns made there.  All
entries are built from chosen `n`-th roots `x` of the coordinates.

A step of a route is a quadruple `(f, a, turn, t)`: the curve enters the face `f` through its side
`a` and leaves through the side `a + 2` if `turn` is left (`some true`), around the vertex `a`,
through the side `a + 1` if it is right (`some false`), around the vertex `a + 1`, and through `a`
again if it is a U-turn (`none`); `t` is its turning integer.  A tight curve has only left and
right turns with `t = 0`, so its itinerary lists the triples `(f, a, left)`.

## Main definitions

* `Surface.IdealTriangulation.monodromy n x l`: the product of the matrices along a route.
* `Surface.IdealTriangulation.IsTightLoop α l`: the closed curve `α` has the itinerary `l` and
  runs inside each face along an embedded arc between two different sides.
* `Surface.IsGenericLoop I α`: a generically immersed closed curve.
* `Skein.FramedWeb.IsVerticalKnot W α`: a vertically framed knot over `α`.
* `Skein.FockGoncharovTorus.eval`: evaluation of the torus at `q = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- The side through which a step leaves its face, entered through the side `a`: the side `a + 2`
for a left turn and `a + 1` for a right turn. -/
def exitSide (a : Fin 3) (left : Bool) : Fin 3 :=
  bif left then a + 2 else a + 1

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
  {A : Type*} [CommRing A] {n : ℕ}

open Classical in
/-- The value of `x` at the small vertex of the face `f` with the barycentric coordinates `c`,
and `1` if these are not the coordinates of a small vertex, which never enters a matrix. -/
def coordinateAt (x : lam.smallVertices n → Aˣ) (f : F) (c : Fin 3 → ℕ) : Aˣ :=
  if h : (∀ k, c k < n) ∧ c 0 + c 1 + c 2 = n then
    x (lam.smallVertex f ⟨fun k => ⟨c k, h.1 k⟩, h.2⟩)
  else 1

/-- The `j`-th elementary edge matrix in the root `z` of `Z = z ^ n`: `z^(-j)` times the diagonal
matrix with `Z` in the first `j` places and `1` in the others. -/
def edgeSnake (j : ℕ) (z : Aˣ) : Matrix (Fin n) (Fin n) A :=
  ((z⁻¹ ^ j : Aˣ) : A) •
    Matrix.diagonal fun i : Fin n => if (i : ℕ) < j then ((z ^ n : Aˣ) : A) else 1

/-- The `(j + 1)`-st left elementary triangle matrix in the root `z` of `X = z ^ n`: `z^(-j)`
times the matrix with diagonal `X` (`j` times), then `1`, and one more entry `1` just right of
the first `1`. -/
def leftSnake (j : ℕ) (z : Aˣ) : Matrix (Fin n) (Fin n) A :=
  ((z⁻¹ ^ j : Aˣ) : A) • Matrix.of fun r c : Fin n =>
    if r = c then (if (r : ℕ) < j then ((z ^ n : Aˣ) : A) else 1)
    else if (r : ℕ) = j ∧ (c : ℕ) = j + 1 then 1 else 0

/-- The `(j + 1)`-st right elementary triangle matrix in the root `z` of `X = z ^ n`: `z^j`
times the matrix with diagonal `1`, then `X⁻¹` (`j` times), and one more entry `1` just left of
the last `1`. -/
def rightSnake (j : ℕ) (z : Aˣ) : Matrix (Fin n) (Fin n) A :=
  ((z ^ j : Aˣ) : A) • Matrix.of fun r c : Fin n =>
    if r = c then (if n ≤ (r : ℕ) + j then (((z ^ n)⁻¹ : Aˣ) : A) else 1)
    else if (r : ℕ) + j + 1 = n ∧ (c : ℕ) + j + 2 = n then 1 else 0

/-- The matrix of crossing the side `a` into the face `f`: the product over `j = 1, …, n - 1` of
the elementary edge matrices at the small vertices with `b a = j` on that side. -/
def crossingMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    Matrix (Fin n) (Fin n) A :=
  ((List.range (n - 1)).map fun j => edgeSnake (j + 1) (lam.coordinateAt x f fun k =>
    if k = a then j + 1 else if k = a + 1 then n - 1 - j else 0)).prod

/-- The matrix of a turn in the face `f` entered through the side `a`: for `i = n - 1` down to
`1` the product over `j = 1, …, i` of the left, or right, elementary matrices at the small vertex
with the coordinate `j - 1` at the vertex of the turn, `n - i` opposite the side `a` and
`i - j + 1` at the third vertex. -/
def turnMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    Matrix (Fin n) (Fin n) A :=
  ((List.range (n - 1)).reverse.map fun i => ((List.range (i + 1)).map fun j =>
    (bif left then leftSnake else rightSnake) j (lam.coordinateAt x f fun k =>
      if k = a + 2 then n - 1 - i
      else if k = (bif left then a else a + 1) then j else i + 1 - j)).prod).prod

/-- The matrix of the clockwise U-turn: antidiagonal, with alternating signs from `1` in the lower
left corner. -/
def uTurnMatrix (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r c : Fin n => if c = r.rev then (-1 : A) ^ (c : ℕ) else 0

/-- The matrix of a passage through the face `f` from the side `a`: the left, right or U-turn
matrix of the passage pulled tight, times `(-1) ^ ((n - 1) t)`, where the curve makes `t` full
turns to the right, or `2 t + 1` half turns if it returns to the side `a`. -/
def passageMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (turn : Option Bool) (t : ℤ) :
    Matrix (Fin n) (Fin n) A :=
  (((-1 : Aˣ) ^ (((n - 1 : ℕ) : ℤ) * t) : Aˣ) : A) •
    turn.elim (uTurnMatrix n) (lam.turnMatrix x f a)

/-- **The Fock–Goncharov monodromy** along a route of a closed curve transverse to the edges, in
`n`-th roots `x` of the coordinates: the product, in the order of the curve, of an edge matrix for
the crossing into each face and the matrix of the passage through it, left, right or U-turn with
the sign of its turning integer.  Its trace is the classical trace polynomial of the curve.  The
monodromy of the empty route is `1`.

Along tight curves it is the holonomy of one `SLₙ` local system on the surface, for even `n` up to
sign (`Surface.IdealTriangulation.exists_pathTransport_monodromy`), and in `PGLₙ` that of the framed
local system with the coordinates `x ^ n`, its flags being read clockwise at each triangle
(`FockGoncharov.exists_monodromy_isConj_transport`).

See more: douglas-quantum-traces-sl p.8
See more: douglas-quantum-traces-sl p.10
See more: douglas-quantum-traces-sl p.12
Convention: the source's formula reads of its immersed transverse curve only the route, one step for each crossing with turn and turning integer, so it is stated for every list of steps, a generalisation that gives the source's value on the route of a curve (`IsTightLoop` reads it off a tight one); matrices multiply from the left in the curve's order; edge coordinates are numbered right to left seen from the face left behind; a U-turn (none) has t = 0 if clockwise with no kink and t = -1 if counterclockwise, so the latter gives the transposed U. -/
def monodromy (n : ℕ) (x : lam.smallVertices n → Aˣ)
    (l : List (F × Fin 3 × Option Bool × ℤ)) : Matrix (Fin n) (Fin n) A :=
  (l.map fun s => lam.crossingMatrix x s.1 s.2.1 *
    lam.passageMatrix x s.1 s.2.1 s.2.2.1 s.2.2.2).prod

/-- The closed curve `α` is *tight*, in minimal position with respect to the triangulation, with
the itinerary `l`: it makes only left and right turns, being cut at finitely many times into
pieces, the `i`-th of which is the image in the face of the `i`-th step of an embedded arc of the
triangle, inside the triangle except for its ends, from the side by which the step enters to the
one by which it leaves, and at each cut the curve passes to another side of the same edge.  A tight
curve crosses the edges as rarely as a curve transverse to them can that is freely homotopic to it
(`Surface.IdealTriangulation.IsSmooth.isTightLoop_minimalPosition`).

See more: douglas-quantum-traces-sl p.11
See more: hiatt-quantum-traces p.5
Convention: this is the case of a pulled tight curve whose pieces are all left- or right-moving arcs, the itinerary of one step L or R for each crossing; a curve with a U-turn is not tight; the empty itinerary is not tight. -/
def IsTightLoop (α : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)) : Prop :=
  l ≠ [] ∧ ∃ (t : ℕ → ℝ) (η : ℕ → ℝ → idealTriangle), t l.length = t 0 + 1 ∧
    ∀ (i : ℕ) (hi : i < l.length),
      let s := l[i]
      let s' := l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
      t i < t (i + 1) ∧ ContinuousOn (η i) (Icc (t i) (t (i + 1))) ∧
      InjOn (η i) (Icc (t i) (t (i + 1))) ∧
      (∀ r ∈ Ioo (t i) (t (i + 1)), ∀ k, 0 < (η i r : Fin 3 → ℝ) k) ∧
      (η i (t i) : Fin 3 → ℝ) (s.2.1 + 2) = 0 ∧
      (η i (t (i + 1)) : Fin 3 → ℝ) (exitSide s.2.1 s.2.2 + 2) = 0 ∧
      (∀ r ∈ Icc (t i) (t (i + 1)), lam.faceMap s.1 (η i r) = α (r : AddCircle (1 : ℝ))) ∧
      lam.side s.1 (exitSide s.2.1 s.2.2) = lam.side s'.1 s'.2.1 ∧
      (s.1, exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)

end IdealTriangulation

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of the closed curve `α` at the time `t`, read in the model space. -/
def loopVelocity (α : C(AddCircle (1 : ℝ), M)) (t : ℝ) : E' :=
  mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => α (s : AddCircle (1 : ℝ))) t (1 : ℝ)

/-- The closed curve `α` in a surface is *generically immersed*: it is a smooth immersion whose only
self-intersections are transverse double points.  So its velocity vanishes nowhere, no three of its
times give the same point, and the velocities at two times that give the same point are independent.
On a surface without boundary the immersions are those of Mathlib
(`FurtherNotions.isGenericLoop_iff_isImmersion`).

See more: goldman-invariant-functions p.14
Convention: the surface may have a boundary, which the curve may touch; the formula makes sense in every manifold and is meant for surfaces, where independent velocities are transverse. -/
def IsGenericLoop (α : C(AddCircle (1 : ℝ), M)) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => α (s : AddCircle (1 : ℝ))) ∧
    (∀ t, loopVelocity I α t ≠ 0) ∧
    (∀ a b c, α a = α b → α b = α c → a = b ∨ b = c ∨ a = c) ∧
    ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ (t : AddCircle (1 : ℝ)) →
      α (s : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) →
      LinearIndependent ℝ ![loopVelocity I α s, loopVelocity I α t]

end Surface

namespace Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The web `W` is a *knot with blackboard framing over* the closed curve `α`: one circle, oriented
as `α` and lying over it at some heights, with constant vertical framing pointing upwards.  By
`Supplements.VerticalKnot.exists_isVerticalKnot` every knot diagram on the curve is that of such a
knot.

See more: douglas-quantum-traces-sl p.25
See more: le-yu-quantum-traces-sl p.28
Convention: α is the knot's oriented projection, recorded as uses need it and unique up to parametrisation: W has blackboard framing iff some α fits. No genericity is asked; vertical position adds IsGenericLoop where used. S × ℝ stands for S × (0, 1); any upward vector gives the framing. -/
def FramedWeb.IsVerticalKnot {n : ℕ} (W : FramedWeb I S n) (α : C(AddCircle (1 : ℝ), S)) : Prop :=
  ∃ c : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
    IsWebParam n (fun _ : Fin 1 => c) (Fin.elim0 : Fin 0 → _) ∧
      W.frames = webFrames (fun _ : Fin 1 => c) (Fin.elim0 : Fin 0 → _) ∧
      W.vertices = ∅ ∧ (∀ k, W.states k = ∅) ∧
      ∀ t : ℝ, (c t).proj.1 = α (t : AddCircle (1 : ℝ)) ∧
        ∃ r : ℝ, 0 < r ∧ (c t).2 = ((0, r) : E' × ℝ)

variable {R : Type*} [CommRing R] {S' : Type*} [TopologicalSpace S'] {F E : Type*} [Fintype F]
  {A : Type*} [CommRing A] [Algebra R A]

/-- **Evaluation of the classical Fock–Goncharov torus.**  At `w = 1` the torus is the algebra of
Laurent polynomials in the `x_v`; an assignment of units `x` of a commutative algebra `A` to the
small vertices gives the algebra homomorphism with `x^k ↦ ∏ x v ^ k v`.

See more: le-yu-quantum-traces-sl p.72 -/
def FockGoncharovTorus.eval {lam : Surface.IdealTriangulation S' F E} {n : ℕ}
    (x : lam.smallVertices n → Aˣ) : FockGoncharovTorus R 1 lam n →ₐ[R] A :=
  QuantumTorus.lift (fun k => ((∏ v, x v ^ k v : Aˣ) : A))
    (fun a b => by
      rw [one_zpow, Units.val_one, one_smul, ← Units.val_mul, ← Finset.prod_mul_distrib]
      simp only [Pi.add_apply, zpow_add])
    (by simp)

end Skein
