/-
The spike-counting matrix of an ideal triangulation and its antisymmetric bilinear form.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The spike-counting form of an ideal triangulation

The edges of an ideal triangulation cut the surface into triangles whose corners are missing.
Near each missing corner a triangle narrows to a spike that runs out towards a puncture; a
spike lies between two sides of its triangle, so it has an edge on its left and an edge on its
right as one moves towards its tip.  Counting the spikes with given edges on the left and on
the right, and taking the difference of the counts for the two orders, gives an antisymmetric
integer matrix indexed by the edges, and with it an antisymmetric bilinear form on the integer
vectors indexed by the edges.  This form is the one that governs the commutation of the
generators of the Chekhov–Fock algebra.

## Main definitions

* `Surface.IdealTriangulation.spikeCount`: the number of spikes with a given edge on the left
  and a given edge on the right.
* `Surface.IdealTriangulation.spikeMatrix`: the antisymmetric matrix of the differences.
* `Surface.IdealTriangulation.spikeForm`: the bilinear form with this matrix.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]

/-- The number `a i j` of spikes of the ideal triangulation `T` that have the edge `i` on the
left and the edge `j` on the right, for somebody moving inside the spike towards its tip.

Each face has three spikes, one at each of its missing corners.  The spike of the face `f` at
its corner `k + 1` lies between the sides `k` and `k + 1` of `f`; the sides being listed
counterclockwise, it has the side `k + 1` on the left and the side `k` on the right.  So the
spikes counted are the pairs `(f, k)` with the side `k + 1` of `f` on `i` and the side `k` of
`f` on `j`. -/
def spikeCount (T : IdealTriangulation S F E) (i j : E) : ℕ :=
  Fintype.card {p : F × Fin 3 // T.side p.1 (p.2 + 1) = i ∧ T.side p.1 p.2 = j}

/-- The *spike-counting matrix* `Σ` of the ideal triangulation `T`, with rows and columns
indexed by the edges: its entry at the edges `i`, `j` is `σ i j = a i j - a j i`, where
`a i j` is the number `Surface.IdealTriangulation.spikeCount` of spikes with `i` on the left
and `j` on the right. -/
def spikeMatrix (T : IdealTriangulation S F E) : Matrix E E ℤ :=
  Matrix.of fun i j => (T.spikeCount i j : ℤ) - T.spikeCount j i

/-- The *spike-counting form* `σ` of an ideal triangulation `T` with finitely many edges: the
integer bilinear form on the integer vectors indexed by the edges whose matrix is the
spike-counting matrix `Σ = (σ i j)` of `T`, so that `σ x y` is the sum of `x i * σ i j * y j`
over all pairs of edges `i`, `j`.

Here `σ i j = a i j - a j i`, and `a i j` is the number of spikes of the complement of the
edges which, followed towards their tip, have the edge `i` on the left and the edge `j` on the
right; a spike is a corner of a face, and `i = j` is allowed.  The matrix is antisymmetric with
entries between `-2` and `2`, and the form is antisymmetric.

See more: bonahon-liu-quantum-teichmuller-representations p.6; bonahon-liu-quantum-teichmuller-representations p.6
Convention: left and right are those of the orientation in which the sides `0, 1, 2` of every face follow each other counterclockwise, as `Surface.IdealTriangulation` lists them; sides may be unglued, so surfaces with boundary are included, where the source has punctures only. -/
def spikeForm [Fintype E] (T : IdealTriangulation S F E) : LinearMap.BilinForm ℤ (E → ℤ) :=
  Matrix.toBilin' T.spikeMatrix

end Surface.IdealTriangulation
