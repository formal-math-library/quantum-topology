/-
The form of a graph with one-forms on its leaves, on the configurations of a three-manifold.
-/
import Canon.Jacobi.Diagram
import Mathlib.Data.Prod.Lex
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# The form of a graph with leaves

The Feynman graphs of a topological field theory on a three-manifold have trivalent vertices and
leaves.  The edges between two vertices carry the propagator, a two-form on the pairs of points, and
the leaves carry one-forms.  The product of these forms is a form on the configurations of the
vertices; when a graph is cut into pieces, the leaves are the halves of the edges that were cut.

## Main definitions

* `Published2.LeafForm.product`: the product of the propagators and of the forms on the leaves.
-/

open scoped Manifold ContDiff
open Jacobi

noncomputable section

namespace Published2.LeafForm

variable {m : ℕ} {L M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The half-edges at the trivalent vertices that are the first halves of an edge between two of
them, in the order by vertex and then by the place at the vertex. -/
def tails (D : Diagram (Fin m) L) : Finset (Fin m × Fin 3) :=
  open Classical in
  Finset.univ.filter fun h => ∃ h', D.pair (Sum.inl h) = Sum.inl h' ∧ toLex h < toLex h'

/-- The factor of a half-edge `h` at a trivalent vertex, for vectors `w a` that give a velocity to
every vertex: the value of the propagator `η h` on the vectors `w h` and `w h'` when `h` is the
first half of an edge with other half `h'`, and the value of the one-form `β l` on the vector `w h`
when `h` is at the leaf `l`. -/
def factor (D : Diagram (Fin m) L)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : L → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) (h : Fin m × Fin 3) : ℝ :=
  match D.pair (Sum.inl h) with
  | Sum.inl h' => if toLex h < toLex h' then η h (x h.1, x h'.1) ![(w h h.1, w h h'.1),
      (w h' h.1, w h' h'.1)] else 1
  | Sum.inr l => β l (x h.1) (w h h.1)

/-- The **product of the forms on the edges and on the leaves** of a uni-trivalent graph `D`, a form
on the configurations of its trivalent vertices in the three-manifold `M`: every edge between two
trivalent vertices, with first half `h`, pulls back its propagator `η h`, a two-form on the pairs of
points, and every leaf `l` pulls back the one-form `β l` from the position of its vertex.

The value is taken at the positions `x` of the vertices, on as many vectors as there are half-edges
at the trivalent vertices: `w a`, for a half-edge `a`, gives a velocity to every vertex, and the
vectors are listed edge by edge and leaf by leaf, just as the forms.  It is the sum over the
permutations of the half-edges, with their signs, of the products of the values of the forms,
divided by `2` to the number of edges between trivalent vertices.

See more: cmr-perturbative-quantum-gauge p.50
Convention: the case of Chern-Simons theory without Lie algebra factors: trivalent vertices, one-forms on the leaves; a propagator for each edge, all equal when there is only one; the first half of an edge comes first by vertex and place; edges that join two legs are ignored. -/
def product (D : Diagram (Fin m) L)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : L → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((2 : ℝ) ^ (tails D).card)⁻¹ * ∑ σ : Equiv.Perm (Fin m × Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h, factor D η β x (w ∘ σ) h

end Published2.LeafForm
