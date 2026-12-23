/-
Contraction of tensors along a trivalent graph, and the sign of the orderings of its half-edges.
-/
import Canon.Published2.RozanskyWitten.SymplecticTensors

/-!
# Contraction along a trivalent graph

The set `H` of half-edges of a closed trivalent graph can be listed in two ways: two on each edge,
by a bijection `edge`, and three at each vertex, by a bijection `slot`.  Tensors of rank three at
the vertices are contracted along the edges with an antisymmetric tensor `π`.  If the tensors at the
vertices are the values of forms of degree one, the contraction is made alternating in their
arguments and gives a form whose degree is the number of vertices.  The contraction and the form
depend on the orders in the lists by a sign.

## Main definitions

* `Published2.RozanskyWitten.fullContraction edge slot π T`: the contraction, a number.
* `Published2.RozanskyWitten.contractedForm edge slot π φ`: the contraction of tensor valued
  one-forms.
* `Published2.RozanskyWitten.contractedField σ hσ edge slot Φ`: the same at every point of a
  manifold with a holomorphic symplectic form `σ`, contracted with `σ⁻¹`.
* `Published2.RozanskyWitten.orientationSign slot edge`: the sign that compares the two lists.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.RozanskyWitten

open Manifold

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J]

/-- The **full contraction** of tensors `T v` of rank three at the vertices `v` of a closed
trivalent graph with the tensor `π` on every edge: the sum, over all labellings of the half-edges by
indices, of the product of the components of `π` on the edges and of the `T v` at the vertices.  The
graph is given by its half-edges, listed by `edge` as the first and the second end of each edge and
by `slot` as the three slots of each vertex.

See more: rozansky-witten-hyper-kahler-geometry p.22
See more: kapranov-rozansky-witten-invariants p.27
Convention: the sign of the orders is left out, see `Published2.RozanskyWitten.orientationSign`, and so is the fourth slot of each vertex, which is fed to the zero modes; no symmetry of `π` or of the `T v` is asked. -/
def fullContraction {V ι K : Type*} [Fintype V] [Fintype ι] [CommSemiring K]
    (edge : J × Fin 2 ≃ H) (slot : V × Fin 3 ≃ H) (π : Matrix ι ι K) (T : V → (Fin 3 → ι) → K) : K :=
  ∑ l : H → ι, (∏ j, π (l (edge (j, 0))) (l (edge (j, 1)))) * ∏ v, T v fun s => l (slot (v, s))

variable {m q : ℕ}

/-- The **contracted form** of `q` one-forms `φ i` with values in covariant tensors of rank three,
placed at the `q` vertices of a closed trivalent graph: the full contraction, with `π` on every
edge, of the tensors `φ i (u i)`, made alternating in the vectors `u`.

See more: rozansky-witten-hyper-kahler-geometry p.45
Convention: to make alternating is to take the signed sum over all orders of the arguments, without a factor; the tensors are written in the standard basis. -/
def contractedForm (edge : J × Fin 2 ≃ H) (slot : Fin q × Fin 3 ≃ H) (π : Matrix (Fin m) (Fin m) ℂ)
    (φ : Fin q → EuclideanSpace ℂ (Fin m) [⋀^Fin 1]→L[ℝ]
      CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) :
    EuclideanSpace ℂ (Fin m) [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization
    (∑ l : H → Fin m, (∏ j, π (l (edge (j, 0))) (l (edge (j, 1)))) •
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin q) ℂ).compContinuousLinearMap fun i =>
        ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => EuclideanSpace ℂ (Fin m)) ℂ
          fun s => EuclideanSpace.single (l (slot (i, s))) (1 : ℂ)).restrictScalars ℝ).comp
          ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℂ (Fin m))
            (CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) (0 : Fin 1)).symm (φ i)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]

/-- The **contraction along a trivalent graph** of one-forms `Φ i` on a complex manifold, with
values in covariant tensors of rank three, by a holomorphic symplectic form `σ`: the form of degree
`q` whose value at `y` is the contracted form of the `Φ i y` with the bivector `σ⁻¹` on every edge,
in the chart at `y`.

See more: kapranov-rozansky-witten-invariants p.29
See more: rozansky-witten-hyper-kahler-geometry p.45
Convention: the sign of the orders is left out; the form `σ` need only be holomorphic and nondegenerate; the `Φ i` may differ from each other. -/
def contractedField
    (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ)
    (hσ : IsNondegenerateHolomorphicTwoForm σ) (edge : J × Fin 2 ≃ H) (slot : Fin q × Fin 3 ≃ H)
    (Φ : Fin q → (y : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 1]→L[ℝ]
      CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) :
    (y : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin q]→L[ℝ] ℂ := fun y =>
  contractedForm edge slot
    (inverseForm σ hσ y (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y y)) fun i => Φ i y

/-- The **sign of the orders** in the two lists of the half-edges of a closed trivalent graph with
`2k` vertices: the sign of the permutation that takes the list by vertices, three half-edges at
each, to the list by edges, two half-edges on each.

See more: rozansky-witten-hyper-kahler-geometry p.22
See more: kapranov-rozansky-witten-invariants p.27
Convention: the lists are read in lexicographic order; with one more slot in front at each vertex, as for the zero modes, the sign changes by `(-1)^k`. -/
def orientationSign {k : ℕ} (slot : Fin (2 * k) × Fin 3 ≃ H) (edge : Fin (3 * k) × Fin 2 ≃ H) : ℤˣ :=
  Equiv.Perm.sign <| slot.symm.trans <| finProdFinEquiv.trans <|
    (finCongr (by omega : 2 * k * 3 = 3 * k * 2)).trans <| finProdFinEquiv.symm.trans edge

end Published2.RozanskyWitten

end
