/-
The Feynman rules of perturbative Chern-Simons theory.
-/
import Canon.Topology.FiberBundle.Principal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The Feynman rules of perturbative Chern–Simons theory

A copy of a kernel `L` is put on each edge of a graph, an edge from a vertex to itself carrying the
smooth part `ρ` of the kernel on the diagonal.  The indices of the Lie algebra are put in a
Grassmann algebra with one copy of the Lie algebra for each vertex, and are contracted with the
structure constants at one vertex after the other.

## Main definitions

* `StatementNotions.edgeForm`: half of the form on an edge.
* `StatementNotions.totalTrace`: the contraction at all vertices.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V N : ℕ}

/-- The structure constant `f_abc = B [T_a, T_b] T_c` of the Lie algebra of `G`. -/
def bracketConstant (B : LinearMap.BilinForm ℝ E) (T : Basis (Fin N) ℝ E) (a b c : Fin N) : ℝ :=
  let x : GroupLieAlgebra I G := T a
  let y : GroupLieAlgebra I G := T b
  let z : GroupLieAlgebra I G := ⁅x, y⁆
  B z (T c)

/-- The generator `j^a_(i)` of the Grassmann algebra on `V` copies of the Lie algebra. -/
def vertexGenerator (T : Basis (Fin N) ℝ E) (i : Fin V) (a : Fin N) :
    ExteriorAlgebra ℝ (Fin V → E) :=
  ExteriorAlgebra.ι ℝ (Pi.single i (T a))

/-- The interior product `∂/∂j^a_(i)` with the dual basis vector to `j^a_(i)`. -/
def vertexDerivative (T : Basis (Fin N) ℝ E) (i : Fin V) (a : Fin N) :
    Module.End ℝ (ExteriorAlgebra ℝ (Fin V → E)) :=
  CliffordAlgebra.contractLeft (T.coord a ∘ₗ LinearMap.proj i)

/-- The contraction `Tr_i = π_i ∘ f_abc ∂/∂j^a_(i) ∂/∂j^b_(i) ∂/∂j^c_(i)` at the vertex `i`, where
`π_i` is the projection to the elements of degree zero in the copy `i`. -/
def vertexTrace (B : LinearMap.BilinForm ℝ E) (T : Basis (Fin N) ℝ E) (i : Fin V) :
    Module.End ℝ (ExteriorAlgebra ℝ (Fin V → E)) :=
  (ExteriorAlgebra.map (LinearMap.pi fun k => if k = i then 0 else LinearMap.proj k)).toLinearMap *
    ∑ a, ∑ b, ∑ c, bracketConstant I G B T a b c •
      (vertexDerivative T i a * vertexDerivative T i b * vertexDerivative T i c)

/-- The contraction `Tr_1 ∘ ⋯ ∘ Tr_V` at all vertices, with values in the real numbers. -/
def totalTrace (B : LinearMap.BilinForm ℝ E) (T : Basis (Fin N) ℝ E)
    (z : ExteriorAlgebra ℝ (Fin V → E)) : ℝ :=
  ExteriorAlgebra.algebraMapInv ((List.ofFn fun i : Fin V => vertexTrace I G B T i).prod z)

variable {G} {P : PrincipalBundle G M}

/-- Half of the value on the tangent vectors `w`, `w'` of `M^V` at the configuration `x` of the
two-form `L_ab(x_i, x_j) j^a_(i) j^b_(j)`, read at the points `q` of the fibres, with `ρ` in place of
`L` for `i = j`.  In a product of two-forms `w`, `w'` occur in both orders. -/
def edgeForm (T : Basis (Fin N) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) (x : Fin V → M) (i j : Fin V) (w w' : Fin V → EuclideanSpace ℝ (Fin 3)) :
    ExteriorAlgebra ℝ (Fin V → E) :=
  (2 : ℝ)⁻¹ • ∑ a, ∑ b, (if i = j then ρ (q (x i)) ![w i, w' i] (T a) (T b)
    else L (q (x i)) (q (x j)) ![(w i, w j), (w' i, w' j)] (T a) (T b)) •
      (vertexGenerator T i a * vertexGenerator T j b)

/-- The vectors of the frame `u` of `M^V`, the vector `u (v, i)` being tangent to the factor `v`,
listed in the order of the factors and numbered by the ends of the edges in their order. -/
def frameVector {n : ℕ} (u : Fin (2 * n) × Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : Fin (3 * n) × Fin 2) : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
  let k := finProdFinEquiv.symm (Fin.cast (by omega) (finProdFinEquiv h) : Fin (2 * n * 3))
  Pi.single k.1 (u k)

end StatementNotions

end
