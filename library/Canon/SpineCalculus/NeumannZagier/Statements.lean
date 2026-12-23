/-
The symplectic and rank properties of the Neumann–Zagier matrices, and combinatorial flattenings.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.BoundaryTori
import Canon.SpineCalculus.NeumannZagier
import Canon.SpineCalculus.SimpleLoop
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Neumann–Zagier matrices and flattenings of one-cusped ideal triangulations

In both results `M` is the compact manifold and the manifold of the source is its interior.
-/

open scoped Manifold Matrix

namespace SpineCalculus

open TuraevViro

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The Neumann–Zagier matrices are symplectic and of full rank.**  Let the interior of `M`,
a compact orientable 3-manifold whose boundary is one torus, be complete hyperbolic of finite
volume, and `T` an ideal triangulation of it with `N` tetrahedra.  Then `T` has `N` edges, and for
every choice of the pairs of edges that carry the shapes, of the deleted edge and of a peripheral
loop `L` with non-zero class, `A Bᵀ` is symmetric and `(A | B)` has rank `N`.

Catalogue: qt-thm-w-step-neumann-zagier-symplectic-rank
Convention: the orientation is the one of the numberings of the vertices, fixed by `hT`; every normal loop with non-zero class is allowed, in particular each oriented essential simple closed curve in normal position. -/
theorem neumannZagier_isSymm_rank (T : GluedTetrahedra M)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) (hT : T.IsOrientedIdeal)
    (S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      ∀ (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop),
        loopClass L ≠ 0 →
          (neumannZagierA T Q e t₀ L * (neumannZagierB T Q e t₀ L)ᵀ).IsSymm ∧
            (Matrix.fromCols (neumannZagierA T Q e t₀ L) (neumannZagierB T Q e t₀ L)).rank =
              Fintype.card T.Tet :=
  sorry

/-- **Combinatorial flattenings with vanishing peripheral values exist.**  Let `T` be an ideal
triangulation of the interior of a compact orientable 3-manifold `M` whose boundary is one torus,
and `L`, `L'` oriented simple normal loops on the cusp whose classes form a basis of its first
homology.  Then one triple of integer vectors sums to `1` in each tetrahedron, to `2` around each
of the edges, as many as tetrahedra, and to `0` along each of the loops.

Catalogue: qt-thm-w-step-combinatorial-flattening-existence
Convention: the orientation is the one of the numberings of the vertices, fixed by `hT`; the loops are the simple closed curves in normal position, which are essential as their classes form a basis; the three vectors are the values at the three edge types. -/
theorem exists_combinatorialFlattening (T : GluedTetrahedra M)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) (hT : T.IsOrientedIdeal)
    (L L' : T.CuspLoop) (hL : IsSimpleLoop L) (hL' : IsSimpleLoop L')
    (hbasis : Function.Bijective fun c : ℤ × ℤ => c.1 • loopClass L + c.2 • loopClass L') :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      ∃ f, T.IsCombinatorialFlattening L f ∧ T.IsCombinatorialFlattening L' f :=
  sorry

end SpineCalculus
