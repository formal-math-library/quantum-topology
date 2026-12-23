/-
Proof that the Neumann–Zagier matrices are symplectic and of full rank.
-/
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.SpineCalculus.NeumannZagier.Proofs.OneCusp
import Canon.SpineCalculus.NeumannZagier.Statements

/-!
# Proof of the Neumann–Zagier step

For a one-cusped ideal triangulation there are as many edges as tetrahedra, and the matrices
`(A | B)` of any pair choice, deleted edge and loop of non-zero class satisfy that `A Bᵀ` is
symmetric and that `(A | B)` has full rank.

## Main results

* `SpineCalculus.neumannZagier_isSymm_rank_proved`: the Neumann–Zagier step.
-/

open scoped Manifold Matrix

namespace SpineCalculus

open TuraevViro

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The Neumann–Zagier matrices are symplectic and of full rank: proof of
`neumannZagier_isSymm_rank`.

Route: a combinatorial proof on the lines of Neumann's. One boundary torus gives one cusp
(`isOneCusped_of_boundaryTori`). The symplectic pairing of edge rows with each other and with
cusp curves vanishes (`shapePairing_edgeCount`, `shapePairing_edgeCount_turningRow`), and that of
two curves is the pairing on the cusp (`shapePairing_turningRow_turningRow`). Departures: in
place of the intersection form, nondegeneracy is proved by linear algebra on the sides of the cusp
triangulation (`mem_peripheralBoundaries_of_sum_mul_eq_zero`); the relations
among edge rows are the constants, as redundant weights are labellings of the one cusp
(`NeumannZagier.redundantWeights_eq_const`); the hyperbolic structure is not used. -/
theorem neumannZagier_isSymm_rank_proved (T : GluedTetrahedra M)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) (hT : T.IsOrientedIdeal)
    (S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      ∀ (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop),
        loopClass L ≠ 0 →
          (neumannZagierA T Q e t₀ L * (neumannZagierB T Q e t₀ L)ᵀ).IsSymm ∧
            (Matrix.fromCols (neumannZagierA T Q e t₀ L) (neumannZagierB T Q e t₀ L)).rank =
              Fintype.card T.Tet :=
  have hC := isOneCusped_of_boundaryTori hT hM
  ⟨card_edge_of_isOneCusped hC, fun Q e t₀ L hL => ⟨NeumannZagier.isSymm_neumannZagier hT Q e t₀ L,
    NeumannZagier.rank_neumannZagier hC Q e t₀ L hL⟩⟩

end SpineCalculus
