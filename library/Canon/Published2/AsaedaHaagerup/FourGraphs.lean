import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.Published2.PrincipalGraphPair.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The four graphs of the Asaeda–Haagerup subfactor

The subfactor of Asaeda and Haagerup, of index `(5 + √17) / 2`, has a pair of principal graphs, with
fifteen and twelve vertices. Its biunitary connection lives on the four graphs that this pair forms
around a square.

Vertices are numbered as in `PointedGraph.asaedaHaagerup` and `PointedGraph.asaedaHaagerupDual`. In
the labels of the paper, `0, …, 14` are `∗, a, b, c, d, e, d̃, c̃, b̃, ã, ∗̃, f, g, h, h̃` in the
first graph, and `0, …, 11` are `1, a, 2, c, 3, e, 5, g, 6, ã, 4, c̃` in the second.

## Main definitions

* `Published2.AsaedaHaagerup.beta`: the square root of the index.
* `Published2.AsaedaHaagerup.graphPair`: the pair of graphs with its dual data.
* `Published2.AsaedaHaagerup.weight`: the Perron–Frobenius weights.
* `Published2.AsaedaHaagerup.fourGraphs`: the four graphs with these weights.
-/

namespace Published2.AsaedaHaagerup

open Published2.PointedGraph

/-- The square root `β` of the index `(5 + √17) / 2` of the Asaeda–Haagerup subfactor.

See more: asaeda-haagerup-exotic-subfactors p.42 -/
noncomputable def beta : ℝ := √((5 + √17) / 2)

private theorem isLevel_principal : IsLevel PointedGraph.asaedaHaagerup
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8] :=
  ⟨rfl, by decide, by decide⟩

private theorem isLevel_dualPrincipal : IsLevel PointedGraph.asaedaHaagerupDual
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] :=
  ⟨rfl, by decide, by decide⟩

/-- The Asaeda–Haagerup pair of principal graphs with its dual data. The even vertices `b̃` and
`h̃` of the first graph are dual to each other, and all other even vertices of the two graphs are
self-dual. The odd vertices `a, c, e, c̃, g, ã` of one graph are dual to those with the same labels
in the other.

See more: jones-morrison-snyder-index-5 p.21
See more: jones-morrison-snyder-index-5 p.7
See more: asaeda-haagerup-exotic-subfactors p.42 -/
def graphPair : PrincipalGraphPair (Fin 15) (Fin 12) where
  principal := .asaedaHaagerup
  dualPrincipal := .asaedaHaagerupDual
  isConnected_principal := isLevel_principal.isConnected
  isConnected_dualPrincipal := isLevel_dualPrincipal.isConnected
  depth_ne_principal _ _ := isLevel_principal.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_dualPrincipal.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 5, .inl 6, .inr 11, .inl 14, .inr 9, .inl 10,
      .inl 11, .inr 7, .inl 13, .inl 8]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inl 5, .inr 6, .inl 12, .inr 8, .inl 9, .inr 10,
      .inl 7]
  dual_dual := by decide
  depth_dual x := by
    have key : ∀ y, Sum.elim (depth PointedGraph.asaedaHaagerup)
        (depth PointedGraph.asaedaHaagerupDual) y =
        (Sum.elim ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8]
          ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] y : ℕ) :=
      Sum.rec isLevel_principal.depth_eq isLevel_dualPrincipal.depth_eq
    rw [key, key]
    congr 1
    revert x
    decide
  isLeft_dual_inl v := by
    rw [isLevel_principal.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_dualPrincipal.mem_evenVertices]
    revert w
    decide

/-- The Perron–Frobenius weights of the vertices of the two graphs, as polynomials in `β`.

See more: asaeda-haagerup-exotic-subfactors p.42 -/
noncomputable def weight : Fin 15 ⊕ Fin 12 → ℝ :=
  Sum.elim
    ![1, beta, beta ^ 2 - 1, beta ^ 3 - 2 * beta, 2 * beta ^ 2 - 1, beta ^ 3 + beta,
      2 * beta ^ 2 - 1, beta ^ 3 - 2 * beta, beta ^ 2 - 1, beta, 1, 2 * beta ^ 2, beta ^ 3 - beta,
      beta ^ 2 - 1, beta ^ 2 - 1]
    ![1, beta, beta ^ 2 - 1, beta ^ 3 - 2 * beta, 2 * beta ^ 2 - 1, beta ^ 3 + beta,
      3 * beta ^ 2 - 2, beta ^ 3 - beta, beta ^ 2, beta, beta ^ 2 + 1, beta ^ 3 - 2 * beta]

private theorem four_lt_beta_sq : 4 < beta ^ 2 := by
  have h : (4 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [beta, Real.sq_sqrt (by positivity)]
  linarith

/-- The weights are positive. -/
theorem weight_pos (x : Fin 15 ⊕ Fin 12) : 0 < weight x := by
  have h1 : 0 < beta := Real.sqrt_pos.2 (by positivity)
  have h2 := four_lt_beta_sq
  have h3 : 0 < beta ^ 3 - 2 * beta := by nlinarith
  have h4 : 1 < |beta| := by rw [abs_of_pos h1]; nlinarith
  rcases x with x | x <;> fin_cases x <;> simp [weight] <;> nlinarith

/-- The four graphs of the Asaeda–Haagerup connection, with their Perron–Frobenius weights.

See more: asaeda-haagerup-exotic-subfactors p.42 -/
noncomputable def fourGraphs : Paragroup.FourGraphs (Fin 15) (Fin 12) :=
  graphPair.fourGraphs weight weight_pos

end Published2.AsaedaHaagerup
