/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.ArmSquareConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.ArmSquareDepthFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.ArmSquareFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.ArmSquareRight
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthEightConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthEightExchange
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthFourConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthFourRight
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthFourSquare
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthTwoAlgebra
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthTwoConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.DepthTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldFlat.ExchangedArmFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Rows
import Canon.Subfactor.SmallIndex.Proofs.ExtendedHaagerupModel

/-!
# The extended Haagerup subfactor exists

The biunitary connection on the two extended Haagerup graphs gives a subfactor of this index with
these two graphs, not self-dual: its eight even objects are made from three connections of the
first graph to itself, whose products have the flat fields that the table of 2-step paths asks.

## Main statement

* `SmallIndexSubfactors.exists_extendedHaagerup`
-/

open CategoryTheory MonoidalCategory Limits Subfactor Module

universe u

namespace SmallIndexSubfactors

open ExtendedHaagerup

/-- **The extended Haagerup subfactor**: an extremal inclusion of the index of extended Haagerup
with the two extended Haagerup graphs, not self-dual. -/
theorem exists_extendedHaagerup :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        N.IsPrincipalGraph M PointedGraph.extendedHaagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.extendedHaagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M := by
  have hK := isConnected_graph
  have pos : ∀ {γ γ' : ConnCat graph},
      (∃ c, c ∈ Connection.Flat (K := graph) (L := graph) γ γ' ∧ c ≠ 0) →
        0 < finrank ℂ (γ ⟶ γ') :=
    fun ⟨_, hc, h0⟩ => finrank_hom_pos_of_mem_flat hK hc h0
  have iso : ∀ {γ γ' : ConnCat graph},
      (∃ c, c ∈ Connection.Flat (K := graph) (L := graph) γ γ' ∧ c ≠ 0) →
      ∑ x, rowAt γ (0 : Fin 14) x * rowAt γ (0 : Fin 14) x ≤ 1 →
      ∑ x, rowAt γ' (0 : Fin 14) x * rowAt γ' (0 : Fin 14) x ≤ 1 → Nonempty (γ ≅ γ') :=
    fun ⟨_, hc, h0⟩ h h' => nonempty_iso_of_mem_flat hK _ h h' hc h0
  obtain ⟨S⟩ := conn.nonempty_sectorModel hK one_lt_β
  let _ : MonObj algebraObj := conn.monObj
  have h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1 := by
    refine S.finrank_unit_hom_eq_one (Connection.finite_hom hK)
      ((Connection.finrank_hom_le_sum_count hK _ _ (0 : Fin 14)).trans ?_)
    decide +kernel
  exact exists_extendedHaagerup_of_connection conn hK one_lt_β dim_conn_mul_dim_dual h1
    fun Φ _ _ _ _ _ hK' hΦ e => exists_evenObjects_of_sub hK algebraObj depthTwo depthFour armEnd
      (0 : Fin 14) rowVertex rowVertex_injective rfl rowAt_depthTwo rowAt_depthFour rowAt_armEnd
      rowAt_armEnd_column rowAt_armEnd_end rowAt_depthTwo_end rowAt_depthTwo_end' rowAt_algebraObj
      (nonempty_connDual_comp_dual_iso conn) (h1 ▸ Nat.one_pos) (pos exists_depthTwoAlgebra)
      (iso exists_depthTwoConj (by decide +kernel) (by decide +kernel))
      (iso exists_depthFourConj (by decide +kernel) (by decide +kernel))
      (iso exists_armSquareConj (by decide +kernel) (by decide +kernel))
      (iso exists_depthEightConj (by decide +kernel) (by decide +kernel))
      (iso exists_depthEightExchange (by decide +kernel) (by decide +kernel))
      (pos exists_depthTwoSquare) (pos exists_depthFourSquare) (pos exists_depthFourRight)
      (pos exists_armSquareDepthFour) (pos exists_armSquareRight) (pos exists_armSquareFour)
      (pos exists_exchangedArmFour) Φ hK' hΦ e

end SmallIndexSubfactors
