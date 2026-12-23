import Canon.Topology.Knot.FiniteType.ChordDiagram.Tree
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space.Widening.FurtherChecks2

noncomputable section

namespace CircleForestOne

open JacobiDiagram

/-- For one block, `T^1_m` is `T_m` carried into the disjoint-union algebra: with `m = k + 2`,
the only partition of the `m` points into one block of at least two points is the whole set,
laid in increasing order, and `T^1_m` is the image of `T_m ∈ A(m)` under the linear map that
sends the class of a diagram `D` to the class of `D`.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one_eq_ofJacobiSpace (R : Type*) [Field R] [CharZero R] (k : ℕ) :
    JacobiAlgebra.circleForest R 1 (k + 2) =
      JacobiAlgebra.ofJacobiSpace R (Fin (k + 2)) (JacobiSpace.circleTree R k) := by
  have hu : (Finset.univ : Finset (Fin (k + 2))) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hc : (Finset.univ : Finset (Fin (k + 2))).card = k + 2 := by simp
  rw [JacobiAlgebra.circleForest, Finset.sum_eq_single_of_mem (Finpartition.indiscrete hu)]
  · change (∏ B ∈ {Finset.univ}, _) = _
    rw [Finset.prod_singleton, Finset.sum_eq_single_of_mem k (by simp) (fun j _ hj =>
      dif_neg (by simp only [Finset.card_univ, Fintype.card_fin]; omega)), dif_pos hc]
    have he : ⇑(Finset.univ.orderEmbOfFin hc) = id := (Finset.orderEmbOfFin_unique hc
      (f := id) (fun _ => Finset.mem_univ _) strictMono_id).symm
    rw [JacobiAlgebra.placedTree, he, JacobiSpace.circleTree, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, JacobiAlgebra.ofJacobiSpace_mk]
    rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Finpartition.indiscrete]⟩
  · intro P hP hne
    exfalso
    apply hne
    obtain ⟨hn, -⟩ := (Finset.mem_filter.1 hP).2
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hn
    have hs := P.sum_card_parts
    rw [hB, Finset.sum_singleton] at hs
    ext1
    rw [hB, Finset.eq_of_subset_of_card_le (Finset.subset_univ B) hs.ge]
    rfl

end CircleForestOne
