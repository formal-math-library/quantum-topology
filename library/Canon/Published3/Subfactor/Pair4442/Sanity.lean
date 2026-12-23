import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwo
import Canon.Published3.PrincipalGraph.OcneanuGraph
import Canon.Published3.Subfactor.Pair4442

/-!
# Tests for the pair of principal graphs of the 4442 subfactor

* the three ends of the long arms, the invertible bimodules, form a group of order three;
* the number of paths between opposite corners of the four-partite graph;
* comparison with the square `FarTopology.Subfactor.q4442Graded`.
-/

namespace Published3.Pair4442Sanity

open Published3.Subfactor

/-- Value. The invertible bimodules at the ends of the three long arms form the group of order
three, in which the dual of an element is its inverse. -/
theorem exists_group : ∃ e : Fin 3 → Vertex4442, Function.Injective e ∧
    (∀ i, e i ∈ ({some ⟨0, Fin.last 3⟩, some ⟨1, Fin.last 3⟩, some ⟨2, Fin.last 3⟩} :
      Finset Vertex4442)) ∧ ∀ i, pair4442.dual ⟨true, e i⟩ = ⟨true, e (-i)⟩ :=
  ⟨![some ⟨0, Fin.last 3⟩, some ⟨1, Fin.last 3⟩, some ⟨2, Fin.last 3⟩], by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Value. Two vertices at opposite corners of the four-partite graph have the same number of common
neighbours in either of the two other corners. -/
theorem sum_plus_eq_sum_minus (x y : Σ _ : Bool, Vertex4442) (h : x.1 ≠ y.1)
    (h' : (pair4442.dual x).1 ≠ (pair4442.dual y).1) :
    ∑ v, pair4442.ocneanuGraph.adj x ⟨true, v⟩ * pair4442.ocneanuGraph.adj ⟨true, v⟩ y =
      ∑ v, pair4442.ocneanuGraph.adj x ⟨false, v⟩ * pair4442.ocneanuGraph.adj ⟨false, v⟩ y := by
  revert x y
  decide +kernel

/-- The numbering of the vertices of even and of odd depth in the square `q4442Graded`. -/
def numbering : Fin 8 ⊕ Fin 7 → Vertex4442 :=
  Sum.elim
    ![some ⟨0, Fin.last 3⟩, some ⟨0, Fin.ofNat 4 1⟩, none, some ⟨1, Fin.ofNat 4 1⟩,
      some ⟨2, Fin.ofNat 4 1⟩, some ⟨3, Fin.last 1⟩, some ⟨1, Fin.last 3⟩, some ⟨2, Fin.last 3⟩]
    ![some ⟨0, Fin.ofNat 4 2⟩, some ⟨0, Fin.ofNat 4 0⟩, some ⟨2, Fin.ofNat 4 0⟩,
      some ⟨1, Fin.ofNat 4 0⟩, some ⟨3, Fin.ofNat 2 0⟩, some ⟨2, Fin.ofNat 4 2⟩,
      some ⟨1, Fin.ofNat 4 2⟩]

/-- Comparison. The four graphs of the square `q4442Graded` are those of the four-partite graph. -/
theorem exists_naming : ∃ n : Fin 8 ⊕ Fin 7 ≃ Vertex4442,
    (∀ x z, (FarTopology.Subfactor.q4442Graded.left x z).toNat =
      pair4442.ocneanuGraph.adj ⟨true, n (.inl x)⟩ ⟨true, n (.inr z)⟩) ∧
    (∀ x y, (FarTopology.Subfactor.q4442Graded.top x y).toNat =
      pair4442.ocneanuGraph.adj ⟨true, n (.inl x)⟩ ⟨false, n (.inr y)⟩) ∧
    (∀ z u, (FarTopology.Subfactor.q4442Graded.bottom z u).toNat =
      pair4442.ocneanuGraph.adj ⟨true, n (.inr z)⟩ ⟨false, n (.inl u)⟩) ∧
    ∀ y u, (FarTopology.Subfactor.q4442Graded.right y u).toNat =
      pair4442.ocneanuGraph.adj ⟨false, n (.inr y)⟩ ⟨false, n (.inl u)⟩ := by
  refine ⟨Equiv.ofBijective numbering (by decide +kernel), ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Published3.Pair4442Sanity
