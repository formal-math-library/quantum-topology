import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.DihedralSubfactor

/-!
# Tests for the principal graphs of the dihedral subfactor of index five

The depths and dimensions of the vertices, the index, the associativity constraint, and the
representations of the dihedral group from which the graph comes.
-/

namespace Published2.DihedralSubfactor.Sanity

open Published2.PointedGraph

/-- Value. The depths of the six vertices. -/
theorem depth_principalGraph (v : Fin 6) :
    depth principalGraph v = (![0, 1, 2, 2, 3, 4] v : ℕ) :=
  IsLevel.depth_eq ⟨rfl, by decide, by decide⟩ v

/-- Value. The edges, as a matrix. -/
theorem adj_principalGraph : principalGraph.adj =
    ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0],
      ![0, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 1, 0]] := by
  decide

/-- Value. The numbers `1, √5, 2, 2, √5, 1` form an eigenvector with the eigenvalue `√5`. -/
theorem sum_adj_mul (v : Fin 6) :
    ∑ w, (principalGraph.adj v w : ℝ) * ![1, √5, 2, 2, √5, 1] w =
      √5 * ![1, √5, 2, 2, √5, 1] v := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [adj_principalGraph]
  fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith

/-- Value. The dimensions of the six vertices. The squares at even vertices add up to `10`, the
order of the group, and so do those at odd vertices. -/
theorem perronVector_principalGraph :
    perronVector principalGraph isConnected_principalGraph = ![1, √5, 2, 2, √5, 1] :=
  perronVector_eq _ (fun v => by fin_cases v <;> simp) rfl sum_adj_mul

/-- Value. The index is `5`: the weights of the four graphs satisfy the Perron–Frobenius condition
for its square root. -/
theorem isPerronFrobenius_fourGraphs : fourGraphs.IsPerronFrobenius √5 √5 := by
  have h (v : Fin 6) :
      ∑ w, (principalGraph.adj v w : ℝ) * perronVector principalGraph isConnected_principalGraph w =
        √5 * perronVector principalGraph isConnected_principalGraph v := by
    rw [perronVector_principalGraph]
    exact sum_adj_mul v
  refine graphPair.isPerronFrobenius_fourGraphs _ (Real.sqrt_pos.2 (by norm_num)) (fun x => ?_) h h
  rcases x with x | x <;> fin_cases x <;> rfl

/-- Property. There are equally many paths either way around the square of the four graphs. -/
theorem isAssociative_graphPair : graphPair.IsAssociative := by
  rw [PrincipalGraphPair.isAssociative_iff]
  decide

/-- Example. The even vertices `0, 2, 3, 5` stand for the irreducible representations of the
dihedral group with ten elements, whose characters have the values `1, 2, 2, 1` at the unit and
`1, 0, 0, -1` at a reflection `s`. The odd vertices `1` and `4` stand for the two characters of the
subgroup `{1, s}`, and the edges are the multiplicities in the restriction to this subgroup. -/
theorem two_mul_adj (i : Fin 4) :
    2 * (principalGraph.adj (![0, 2, 3, 5] i) 1 : ℤ) = ![1, 2, 2, 1] i + ![1, 0, 0, -1] i ∧
      2 * (principalGraph.adj (![0, 2, 3, 5] i) 4 : ℤ) = ![1, 2, 2, 1] i - ![1, 0, 0, -1] i := by
  revert i
  decide

/-- Property. The characters of a dihedral group are real, so each of its irreducible representations
is isomorphic to its dual. -/
theorem dual_inl (i : Fin 4) :
    graphPair.dual (.inl (![0, 2, 3, 5] i)) = .inl (![0, 2, 3, 5] i) := by
  revert i
  decide

end Published2.DihedralSubfactor.Sanity
