import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.AffineSubfactor
import Canon.Published2.PrincipalGraphPair.Perron
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for the principal graphs of the affine subfactor of index five

The depths and dimensions of the vertices, the index, the associativity constraint, and the
representations of the affine group of `ℤ/5` from which the graph comes.
-/

namespace Published2.AffineSubfactor.Sanity

open Published2.PointedGraph

/-- Value. The depths of the nine vertices. -/
theorem depth_principalGraph (v : Fin 9) :
    depth principalGraph v = (![0, 1, 2, 3, 3, 3, 4, 4, 4] v : ℕ) :=
  IsLevel.depth_eq ⟨rfl, by decide, by decide⟩ v

/-- Value. The edges: the five even vertices are joined to the four odd ones as in this matrix. -/
theorem adj_even_odd (i : Fin 5) (j : Fin 4) :
    principalGraph.adj (![0, 2, 6, 7, 8] i) (![1, 3, 4, 5] j) =
      ![![1, 0, 0, 0], ![1, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i j := by
  revert i j
  decide

/-- Value. The numbers `1, √5, 4, √5, √5, √5, 1, 1, 1` form an eigenvector with the eigenvalue
`√5`. -/
theorem sum_adj_mul (v : Fin 9) :
    ∑ w, (principalGraph.adj v w : ℝ) * ![1, √5, 4, √5, √5, √5, 1, 1, 1] w =
      √5 * ![1, √5, 4, √5, √5, √5, 1, 1, 1] v := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h : principalGraph.adj =
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0, 0]] := by
    decide
  rw [h]
  fin_cases v <;> simp [Fin.sum_univ_succ] <;> linarith

/-- Value. The dimensions of the nine vertices. The squares at even vertices add up to `20`, the
order of the group, and so do those at odd vertices. -/
theorem perronVector_principalGraph :
    perronVector principalGraph pair.isConnected_principal =
      ![1, √5, 4, √5, √5, √5, 1, 1, 1] :=
  perronVector_eq _ (fun v => by fin_cases v <;> simp) rfl sum_adj_mul

/-- Value. The index is `5`: the dimensions satisfy the Perron–Frobenius condition for its square
root on all four sides of the 4-partite graph. -/
theorem isPerronFrobenius_perronFourGraphs : pair.perronFourGraphs.IsPerronFrobenius √5 √5 := by
  have h (v : Fin 9) :
      ∑ w, (principalGraph.adj v w : ℝ) * perronVector principalGraph pair.isConnected_principal w =
        √5 * perronVector principalGraph pair.isConnected_principal v := by
    rw [perronVector_principalGraph]
    exact sum_adj_mul v
  refine pair.isPerronFrobenius_fourGraphs _ (Real.sqrt_pos.2 (by norm_num)) (fun x => ?_) h h
  have key (y : Fin 9 ⊕ Fin 9) :
      Sum.elim (perronVector pair.principal pair.isConnected_principal)
        (perronVector pair.dualPrincipal pair.isConnected_dualPrincipal) y =
      Sum.elim ![1, √5, 4, √5, √5, √5, 1, 1, 1] ![1, √5, 4, √5, √5, √5, 1, 1, 1] y := by
    cases y <;> exact congrFun perronVector_principalGraph _
  rw [key, key]
  rcases x with x | x <;> fin_cases x <;> rfl

/-- Property. There are equally many paths either way around the square of the four graphs. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (pair.isAssociative_iff).2 (by decide)

/-- Example. The subgroup `ℤ/4` consists of the maps `x ↦ 2ᵏ x` of `ℤ/5`. Its characters `k ↦ iʲᵏ`
are the odd vertices, and they extend to the whole group: the extensions are four of the even
vertices. An extension is joined to the character that it extends, as the scalar products of
characters show. -/
theorem four_mul_adj (i j : Fin 4) :
    (4 * principalGraph.adj (![0, 7, 6, 8] i) (![1, 4, 3, 5] j) : GaussianInt) =
      ∑ k : Fin 4, ⟨0, 1⟩ ^ (i * k : ℕ) * star (⟨0, 1⟩ ^ (j * k : ℕ)) := by
  revert i j
  decide

/-- Example. The even vertex `2` stands for the functions on `ℤ/5` with sum zero. The character of
this representation is the number of fixed points less one, and an edge leads to every character of
the subgroup. -/
theorem four_mul_adj_two (j : Fin 4) :
    (4 * principalGraph.adj 2 (![1, 4, 3, 5] j) : GaussianInt) =
      ∑ k : Fin 4, ((Finset.card {x : ZMod 5 | 2 ^ (k : ℕ) * x = x} : GaussianInt) - 1) *
        star (⟨0, 1⟩ ^ (j * k : ℕ)) := by
  revert j
  decide

/-- Property. The subfactor is self-dual: both graphs are alike, with their dual data. -/
theorem swap_pair : pair.swap = pair := by
  have h : pair.swap.dual = pair.dual := funext (by decide)
  exact (PrincipalGraphPair.mk.injEq ..).mpr ⟨rfl, rfl, h⟩

/-- Value. The dual of a character is its inverse. -/
theorem dual_pair_inl (j : Fin 4) :
    pair.dual (.inl (![0, 7, 6, 8] j)) = .inl (![0, 7, 6, 8] (-j)) := by
  revert j
  decide

end Published2.AffineSubfactor.Sanity
