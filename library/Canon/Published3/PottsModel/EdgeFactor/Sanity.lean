import Canon.Published3.PottsModel.EdgeFactor
import Canon.Lemmas.Graph.FortuinKasteleyn
import Mathlib.Analysis.Complex.Exponential

/-!
# Tests for the edge factor of the Potts model

The factor is the exponential of the energy of the edge, the weight `-1` picks out the proper
colourings, and the sum over all colourings of the products of the factors has the expansion of
Fortuin and Kasteleyn.
-/

namespace Published3.PottsModel.EdgeFactor.Sanity

/-- Value. The factor is `1 + v` for two ends of one colour and `1` for ends of different
colours. -/
theorem values {R C : Type*} [Semiring R] [DecidableEq C] (v : R) {s t : C} (h : s ≠ t) :
    edgeFactor v s s = 1 + v ∧ edgeFactor v s t = 1 := by
  simp [edgeFactor, h]

/-- Property. For the coupling `K`, which gives the weight `v = exp K - 1`, the factor is
`exp (K δ(s, t))`. -/
theorem eq_exp {C : Type*} [DecidableEq C] (K : ℝ) (s t : C) :
    edgeFactor (Real.exp K - 1) s t = Real.exp (K * if s = t then 1 else 0) := by
  rw [edgeFactor]
  split_ifs <;> simp

/-- Example. For the weight `-1` the factor is `0` exactly for an edge with ends of one colour, so
the colourings with a non-zero product are the proper ones. -/
theorem eq_zero_iff {C : Type*} [DecidableEq C] (s t : C) :
    edgeFactor (-1 : ℤ) s t = 0 ↔ s = t := by
  rw [edgeFactor]
  split_ifs with h <;> simp [h]

/-- Property. The sum over the colourings of the vertices with `q` colours of the product of the
factors of the edges is the multivariate Tutte polynomial at `q`: the sum over the sets `S` of edges
of `q ^ k(S)` times the product of their weights, where `k(S)` is the number of components. -/
theorem sum_prod_eq {V E C R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C] [CommRing R] (s t : E → V) (v : E → R) :
    ∑ σ : V → C, ∏ e, edgeFactor (v e) (σ (s e)) (σ (t e)) =
      ∑ S : Finset E, (Fintype.card C : R) ^
        Nat.card (Quotient (Relation.EqvGen.setoid fun a b => ∃ e ∈ S, a = s e ∧ b = t e)) *
          ∏ e ∈ S, v e := by
  simpa [edgeFactor] using
    FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends (C := C) s t (fun _ => (1 : R)) v

end Published3.PottsModel.EdgeFactor.Sanity
