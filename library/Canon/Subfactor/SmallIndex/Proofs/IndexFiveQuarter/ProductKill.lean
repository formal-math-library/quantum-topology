import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.ProductCertificate
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedKill

/-!
# Index up to `21 / 4`: finished graphs without products by an even vertex

A closed state is the whole principal graph, so the products by one of its even vertices give
natural numbers that commute with its adjacency. A certificate refutes these equations over the
natural numbers.

## Main definitions

* `FarTopology.Subfactor.ProductCertificate`: the data.
* `FarTopology.Subfactor.finishedProductKill`: the check on a closed state.

## Main results

* `FarTopology.Subfactor.false_of_finishedProductKill`: no standard lattice has such a graph.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration Subfactor.Gap

namespace FarTopology.Subfactor

/-- The data of a certificate: the positions of the base and of the left factor, and the
multipliers of the equations. -/
structure ProductCertificate where
  /-- The position of the base. -/
  base : ℕ
  /-- The position of the left factor. -/
  vertex : ℕ
  /-- The multipliers of the commutation with the adjacency. -/
  μ : List (List ℤ)
  /-- The multipliers of the row at the base. -/
  ν : List ℤ

/-- The check of a certificate on the rows `T` of a closed state. -/
def finishedProductKill (T : List (List (List ℕ))) (K : ProductCertificate) : Bool :=
  endsEmpty T && ((pieceLabels T).getD K.base (1, 0)).1 == 0 &&
    ((pieceLabels T).getD K.vertex (1, 0)).1 % 2 == 0 &&
      Subf.productKill (pieceMatrix T) K.base K.vertex K.μ K.ν

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **A certified finished graph does not occur.** -/
theorem false_of_finishedProductKill (hst : L.IsStandard)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 1) c') {K : ProductCertificate}
    (hkill : finishedProductKill ((chainState m ++ s).map LevelUnits.leftRows) K = true) :
    False := by
  simp only [finishedProductKill, Bool.and_eq_true, beq_iff_eq] at hkill
  obtain ⟨⟨⟨hend, hbase⟩, heven⟩, hmod⟩ := hkill
  obtain ⟨φ, hdep, hA, hb⟩ := exists_equiv_of_closedState hst hs hc hc' rfl hend hbase
  refine Subf.false_of_productKill hst φ hA hb (fun i hi => ?_) hmod
  rw [Nat.even_iff, show (φ i).1 = L.wgraph.depth (φ i) from rfl, hdep, hi]
  exact heven

end FarTopology.Subfactor
