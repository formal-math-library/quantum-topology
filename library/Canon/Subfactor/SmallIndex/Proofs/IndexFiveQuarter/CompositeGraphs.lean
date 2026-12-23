import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsSearch
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TensorLeaf
import Canon.Subfactor.SmallIndex.Proofs.DualRealisation
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.Intermediate
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones

/-!
# The graphs of the composites at index `3 + √5` from their dimensions

The dimensions of the algebras `A 0 n` of a realised lattice count the closed walks of both of its
graphs. So the dimensions of the composite of `A₃` and `A₄` with `k = 1`, `2` or `3` leave one of
a short list of closed pairs of graphs.

## Main results

* `FarTopology.Subfactor.walkCount_eq_finrank_and_dual`: the counts on both graphs.
* `FarTopology.Subfactor.exists_tensorLeaf_of_dimsOne`: for `k = 1` it is the tensor product.
* `FarTopology.Subfactor.exists_truncation_of_dimsOne`,
  `FarTopology.Subfactor.exists_truncation_of_dimsTwo`,
  `FarTopology.Subfactor.exists_truncation_of_dimsThree`.
-/

open Module

namespace FarTopology.Subfactor

universe u

open _root_.Subfactor LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- The closed walks of length `2 n` of the principal graph of a realised lattice, and of that of
its dual, are as many as the dimension of `A 0 n`. -/
theorem walkCount_eq_finrank_and_dual (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    (n : ℕ) :
    L.principalGraph.walkCount (2 * n) L.principalGraph.base = finrank ℂ (L.alg 0 n) ∧
      L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base =
        finrank ℂ (L.alg 0 n) := by
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_standardInvariant hL
  refine ⟨(finrank_alg_eq_walkCount hL
    ((isPrincipalGraph_iff_lattice hL).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩) n).symm, ?_⟩
  obtain ⟨M₁, p, tr, -, -, -, -, -, hd⟩ :=
    exists_haveDualStandardInvariants_basicConstruction hN hM hNM hfin
  have hD := isStandardInvariant_dual_of_haveDual hL hd
  refine (finrank_alg_eq_walkCount hD
    ((isPrincipalGraph_iff_lattice hD).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩) n).symm.trans ?_
  exact (finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 n)).trans
    (L.finrank_alg_succ 0 n (Nat.zero_le n)).symm

/-- Listed dimensions of the algebras `A 0 n` count the closed walks of both graphs. -/
theorem walkCount_eq_of_dims (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    {D : List ℕ} {m : ℕ} (hdim : (List.range m).map (fun n => finrank ℂ (L.alg 0 n)) = D) :
    (∀ n, n < D.length →
        L.principalGraph.walkCount (2 * n) L.principalGraph.base = D.getD n 0) ∧
      ∀ n, n < D.length →
        L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base = D.getD n 0 := by
  subst hdim
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;>
    rw [List.getD_eq_getElem _ _ hn, List.getElem_map, List.getElem_range]
  exacts [(walkCount_eq_finrank_and_dual hL n).1, (walkCount_eq_finrank_and_dual hL n).2]

/-- **The graphs for `k = 1`.** -/
theorem exists_truncation_of_dimsOne (hst : L.IsStandard)
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5)
    (hdim : (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) = compositeDims.getD 0 []) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalOne :=
  exists_truncation_compositeFinalOne hst h01 hd
    (walkCount_eq_of_dims hL hdim).1 (walkCount_eq_of_dims hL hdim).2

/-- The closed states left for `k = 1` have the graphs of the tensor product. -/
theorem all_tensorLeaf_compositeFinalOne : compositeFinalOne.all tensorLeaf = true := by
  decide +kernel

/-- **For `k = 1` the graphs are those of the tensor product.** -/
theorem exists_tensorLeaf_of_dimsOne (hst : L.IsStandard)
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5)
    (hdim : (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) = compositeDims.getD 0 []) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ tensorLeaf t = true := by
  obtain ⟨lv, lv', t, h, ht⟩ := exists_truncation_of_dimsOne hst hL h01 hd hdim
  exact ⟨lv, lv', t, h, List.all_eq_true.1 all_tensorLeaf_compositeFinalOne t ht⟩

/-- **The graphs for `k = 2`**, above a single vertex of weight `1`. -/
theorem exists_truncation_of_dimsTwo (hst : L.IsStandard)
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L)
    (hdim : (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) = compositeDims.getD 1 []) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalTwo :=
  exists_truncation_compositeFinalTwo hst h01 hd hsi
    (walkCount_eq_of_dims hL hdim).1 (walkCount_eq_of_dims hL hdim).2

/-- **The graphs for `k = 3`**, above a single vertex of weight `1`. -/
theorem exists_truncation_of_dimsThree (hst : L.IsStandard)
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L)
    (hdim : (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) = compositeDims.getD 2 []) :
    ∃ lv lv' t, IsTruncationFrom (depthMatching L hst) 0 lv lv' t ∧ t ∈ compositeFinalThree :=
  exists_truncation_compositeFinalThree hst h01 hd hsi
    (walkCount_eq_of_dims hL hdim).1 (walkCount_eq_of_dims hL hdim).2

end FarTopology.Subfactor
