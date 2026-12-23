import Canon.Lemmas.TopologicalTheories.Subfactor.LoneNeighbour.ShortBranch
import Canon.Lemmas.TopologicalTheories.Subfactor.Vines.TailEigenvalue
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedStates
import Mathlib.Topology.Order.IntermediateValue

/-!
# Index up to `21 / 4`: the open finished states are impossible

Of the finished states that the families leave open, those with a long or short tail opposite a
univalent branch fail by the square at the branch point. In the others the vertices behind the
chain have an eigenvalue with an eigenvector that vanishes at the end of the chain: `1` or `2`,
or in two cases the largest root of `x ^ 4 - 7 x ^ 3 + 13 x ^ 2 - 7 x + 1` in the squared
eigenvalue, which is also seen from the end of the chain. No length of the chain allows this.

## Main definitions

* `FarTopology.Subfactor.tailIntegerCertificates`: the vectors at the eigenvalues `1` and `2`.
* `FarTopology.Subfactor.tailRootCertificate`: the vectors at the root.

## Main results

* `FarTopology.Subfactor.false_of_mem_finishedOpenFour`
* `FarTopology.Subfactor.false_of_mem_finishedOpenFive`
-/

open Polynomial GapArithmetic SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  Subfactor.Gap

namespace FarTopology.Subfactor

/-- Eigenvalue, position of a nonzero entry, eigenvector, vector that reaches the end of the
chain, its multiple and its product with the edges to the chain, by the states they kill. -/
def tailIntegerCertificates : List (ℕ × ℕ × List ℤ × List ℤ × ℤ × ℤ) :=
  [(2, 2,
      [0, 0, -1, 1, 2, -2, -1, -2, 2, 1, 2, -2, -1, -1, 1, 1, 0],
      [1, 2, -1, 3, 4, -4, -2, -5, 3, 2, 2, -6, -4, -3, 1, 0, -2],
      2, 3),
    (2, 2,
      [0, 0, 1, -1, -2, 2, 1, -2, 2, -1, 2, -2, 1, -1, -1, 1, 0],
      [1, 2, 2, 0, -2, 2, 1, -3, 1, -1, 0, -4, -1, -2, -3, 0, -2],
      2, 3),
    (2, 2,
      [0, 0, -1, 1, 2, -2, -1, -2, 2, 1, 2, -2, -1, -1, 1, 1, 0, 0],
      [1, 4, 0, 6, 8, -4, -2, -6, 6, 4, 4, -8, -6, -4, 2, 0, -4, -2],
      2, 5),
    (2, 2,
      [0, 0, -1, 1, 2, -2, -1, -2, 2, 1, 2, -2, -1, -1, 1, 1, 0, 0, 0],
      [1, 6, 1, 9, 12, -4, -2, -7, 9, 6, 6, -10, -8, -5, 3, 0, -6, -4, -2],
      2, 7),
    (1, 18,
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
      [1, 1, 0, 0, -1, -1, -1, 0, 0, -1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0],
      1, 2),
    (2, 2,
      [0, 0, 1, -1, -2, 2, 1, -2, 2, -1, 2, -2, 1, -1, -1, 1, 0, 0],
      [1, 4, 4, 2, 0, 4, 2, -2, 2, 0, 0, -4, -2, -2, -4, 0, -4, -2],
      2, 5),
    (2, 2,
      [0, 0, 1, -1, -2, 2, 1, -2, 2, -1, 2, -2, 1, -1, -1, 1, 0, 0, 0],
      [1, 6, 6, 4, 2, 6, 3, -1, 3, 1, 0, -4, -3, -2, -5, 0, -6, -4, -2],
      2, 7),
    (1, 18,
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
      [1, 1, 0, 0, -1, -1, -1, 0, 0, -1, 1, 1, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0],
      1, 2)]

/-- The vectors at the root of the squared eigenvalue between `4` and `5`. -/
def tailRootCertificate : Subf.TailEigen where
  q := expandSq [1, -7, 13, -7, 1]
  ψ := [[1, 0, -5, 0, 5, 0, -1], [-1, 0, 5, 0, -5, 0, 1], [0, 1, 0, -3, 0, 1],
    [0, -2, 0, 8, 0, -6, 0, 1], [0, 1, 0, -5, 0, 5, 0, -1], [0, 0, -1, 0, 3, 0, -1],
    [1, 0, -3, 0, 1], [0, 0, -1, 0, 1], [0, 0, 0, 1], [0, -1, 0, 1], [0, 0, 0, 1, 0, -1],
    [0, -1, 0, 3, 0, -1], [0, 0, 1, 0, -1], [0, 0, 0, 0, -1], [0, 0, 1], [0, 0, 0, -1]]
  u := [[], [], [], [1], [-1]]
  y := [[0, -2, 0, 8, 0, -6, 0, 1], [0, -1, 0, 5, 0, -5, 0, 1], [0, 0, 1, 0, -3, 0, 1],
    [-1, 0, 5, 0, -5, 0, 1], [-1, 0, 5, 0, -5, 0, 1], [0, 1, 0, -3, 0, 1], [0, 1, 0, -3, 0, 1],
    [0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1], [0, 0, -1, 0, 1], [0, 0, -1, 0, 1], [1, 0, -3, 0, 1],
    [0, -1, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1]]
  w := [[1], [1]]
  σ := 0

/-- The test at the root on a tail behind `r` chain edges. -/
def tailRootDead (r : ℕ) (t : List LevelUnits) : Bool :=
  let A := t.map LevelUnits.leftRows
  endsEmpty ((chainState r ++ t).map LevelUnits.leftRows) &&
    Subf.tailEigenCheck A tailRootCertificate && decide (15 < (Subf.tailMatrix A).length) &&
    polyEq (tailRootCertificate.pairing A) (0 :: expandSq [-3, 13, -11, 2])

/-- The test of a tail of an open state, on both graphs. -/
def tailSpectralDead (r : ℕ) (t : List LevelUnits) : Bool :=
  let t' := t.map LevelUnits.exchange
  (tailIntegerCertificates.any fun (k, i₀, ψ, y, σ, τ) =>
    ((Subf.tailMatrix (t.map LevelUnits.leftRows)).length == ψ.length &&
        Subf.tailIntegerDead r k i₀ ψ y σ τ t) ||
      ((Subf.tailMatrix (t'.map LevelUnits.leftRows)).length == ψ.length &&
        Subf.tailIntegerDead r k i₀ ψ y σ τ t')) || tailRootDead r t

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {m : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {t : List LevelUnits}

/-- **Soundness of the test at the root.** -/
theorem false_of_tailRootDead (hst : L.IsStandard) {D : DepthMatching L.wgraph L.dual.wgraph}
    {r : ℕ} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hs : IsTruncationFrom D m lv lv' (chainState r ++ t))
    (hdead : tailRootDead r t = true) : False := by
  simp only [tailRootDead, Bool.and_eq_true, decide_eq_true_eq] at hdead
  obtain ⟨⟨⟨hend, hK⟩, hi₀⟩, hτ⟩ := hdead
  have hf : ∀ x : ℝ, aeval x (coeffPoly [1, -7, 13, -7, 1]) =
      x ^ 4 - 7 * x ^ 3 + 13 * x ^ 2 - 7 * x + 1 := fun x => by
    simp [coeffPoly, map_ofNat]
    ring
  obtain ⟨x, ⟨h4, h5⟩, hx⟩ := intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5)
    (f := fun x => x ^ 4 - 7 * x ^ 3 + 13 * x ^ 2 - 7 * x + 1) (by fun_prop)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  simp only at hx
  have h4' : 4 < x := h4.lt_of_ne (by rintro rfl; norm_num at hx)
  have h5' : x < 5 := h5.lt_of_ne (by rintro rfl; norm_num at hx)
  have hsq : √x ^ 2 = x := Real.sq_sqrt (by linarith)
  have h2 : (2 : ℝ) < √x := Real.lt_sqrt_of_sq_lt (by linarith)
  have hrel := Subf.chain_relation_of_tailEigenCheck hst hc hs hend hK (μ := √x)
    (by linarith) (by rw [tailRootCertificate, aeval_coeffPoly_expandSq, hsq, hf, hx]) hi₀
    (by
      have h0 : (√x : ℝ) ≠ 0 := by linarith
      simp [certVector, tailRootCertificate, coeffPoly, h0])
  rw [coeffPoly_eq_of_polyEq hτ] at hrel
  have hc0 : aeval x (coeffPoly [-3, 13, -11, 2]) ≠ 0 :=
    aeval_ne_zero_of_signCheck (a := 4) (b := 5) (by decide +kernel) (by exact_mod_cast h4')
      (by exact_mod_cast h5')
  refine hc0 ?_
  simp only [tailRootCertificate, coeffPoly, map_zero, zero_add, map_mul, aeval_X,
    aeval_coeffPoly_expandSq, hsq, Int.cast_zero, zero_mul] at hrel ⊢
  rcases mul_eq_zero.1 hrel.symm with h | h
  · exact (mul_eq_zero.1 h).resolve_left (by linarith)
  · exact absurd h (cheb_pos_and_le_succ h2.le _).1.ne'

/-- **Soundness of the test.** -/
theorem false_of_tailSpectralDead (hst : L.IsStandard)
    {D : DepthMatching L.wgraph L.dual.wgraph} {r : ℕ} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hs : IsTruncationFrom D m lv lv' (chainState r ++ t))
    (hdead : tailSpectralDead r t = true) : False := by
  simp only [tailSpectralDead, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hdead
  rcases hdead with ⟨⟨k, i₀, ψ, y, σ, τ⟩, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | h
  · exact Subf.false_of_tailIntegerDead hst hc hs h
  · have hs' := hs.exchange
    rw [List.map_append, map_exchange_chainState] at hs'
    exact Subf.false_of_tailIntegerDead (L.dual_isStandard hst) hc' hs' h
  · exact false_of_tailRootDead hst hc hs h

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates
/-- **The open states behind four or more chain edges are impossible.** -/
theorem false_of_mem_finishedOpenFour (hst : L.IsStandard)
    (hc : L.wgraph.IsChainOf (m + 4 + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + 4 + 1) c')
    (hs : IsTruncationFrom (depthMatching L hst) m lv lv' (chainState 4 ++ t))
    (ht : t ∈ finishedOpenFour) : False :=
  false_of_tailSpectralDead hst hc hc' hs
    (List.all_eq_true.1 (by decide +kernel : finishedOpenFour.all (tailSpectralDead 4) = true) t ht)

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates
/-- **The open states behind five or more chain edges are impossible.** -/
theorem false_of_mem_finishedOpenFive (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf (m + 5 + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 5 + 1) c')
    (hs : IsTruncationFrom (depthMatching L hst) m lv lv' (chainState 5 ++ t))
    (ht : t ∈ finishedOpenFive) : False := by
  have hall : (finishedOpenFive.all fun t => Subf.longTailDead 5 (chainState 5 ++ t) ||
      Subf.shortBranchDead 5 (chainState 5 ++ t) || tailSpectralDead 5 t) = true := by
    decide +kernel
  have h := List.all_eq_true.1 hall t ht
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Subf.false_of_longTailDead hst h5 h21 hc hc' hs h
  · exact Subf.false_of_shortBranchDead hst h5 h21 hc hc' hs h
  · exact false_of_tailSpectralDead hst hc hc' hs h

end FarTopology.Subfactor
