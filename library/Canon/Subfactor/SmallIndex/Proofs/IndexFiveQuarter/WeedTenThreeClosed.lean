import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.ProductCertificate
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThreeModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.GraphCharacter
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedKill

/-!
# Index up to `21 / 4`: the closed translate of the third weed of ten at `3 + √5`

At supertransitivity `6` the weeds close with a tail of three edges. Two graphs occur; on each
the paths of length two have a character whose formal codegree `16 + 8 √2` is not in the field
`ℚ(√5)` of the dimensions, so no realised lattice has such a graph.

## Main definitions

* `FarTopology.Subfactor.weedTenThreeClosed`: the test.

## Main results

* `FarTopology.Subfactor.false_of_weedTenThreeClosed`
-/

open Subfactor Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
open FarTopology.Subf

universe u

namespace FarTopology.Subfactor

/-- The check that the rows `T` of a closed state have the neighbour lists `nb` at the positions
`σ`, with the base and the even depths at the same places. -/
def isModelRows {k : ℕ} [NeZero k] (T : List (List (List ℕ))) (nb : Fin k → List (Fin k))
    (ev : Finset (Fin k)) (σ : Equiv.Perm (Fin k)) : Bool :=
  endsEmpty T && ((pieceLabels T).getD 0 (1, 0)).1 == 0 && σ 0 == 0 &&
    (pieceMatrix T).length == k &&
    decide (∀ i j : Fin k,
      ((pieceMatrix T).getD i.val []).getD j.val 0 = (nb (σ i)).count (σ j)) &&
    decide (∀ i : Fin k, ((pieceLabels T).getD i.val (1, 0)).1 % 2 = 0 ↔ σ i ∈ ev)

/-- The test for the closed states of the weeds at supertransitivity `6` with a tail to depth
`12`, behind their chain. -/
def weedTenThreeClosed (s : List LevelUnits) : Bool :=
  let T := s.map LevelUnits.leftRows
  isModelRows T simpleBranchNbrs simpleBranchEven 1 ||
    isModelRows T simpleBranchNbrs simpleBranchEven
      (Equiv.swap 8 9 * Equiv.swap 10 12 * Equiv.swap 11 13) ||
    isModelRows T sharedBranchNbrs sharedBranchEven 1 ||
    isModelRows T sharedBranchNbrs sharedBranchEven
      (Equiv.swap 6 7 * Equiv.swap 8 9 * Equiv.swap 10 11)

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **A realised lattice has no graph with a codegree obstruction.** -/
theorem false_of_isModelRows (hst : L.IsStandard) (hR : IsRealised.{u} L) {k : ℕ} [NeZero k]
    {nb : Fin k → List (Fin k)} {ev : Finset (Fin k)} {σ : Equiv.Perm (Fin k)}
    (hobs : IsCodegreeObstruction nb ev) {D : DepthMatching L.wgraph L.dual.wgraph}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom D 0 lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 1 c)
    (hc' : L.dual.wgraph.IsChainOf 1 c')
    (hs : isModelRows (s.map LevelUnits.leftRows) nb ev σ = true) : False := by
  classical
  simp only [isModelRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hend, hbase⟩, hσ0⟩, hlen⟩, hmat⟩, hpar⟩ := hs
  obtain ⟨φ, hdep, hadj, hφb⟩ := exists_equiv_of_closedState hst h hc hc'
    (T := s.map LevelUnits.leftRows) rfl hend hbase
  -- the vertices numbered by the positions of the model
  let e : Fin k ≃ L.PrincipalVertex := (σ.symm.trans (finCongr hlen.symm)).trans φ
  have he : ∀ a b, L.principalGraph.adj (e a) (e b) = (nb a).count b := fun a b => by
    have h1 := hmat (σ.symm a) (σ.symm b)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h1
    exact ((nearAdj_eq_adj (e a) (e b)).symm.trans (hadj _ _)).trans h1
  have hev : ∀ a, Even (e a).1 ↔ a ∈ ev := fun a => by
    have h1 := hpar (σ.symm a)
    rw [σ.apply_symm_apply] at h1
    rw [← h1, Nat.even_iff, show (e a).1 = _ from hdep _]
    rfl
  have he0 : e 0 = L.principalGraph.base := by
    have h1 : φ.symm L.principalGraph.base = finCongr hlen.symm 0 := Fin.ext (hφb.trans rfl)
    change φ (finCongr hlen.symm (σ.symm 0)) = _
    rw [show σ.symm 0 = 0 by rw [Equiv.symm_apply_eq, hσ0], ← h1, φ.apply_symm_apply]
  let _ : Fintype L.PrincipalVertex := Fintype.ofEquiv _ e
  have hpath : ∀ (g : L.PrincipalVertex → ℝ) (a : Fin k),
      ∑ u, (L.principalGraph.adj (e a) u : ℝ) * ∑ z, (L.principalGraph.adj u z : ℝ) * g z =
        pathSum nb (g ∘ e) a := fun g a => by
    rw [← e.sum_comp, pathSum]
    simp only [← e.sum_comp fun z => (L.principalGraph.adj _ z : ℝ) * g z, he, sum_count_mul,
      Function.comp_def]
  obtain ⟨μ, μ', f, w, ⟨hf1, hf, huf⟩, ⟨hw1, hw, huw⟩, hwpos, hno⟩ := hobs
  have heig : ∀ {ν : ℝ} {x : Fin k → ℝ}, (∀ i ∈ ev, pathSum nb x i = ν * x i) →
      IsPathEigen L ν (x ∘ e.symm) := fun {ν x} hx v hv => by
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hpath, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hx a ((hev a).1 hv),
      Function.comp_apply, e.symm_apply_apply]
  have huniq : ∀ {ν : ℝ}, (∀ g : Fin k → ℝ, (∀ i ∈ ev, pathSum nb g i = ν * g i) → g 0 = 0 →
      ∀ i ∈ ev, g i = 0) → ∀ g, IsPathEigen L ν g → g L.principalGraph.base = 0 →
      ∀ v, Even v.1 → g v = 0 := fun {ν} hu g hg hg0 v hv => by
    obtain ⟨a, rfl⟩ := e.surjective v
    exact hu (g ∘ e) (fun i hi => (hpath g i).symm.trans (hg _ ((hev i).2 hi)))
      (by rw [Function.comp_apply, he0, hg0]) a ((hev a).1 hv)
  have hval : ∀ x : Fin k → ℝ, (x ∘ e.symm) L.principalGraph.base = x 0 := fun x => by
    rw [Function.comp_apply, ← he0, e.symm_apply_apply]
  obtain ⟨K, _, _, _, P, Q, -, -, hPQ⟩ := hR
  obtain ⟨n, hn⟩ := exists_natCast_mul_sq_eq_of_pathEigen hPQ ((hval f).trans hf1) (heig hf)
    (huniq huf) (fun v hv => by
      obtain ⟨a, rfl⟩ := e.surjective v
      simpa using hwpos a ((hev a).1 hv)) ((hval w).trans hw1) (heig hw) (huniq huw)
  have hsum : ∀ F : L.PrincipalVertex → ℝ, ∑ v with Even v.1, F v = ∑ a ∈ ev, F (e a) := fun F =>
    (Finset.sum_equiv e (fun a => by simp [hev a]) fun a _ => rfl).symm
  rw [hsum, hsum, hsum] at hn
  simp only [Function.comp_apply, e.symm_apply_apply] at hn
  exact sum_sq_mul_ne hwpos hno (fun a => n (e a)) hn

/-- **The closed states at `3 + √5` do not occur.** -/
theorem false_of_weedTenThreeClosed (hst : L.IsStandard) (hR : IsRealised.{u} L)
    {D : DepthMatching L.wgraph L.dual.wgraph} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom D 0 lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 1 c)
    (hc' : L.dual.wgraph.IsChainOf 1 c') (hs : weedTenThreeClosed s = true) : False := by
  simp only [weedTenThreeClosed, Bool.or_eq_true] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · exact false_of_isModelRows hst hR isCodegreeObstruction_simpleBranch h hc hc' hs
  · exact false_of_isModelRows hst hR isCodegreeObstruction_simpleBranch h hc hc' hs
  · exact false_of_isModelRows hst hR isCodegreeObstruction_sharedBranch h hc hc' hs
  · exact false_of_isModelRows hst hR isCodegreeObstruction_sharedBranch h hc hc' hs

end FarTopology.Subfactor
