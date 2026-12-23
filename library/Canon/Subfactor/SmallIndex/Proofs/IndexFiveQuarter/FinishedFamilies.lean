import Canon.Lemmas.SmallIndexSubfactors.Completeness.ChainEndDead
import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CyclotomicKill
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ProductKill

/-!
# Index up to `21 / 4`: finished states of the search

A finished state of the search above a chain is settled at a length of the chain by a certificate
of that graph, and at all but finitely many lengths by the certificate of a family of translates,
as the squared modulus of a realised lattice of finite depth is cyclotomic.

## Main definitions

* `FarTopology.Subfactor.FinishedKill`: a certificate of a single graph.
* `FarTopology.Subfactor.killsAt`: a certificate applies to a state at a length of the chain.
* `FarTopology.Subfactor.settledAt`: a state is settled at a length of the chain.
* `FarTopology.Subfactor.settledAbove`: a state is settled at all lengths from `r` on.

## Main results

* `FarTopology.Subfactor.mem_of_settledAt`, `FarTopology.Subfactor.mem_of_settledAbove`: settled
  states are among the listed survivors.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines
  Subfactor.Gap

universe u

namespace FarTopology.Subfactor

/-- A certificate that a finished graph does not occur between index five and six. -/
inductive FinishedKill
  /-- By integrality of the weights or by the d-number test. -/
  | weights (C : FinishedCertificate)
  /-- By cyclotomicity of the squared modulus. -/
  | cyclotomic (K : CyclotomicCertificate)
  /-- By the products with an even vertex. -/
  | product (P : ProductCertificate)

/-- The check of a certificate on the state `t` above a chain of `n` edges. -/
def killsAt (n : ℕ) (t : List LevelUnits) : FinishedKill → Bool
  | .weights C => intervalKill 5 6 ((chainState n ++ t).map LevelUnits.leftRows) C
  | .cyclotomic K => cyclotomicKill ((chainState n ++ t).map LevelUnits.leftRows) K
  | .product P => finishedProductKill ((chainState n ++ t).map LevelUnits.leftRows) P

/-- The test that the state number `i`, `t`, is a survivor behind `n` chain edges or has one of
the certificates, listed with the numbers of their states and their length of the chain. -/
def settledAt (kills : List (List ℕ × ℕ × FinishedKill))
    (survivors : List (ℕ × List LevelUnits)) (i : ℕ) (t : List LevelUnits) (n : ℕ) : Bool :=
  decide ((n, t) ∈ survivors) ||
    kills.any fun k => k.1.contains i && k.2.1 == n && killsAt n t k.2.2

/-- The test that the state number `i`, `t`, is settled behind every number of chain edges of
the parity of `r` from `r` on. -/
def settledAbove (certs : List FamilyCert) (kills : List (List ℕ × ℕ × FinishedKill))
    (survivors : List (ℕ × List LevelUnits)) (r i : ℕ) (t : List LevelUnits) : Bool :=
  chainEndDead r (chainState r ++ t) ||
    isFamilyLeaf r (settledAt kills survivors i t) certs
      ((chainState r ++ t).map LevelUnits.leftRows)

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **A state settled at the length of its chain is a survivor.** -/
theorem mem_of_settledAt (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hm : Even m) (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' (chainState r ++ t))
    {kills : List (List ℕ × ℕ × FinishedKill)} {survivors : List (ℕ × List LevelUnits)} {i : ℕ}
    (hset : settledAt kills survivors i t (m + r) = true) : (m + r, t) ∈ survivors := by
  simp only [settledAt, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hset
  refine hset.resolve_right fun ⟨⟨_, _, C⟩, _, ⟨_, hn⟩, hC⟩ => ?_
  have hc0 : L.wgraph.IsChainOf (m + 1) c := hc.mono (by omega)
  have hc0' : L.dual.wgraph.IsChainOf (m + 1) c' := hc'.mono (by omega)
  cases C with
  | weights C =>
    rw [killsAt, ← chainState_append_chainState hm, List.append_assoc] at hC
    exact false_of_intervalKill hst hR (a := 5) (b := 6) (by exact_mod_cast h5)
      (by norm_num; linarith) hs hc0 hc0' hC
  | cyclotomic K =>
    rw [killsAt, ← chainState_append_chainState hm, List.append_assoc] at hC
    exact false_of_cyclotomicKill hst hR h5 (by linarith) hs hc0 hc0' hC
  | product P =>
    rw [killsAt, ← chainState_append_chainState hm, List.append_assoc] at hC
    exact false_of_finishedProductKill hst hs hc0 hc0' hC

/-- **A state settled at all lengths of its chain is a survivor at its length.** -/
theorem mem_of_settledAbove (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hm : Even m) (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' (chainState r ++ t)) {certs : List FamilyCert}
    (hcs : ∀ K ∈ certs, K.family.check = true)
    {kills : List (List ℕ × ℕ × FinishedKill)} {survivors : List (ℕ × List LevelUnits)} {i : ℕ}
    (hset : settledAbove certs kills survivors r i t = true) : (m + r, t) ∈ survivors := by
  have hG := L.isGraded_wgraph hst
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  simp only [settledAbove, Bool.or_eq_true] at hset
  rcases hset with h | hleaf
  · exact (false_of_chainEndDead hG hd.le hc hs h).elim
  refine mem_of_settledAt hst hR h5 h21 hm hc hc' hs (allowed_of_isFamilyLeaf hG hd ?_ hm hc hcs
    hleaf lv (fun j hj => hs.isLevelList_left j (by rwa [List.length_map] at hj)) fun j hj => ?_)
  · obtain ⟨l, l', hl⟩ := hs.exists_chainState_append (hc.mono (by omega)) (hc'.mono (by omega))
    refine sq_modulus_mem_maxCyclotomic_of_endsEmpty hst hR hl ?_
    simp only [isFamilyLeaf, Bool.and_eq_true] at hleaf
    have hne : (chainState r ++ t).map LevelUnits.leftRows ≠ [] := fun h => by
      simp [endsEmpty, h] at hleaf
    rw [endsEmpty, List.map_append, List.getLast?_append_of_ne_nil _ hne]
    exact hleaf.1.2
  · rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
    exact (hs.describes j (by rwa [List.length_map] at hj)).rows_eq.1

end FarTopology.Subfactor
