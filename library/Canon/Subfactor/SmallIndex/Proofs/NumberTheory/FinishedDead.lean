import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Relabel
import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyLeaf
import Canon.Lemmas.Subfactor.Gap.ChainSucc
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.CyclotomicIndex
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedKill

/-!
# Finished states with all translates settled

A finished state behind a chain of `n` edges is one translate of a family. As the squared modulus
of a realised lattice of finite depth is cyclotomic, only the few translates that the check of
the family leaves open remain. A state of the search is settled if each of these is out of reach,
has a certificate that no realised lattice has its graph, or passes a given test on states at
offset `0`, which then holds for the lattice.

## Main definitions

* `SmallIndexSubfactors.FinishedEntry`: a finished state with its certificates.
* `SmallIndexSubfactors.finishedLeaf`: the test.

## Main results

* `SmallIndexSubfactors.exists_of_finishedLeaf`: a realised lattice with such a truncation has
  one at offset `0` that passes the given test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

/-- A finished state above its chain, with a certificate that it is a translate of a family and
certificates for single lengths of the chain. -/
structure FinishedEntry where
  /-- The depths above the chain. -/
  tail : List LevelUnits
  /-- The certificate of the family. -/
  cert : FamilyCert
  /-- Certificates for single lengths of the chain. -/
  kills : List (ℕ × FinishedCertificate)

/-- The test that the length `n` of the chain is settled for a state with `r` chain edges: out
of reach as the state starts at the base for `r < R`, certified impossible, or giving a state at
the base that passes `ok`. -/
def lengthSettled (ok : List LevelUnits → Bool) (R r : ℕ) (e : FinishedEntry) (n : ℕ) : Bool :=
  (decide (r < R) && n != r) || ok (chainState n ++ e.tail) ||
    e.kills.any fun k => k.1 == n &&
      finishedKill ((chainState n ++ e.tail).map LevelUnits.leftRows) k.2

/-- The test of a state with `r` chain edges: up to relabelling it is a listed state, or one with
its two graphs exchanged, and all lengths of its chain are settled. The certificate of the
family reads the first graph of the listed state, those of single lengths that of the state. -/
def finishedLeaf (ok : List LevelUnits → Bool) (es : List FinishedEntry) (R r : ℕ)
    (s : List LevelUnits) : Bool :=
  es.any fun e =>
    let t := (chainState r ++ e.tail).map LevelUnits.leftRows
    let e' := { e with tail := e.tail.map LevelUnits.exchange }
    (sameUpTo s (chainState r ++ e.tail) && isFamilyLeaf r (lengthSettled ok R r e) [e.cert] t) ||
      (sameUpTo s (chainState r ++ e'.tail) &&
        endsEmpty ((chainState r ++ e'.tail).map LevelUnits.leftRows) &&
        isFamilyLeaf r (lengthSettled ok R r e') [e.cert] t)

/-- Chain states at an even offset join. -/
theorem chainState_append_chainState {m : ℕ} (hm : Even m) : ∀ r,
    chainState m ++ chainState r = chainState (m + r)
  | 0 => by simp [chainState]
  | r + 1 => by
    rw [chainState, ← List.append_assoc, chainState_append_chainState hm r, ← Nat.add_assoc,
      chainState, Nat.add_mod, Nat.even_iff.1 hm, Nat.zero_add, Nat.mod_mod]

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The squared modulus of a realised lattice with a closed truncation is cyclotomic. -/
theorem sq_modulus_mem_maxCyclotomic_of_endsEmpty (hst : L.IsStandard) (hR : IsRealised.{u} L)
    {D : DepthMatching L.wgraph L.dual.wgraph} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D 0 lv lv' s)
    (hend : endsEmpty (s.map LevelUnits.leftRows) = true) :
    ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ := by
  have hG := L.isGraded_wgraph hst
  set T := s.map LevelUnits.leftRows with hT
  have hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow L.wgraph (lv i)) :=
    fun i hi => by
      have hi' : i < s.length := by rwa [hT, List.length_map] at hi
      rw [List.getD_eq_getElem _ _ hi]
      simp only [hT, List.getElem_map]
      simpa using (hs.describes i hi').rows_eq.1
  have hlv : ∀ i, i ≤ T.length → IsLevelList L.wgraph i (lv i) := fun i hi => by
    simpa using hs.isLevelList_left i (by rwa [hT, List.length_map] at hi)
  obtain ⟨φ, -⟩ := exists_equiv_pieceLabels hG lv hs.length_left hlv hrows
    (depth_le_of_endsEmpty hG lv hlv hrows hend)
  obtain ⟨K, _, _, _, P, Q, -, hidx, hPQ⟩ := hR
  exact sq_modulus_mem_maxCyclotomic hPQ hidx (Finite.of_equiv _ φ)

/-- **A finished state with all open lengths settled gives a truncation at offset `0` that passes
the test.** -/
theorem exists_of_finishedLeaf (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5) {es : List FinishedEntry}
    (hes : ∀ e ∈ es, e.cert.family.check = true) {D : DepthMatching L.wgraph L.dual.wgraph}
    {R m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (hm : Even m) (hmr : m = 0 ∨ R ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hs : IsTruncationFrom D m lv lv' s) {ok : List LevelUnits → Bool}
    (hdead : finishedLeaf ok es R r s = true) :
    ∃ kv kv' t, IsTruncationFrom D 0 kv kv' t ∧ ok t = true := by
  simp only [finishedLeaf, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hdead
  obtain ⟨e, he, hdead⟩ := hdead
  have hc0 : L.wgraph.IsChainOf (m + 1) c := hc.mono (by omega)
  have hc0' : L.dual.wgraph.IsChainOf (m + 1) c' := hc'.mono (by omega)
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  have hcs : ∀ K ∈ [e.cert], K.family.check = true := fun K hK => by
    rw [List.mem_singleton] at hK
    exact hK ▸ hes e he
  -- a listed state with an empty last depth, read in the first or in the second graph
  have key : ∀ e₀ : FinishedEntry, ∀ kv kv',
      IsTruncationFrom D m kv kv' (chainState r ++ e₀.tail) →
      endsEmpty ((chainState r ++ e₀.tail).map LevelUnits.leftRows) = true →
      (((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ → lengthSettled ok R r e₀ (m + r) = true) →
      ∃ l l' t, IsTruncationFrom D 0 l l' t ∧ ok t = true := by
    intro e₀ kv kv' ht hend hleaf
    obtain ⟨l, l', hl⟩ := ht.exists_chainState_append hc0 hc0'
    have hne : (chainState r ++ e₀.tail).map LevelUnits.leftRows ≠ [] := fun h => by
      simp [endsEmpty, h] at hend
    have hok := hleaf (sq_modulus_mem_maxCyclotomic_of_endsEmpty hst hR hl (by
      rw [endsEmpty, List.map_append, List.getLast?_append_of_ne_nil _ hne]
      exact hend))
    simp only [lengthSettled, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.any_eq_true, beq_iff_eq] at hok
    rcases hok with (⟨hlt, hne'⟩ | hok) | ⟨k, -, hk, hkill⟩
    · exact absurd (by rw [hmr.resolve_right (Nat.not_le.2 hlt), Nat.zero_add]) hne'
    · refine ⟨l, l', _, hl, ?_⟩
      rwa [← List.append_assoc, chainState_append_chainState hm]
    · exfalso
      refine false_of_finishedKill hst hR h4 h5 ht hc0 hc0' (C := k.2) ?_
      rwa [← List.append_assoc, chainState_append_chainState hm]
  rcases hdead with ⟨hsame, hleaf⟩ | ⟨⟨hsame, hend⟩, hleaf⟩
  · obtain ⟨kv, kv', ht⟩ := hs.exists_of_sameUpTo hsame
    have hend : endsEmpty ((chainState r ++ e.tail).map LevelUnits.leftRows) = true := by
      simp only [isFamilyLeaf, Bool.and_eq_true] at hleaf
      exact hleaf.1.2
    exact key e kv kv' ht hend fun hcyc => allowed_of_isFamilyLeaf (L.isGraded_wgraph hst) hd hcyc
      hm hc hcs hleaf kv (fun i hi => ht.isLevelList_left i (by rwa [List.length_map] at hi))
      fun i hi => by
        rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
        exact (ht.describes i (by rwa [List.length_map] at hi)).rows_eq.1
  · obtain ⟨kv, kv', ht⟩ := hs.exists_of_sameUpTo hsame
    refine key { e with tail := e.tail.map LevelUnits.exchange } kv kv' ht hend fun hcyc => ?_
    have ht' := ht.exchange
    rw [List.map_append, map_exchange_chainState, List.map_map,
      show LevelUnits.exchange ∘ LevelUnits.exchange = id from
        funext LevelUnits.exchange_exchange, List.map_id] at ht'
    exact allowed_of_isFamilyLeaf
      (L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)) hd hcyc
      hm hc' hcs hleaf kv' (fun i hi => ht'.isLevelList_left i (by rwa [List.length_map] at hi))
      fun i hi => by
        rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
        exact (ht'.describes i (by rwa [List.length_map] at hi)).rows_eq.1

end SmallIndexSubfactors
