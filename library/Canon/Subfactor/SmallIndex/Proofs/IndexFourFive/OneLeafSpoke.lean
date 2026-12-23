import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafSpoke
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.CyclotomicIndex
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The spokes with one univalent branch on both sides below index five

In a realised lattice of index in `(4, 5)` a stable quadruple point at depth `n ≥ 3` with exactly
one univalent branch is the `2221` one: the squared modulus is cyclotomic at finite depth.

## Main results

* `SmallIndexSubfactors.oneLeaf_spoke_small`.
-/

open Polynomial GapArithmetic Subfactor.Gap

universe u

namespace SmallIndexSubfactors

open Subfactor

/-- **Only `2221`**: a stable quadruple point at depth `n ≥ 3` with exactly one univalent branch,
in a realised lattice with `4 < d ^ 2 < 5`, is at depth three and no vertex is deeper than four. -/
theorem oneLeaf_spoke_small {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hL : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5) {n : ℕ} (hn : 3 ≤ n)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf n c) {B P Q : L.PrincipalVertex}
    (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c (n - 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0)
    (hP : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj P y ≠ 0)
    (hQ : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj Q y ≠ 0)
    (hs : IsStableDepth L.wgraph n) (hs' : IsStableDepth L.dual.wgraph n) :
    n = 3 ∧ ∀ v, L.wgraph.depth v ≤ 4 :=
  depth_le_of_oneLeaf_spoke hst h4 h5
    (fun hfin => by
      obtain ⟨K, _, _, _, N, M, -, hidx, hinv⟩ := hL
      exact sq_modulus_mem_maxCyclotomic hinv hidx hfin)
    hn hc hBP hBQ hPQ hlev hdown hB hP hQ hs hs'

end SmallIndexSubfactors
