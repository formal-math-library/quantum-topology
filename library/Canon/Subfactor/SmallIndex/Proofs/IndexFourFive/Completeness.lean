import Canon.Lemmas.SmallIndexSubfactors.Completeness.CoverBelowFive
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Assembly

/-!
# Index between four and five: completeness from the search

Among eleven realised irreducible standard λ-lattices of squared modulus in `(4, 5)` other than
Temperley–Lieb–Jones two are isomorphic, given a matching of the two principal graphs, filters
that are sound for it, runs of the search that close, an obligation for each leaf of the runs (it
is impossible or puts the lattice into one of eight classes) and the uniqueness within each
class.

## Main results

* `SmallIndexSubfactors.exists_isomorphic_of_runs`: the bound from these.
-/

open Subfactor Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

/-- At most ten standard invariants in `(4, 5)`, from a matching of the two principal graphs of
each lattice, filters that are sound for it, runs from `2, …, R + 1` chain edges that close,
leaves that put a realised lattice into one of eight classes and uniqueness within the classes. -/
theorem exists_isomorphic_of_runs
    (C : Fin 8 → ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄],
      LambdaLattice 𝔄 → Prop)
    (Matched : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), DepthMatching L.wgraph L.dual.wgraph → Prop)
    (F : StateFilters) (R : ℕ) (hR : 2 ≤ R) (leaf : ℕ → List LevelUnits → Bool)
    (hmatch : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), L.IsStandard → 4 < L.modulus ^ 2 → L.modulus ^ 2 < 5 →
        ∃ D, Matched 𝔄 L D)
    (hfilters : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) D, L.IsStandard → 4 < L.modulus ^ 2 → L.modulus ^ 2 < 5 →
        Matched 𝔄 L D → ∀ m, Even m → F.SoundFrom D m)
    (hrun : ∀ r ∈ List.range' 2 R, ∃ T, closesWith 4 F
      (fun s => stillChain r (s.map LevelUnits.leftRows) || leaf r s) (chainState r :: T) = true)
    (hleaf : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) D m r c c' lv lv' s, L.IsStandard → IsRealised.{u} L →
        4 < L.modulus ^ 2 → L.modulus ^ 2 < 5 → Matched 𝔄 L D → Even m → 2 ≤ r →
        (m = 0 ∨ R ≤ r) → L.wgraph.IsChainOf (m + r + 1) c →
        L.dual.wgraph.IsChainOf (m + r + 1) c' → ¬ L.wgraph.IsChain (m + r + 2) →
        IsTruncationFrom D m lv lv' s → leaf r s = true → ∃ i, C i 𝔄 L)
    (hsame : ∀ i (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅), L.IsStandard → L'.IsStandard →
        i.val < 6 → C i 𝔄 L → C i 𝔅 L' → L.Isomorphic L')
    (hthree : ∀ i (𝔄 𝔅 ℭ : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
      (L₁ : LambdaLattice 𝔄) (L₂ : LambdaLattice 𝔅) (L₃ : LambdaLattice ℭ), L₁.IsStandard →
        L₂.IsStandard → L₃.IsStandard → 6 ≤ i.val → C i 𝔄 L₁ → C i 𝔅 L₂ → C i ℭ L₃ →
        L₁.Isomorphic L₂ ∨ L₁.Isomorphic L₃ ∨ L₂.Isomorphic L₃)
    (𝔄 : Fin 11 → Type) [∀ k, Ring (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] (L : ∀ k, LambdaLattice (𝔄 k))
    (hL : ∀ k, (L k).IsStandard ∧ IsRealised.{u} (L k) ∧ (L k).alg 0 1 = ⊥ ∧
      4 < (L k).modulus ^ 2 ∧
      (L k).modulus ^ 2 < 5 ∧ ¬ (L k).toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ k l, k ≠ l ∧ (L k).Isomorphic (L l) := by
  refine exists_isomorphic_of_eight_classes C ?_ hsame hthree 𝔄 L hL
  intro 𝔄 _ _ _ _ L hst hR' _ h4 h5 hT
  obtain ⟨D, hD⟩ := hmatch 𝔄 L hst h4 h5
  obtain ⟨m, r, c, c', lv, lv', s, hm, hr, hmr, hc, hc', hn, hs, hl⟩ :=
    exists_leaf_of_runs_below_five hst h4 h5 hT D (hfilters 𝔄 L D hst h4 h5 hD) hR hrun
  exact hleaf 𝔄 L D m r c c' lv lv' s hst hR' h4 h5 hD hm hr hmr hc hc' hn hs hl

end SmallIndexSubfactors
