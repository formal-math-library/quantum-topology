import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeafGHJ
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeavesBelowFive
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Completeness

/-!
# Index between four and five: completeness from the shapes of eight leaves

The two principal graphs are matched by duality, and the eight classes are given by tests that a
closed state at offset `0` has the shape of the Haagerup, extended Haagerup or Asaeda–Haagerup
pair, of one of their duals, of the pair `3311` or of the pair `2221`. If every leaf of the runs
leads to such a state, there is room for ten standard invariants.

## Main definitions

* `SmallIndexSubfactors.shapeLeaf`: the test for one of the eight shapes.

## Main results

* `SmallIndexSubfactors.exists_isomorphic_of_search`: the bound from these.
-/

open Subfactor Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

/-- The test that a closed state has the shape of one of the eight pairs of index between four
and five. -/
noncomputable def shapeLeaf (s : List LevelUnits) : Bool :=
  haagerupLeaf s || haagerupDualLeaf s || ehLeaf s || ehDualLeaf s || ahLeaf s || ahDualLeaf s ||
    ghjLeaf s || q2221Leaf s

/-- At most ten standard invariants in `(4, 5)`, from tables of the search that close
on leaves each of which leads to one of the eight shapes at offset `0`. The filters are
associativity and the norm bound `5`. -/
theorem exists_isomorphic_of_search (R : ℕ) (hR : 2 ≤ R) (leaf : ℕ → List LevelUnits → Bool)
    (hleaf : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄) (hst : L.IsStandard), IsRealised.{u} L → 4 < L.modulus ^ 2 →
        L.modulus ^ 2 < 5 → ∀ m r c c' lv lv' s, Even m → 2 ≤ r → (m = 0 ∨ R ≤ r) →
          L.wgraph.IsChainOf (m + r + 1) c → L.dual.wgraph.IsChainOf (m + r + 1) c' →
          ¬ L.wgraph.IsChain (m + r + 2) → IsTruncationFrom (depthMatching L hst) m lv lv' s →
          leaf r s = true →
          ∃ kv kv' s₀, IsTruncationFrom (depthMatching L hst) 0 kv kv' s₀ ∧ shapeLeaf s₀ = true)
    (hrun : ∀ r ∈ List.range' 2 R, ∃ T, closesWith 4 (searchFilters 5 1)
      (fun s => stillChain r (s.map LevelUnits.leftRows) || leaf r s) (chainState r :: T) = true)
    (𝔄 : Fin 11 → Type) [∀ k, Ring (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] (L : ∀ k, LambdaLattice (𝔄 k))
    (hL : ∀ k, (L k).IsStandard ∧ IsRealised.{u} (L k) ∧ (L k).alg 0 1 = ⊥ ∧
      4 < (L k).modulus ^ 2 ∧
      (L k).modulus ^ 2 < 5 ∧ ¬ (L k).toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ k l, k ≠ l ∧ (L k).Isomorphic (L l) := by
  refine exists_isomorphic_of_runs (fun i 𝔄 _ _ _ _ L => ∃ hst : L.IsStandard,
      ∃ lv lv' s, IsTruncationFrom (depthMatching L hst) 0 lv lv' s ∧
        ![haagerupLeaf, haagerupDualLeaf, ehLeaf, ehDualLeaf, ahLeaf, ahDualLeaf, ghjLeaf,
          q2221Leaf] i s = true)
    (fun 𝔄 _ _ _ _ L D => ∃ hst : L.IsStandard, D = depthMatching L hst) (searchFilters 5 1) R
    hR _ ?_ ?_ hrun ?_ ?_ ?_ 𝔄 L hL
  · exact fun 𝔄 _ _ _ _ L hst _ _ => ⟨_, hst, rfl⟩
  · rintro 𝔄 _ _ _ _ L D hst - h5 ⟨_, rfl⟩ m -
    exact soundFrom_searchFilters hst (by simpa using h5) m
  · rintro 𝔄 _ _ _ _ L D m r c c' lv lv' s hst hL h4 h5 ⟨_, rfl⟩ hm hr hmr hc hc' hn hs h
    obtain ⟨kv, kv', t₀, ht, h⟩ :=
      hleaf 𝔄 L hst hL h4 h5 m r c c' lv lv' s hm hr hmr hc hc' hn hs h
    simp only [shapeLeaf, Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    exacts [⟨0, hst, kv, kv', t₀, ht, h⟩, ⟨1, hst, kv, kv', t₀, ht, h⟩,
      ⟨2, hst, kv, kv', t₀, ht, h⟩, ⟨3, hst, kv, kv', t₀, ht, h⟩, ⟨4, hst, kv, kv', t₀, ht, h⟩,
      ⟨5, hst, kv, kv', t₀, ht, h⟩, ⟨6, hst, kv, kv', t₀, ht, h⟩, ⟨7, hst, kv, kv', t₀, ht, h⟩]
  · rintro i 𝔄 𝔅 _ _ _ _ _ _ _ _ L L' hst hst' h6 ⟨_, lv, lv', s, hs, hi⟩
      ⟨_, ll, ll', s', hs', hi'⟩
    fin_cases i
    · exact isomorphic_of_haagerupLeaf hst hst' hs hs' hi hi'
    · exact isomorphic_of_haagerupDualLeaf hst hst' hs hs' hi hi'
    · exact isomorphic_of_ehLeaf hst hst' hs hs' hi hi'
    · exact isomorphic_of_ehDualLeaf hst hst' hs hs' hi hi'
    · exact isomorphic_of_ahLeaf hst hst' hs hs' hi hi'
    · exact isomorphic_of_ahDualLeaf hst hst' hs hs' hi hi'
    all_goals simp at h6
  · rintro i 𝔄 𝔅 ℭ _ _ _ _ _ _ _ _ _ _ _ _ L₁ L₂ L₃ h₁ h₂ h₃ h6 ⟨_, lv, lv', s, hs, hi⟩
      ⟨_, lw, lw', t', ht, hj⟩ ⟨_, lx, lx', v, hv, hk⟩
    fin_cases i
    iterate 6 simp at h6
    · let 𝔇 : Fin 3 → Type := fun | 0 => 𝔄 | 1 => 𝔅 | 2 => ℭ
      let _ : ∀ a, Ring (𝔇 a) := fun
        | 0 => inferInstanceAs (Ring 𝔄) | 1 => inferInstanceAs (Ring 𝔅)
        | 2 => inferInstanceAs (Ring ℭ)
      let _ : ∀ a, StarRing (𝔇 a) := fun
        | 0 => inferInstanceAs (StarRing 𝔄) | 1 => inferInstanceAs (StarRing 𝔅)
        | 2 => inferInstanceAs (StarRing ℭ)
      let _ : ∀ a, Algebra ℂ (𝔇 a) := fun
        | 0 => inferInstanceAs (Algebra ℂ 𝔄) | 1 => inferInstanceAs (Algebra ℂ 𝔅)
        | 2 => inferInstanceAs (Algebra ℂ ℭ)
      have : ∀ a, StarModule ℂ (𝔇 a) := fun
        | 0 => inferInstanceAs (StarModule ℂ 𝔄) | 1 => inferInstanceAs (StarModule ℂ 𝔅)
        | 2 => inferInstanceAs (StarModule ℂ ℭ)
      let M : ∀ a, LambdaLattice (𝔇 a) := fun | 0 => L₁ | 1 => L₂ | 2 => L₃
      obtain ⟨a, b, hab, h⟩ := isomorphic_of_three_ghjLeaf (M := M)
        (lv := fun | 0 => lv | 1 => lw | 2 => lx) (lv' := fun | 0 => lv' | 1 => lw' | 2 => lx')
        (s := ![s, t', v]) (fun | 0 => h₁ | 1 => h₂ | 2 => h₃)
        (fun | 0 => hs | 1 => ht | 2 => hv) (fun | 0 => hi | 1 => hj | 2 => hk)
      fin_cases a <;> fin_cases b
      exacts [absurd rfl hab, .inl h, .inr (.inl h), .inl h.symm, absurd rfl hab, .inr (.inr h),
        .inr (.inl h.symm), .inr (.inr h.symm), absurd rfl hab]
    · exact isomorphic_of_three_q2221Leaf h₁ h₂ h₃ hs ht hv hi hj hk

end SmallIndexSubfactors
