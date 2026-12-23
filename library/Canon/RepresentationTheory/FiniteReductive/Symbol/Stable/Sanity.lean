import Canon.RepresentationTheory.FiniteReductive.Symbol.Stable

namespace LusztigSymbol.Sanity

open LusztigSymbol

/-- The base multiset `Z̃⁰` is `{0, 1, 3}` for `(a, b, N) = (2, 3, 1)` and `{0, 0, 1, 1}` for
`(a, b, N) = (1, 0, 2)`, and lies in `MN_{a,b}` in both cases.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
theorem baseMultiset_mem :
    baseMultiset 2 3 1 = {0, 1, 3} ∧ baseMultiset 2 3 1 ∈ admissibleMultisets 2 3 1 ∧
      baseMultiset 1 0 2 = {0, 0, 1, 1} ∧ baseMultiset 1 0 2 ∈ admissibleMultisets 1 0 2 := by
  simp only [admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- For `(a, b) = (1, 2)` (`r = 2`, `b' = 0`), `N = 1`: `{0, 0, 1, 2}` (three distinct entries)
lies in `MN_{a,b}`.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
theorem mem_admissibleMultisets_doubles :
    ({0, 0, 1, 2} : Multiset ℕ) ∈ admissibleMultisets 1 2 1 := by
  rw [admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- Non-instances: `{0, 0, 0, 1}` (an entry thrice) is not in `M²_{1,0}`; `{0, 0, 1, 1}` (two
distinct entries, fewer than `N + r = 3`) is not in `M¹_{1,2}`; `{0, 2, 5}` (two entries
divisible by `2` where `N = 1`) is not in `M¹_{2,3}`.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
theorem not_mem_admissibleMultisets :
    ({0, 0, 0, 1} : Multiset ℕ) ∉ admissibleMultisets 1 0 2 ∧
      ({0, 0, 1, 1} : Multiset ℕ) ∉ admissibleMultisets 1 2 1 ∧
      ({0, 2, 5} : Multiset ℕ) ∉ admissibleMultisets 2 3 1 := by
  simp only [admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- The singles of `{0, 0, 1, 2}` are `{1, 2}` and its doubles are `{0}`.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
theorem singles_doubles :
    singles {0, 0, 1, 2} = {1, 2} ∧ doubles {0, 0, 1, 2} = {0} := by
  decide

/-- `Z̃⁰` has rank `0` (for `(a, b, N) = (2, 3, 2)`), and the sum of its entries is
`aN² + N(b - a) + a·C(r,2) + b'r` over `ℤ`, both with `b < a` (`(a, b, N) = (2, 1, 2)`) and
with `r = 2`, `b' = 1` (`(a, b, N) = (2, 5, 2)`).
Catalogue: rt-def-rank-multiset-z-mn-b. -/
theorem rank_baseMultiset :
    rank 2 3 2 (baseMultiset 2 3 2) = 0 ∧
      ((baseMultiset 2 1 2).sum : ℤ) = 2 * 2 ^ 2 + 2 * (1 - 2) ∧
      ((baseMultiset 2 5 2).sum : ℤ) = 2 * 2 ^ 2 + 2 * (5 - 2) + 2 * 1 + 1 * 2 := by
  decide

/-- For `(a, b, N) = (2, 3, 1)`: `{0, 1, 5}` has rank `1` and `{0, 3, 5}` has rank `2`
(sums `6`, `8` against `Σ Z̃⁰ = 4`, divided by `a = 2`).
Catalogue: rt-def-rank-multiset-z-mn-b. -/
theorem rank_two_three : rank 2 3 1 {0, 1, 5} = 1 ∧ rank 2 3 1 {0, 3, 5} = 2 := by
  decide

/-- For `(a, b, N) = (1, 0, 1)`: `{0, 2}` and `{1, 1}` lie in `MN_{1,0;2}`, `{0, 1}` does not (it
has rank `1`); and `{0, 0, 0, 2}` has rank `0` at `N = 2` but is not in `MN_{1,0;0}`.
Catalogue: rt-def-rank-multiset-z-mn-b. -/
theorem mem_admissibleMultisetsOfRank :
    ({0, 2} : Multiset ℕ) ∈ admissibleMultisetsOfRank 1 0 1 2 ∧
      ({1, 1} : Multiset ℕ) ∈ admissibleMultisetsOfRank 1 0 1 2 ∧
      ({0, 1} : Multiset ℕ) ∉ admissibleMultisetsOfRank 1 0 1 2 ∧
      rank 1 0 2 {0, 0, 0, 2} = 0 ∧
      ({0, 0, 0, 2} : Multiset ℕ) ∉ admissibleMultisetsOfRank 1 0 2 0 := by
  simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `({1, 5} / {0})` lies in `Sy¹_{2,3;1}` and `π₁` sends it to `{0, 1, 5} ∈ M¹_{2,3;1}`.
Catalogue: rt-def-lusztig-shoji-symbol. -/
theorem mem_symbols_two_three :
    (⟨{1, 5}, {0}⟩ : LusztigSymbol) ∈ symbols 2 3 1 1 ∧
      toMultiset ⟨{1, 5}, {0}⟩ = {0, 1, 5} ∧
      ({0, 1, 5} : Multiset ℕ) ∈ admissibleMultisetsOfRank 2 3 1 1 := by
  simp only [symbols, admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- With `b' = 0`: `({0, 1} / {0, 2})` lies in `Sy²_{1,0;1}` and `π₂` sends it to
`{0, 0, 1, 2} ∈ M²_{1,0;1}`, the entry `0` becoming a double.
Catalogue: rt-def-lusztig-shoji-symbol. -/
theorem mem_symbols_doubles :
    (⟨{0, 1}, {0, 2}⟩ : LusztigSymbol) ∈ symbols 1 0 2 1 ∧
      toMultiset ⟨{0, 1}, {0, 2}⟩ ∈ admissibleMultisetsOfRank 1 0 2 1 := by
  simp only [symbols, admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- Non-instances for `(a, b, N) = (2, 3, 1)`: `({1, 5} / {0})` is not of rank `2`;
`({0, 4} / {2})` (wrong congruences, right sum) and `({0} / {1, 5})` (rows exchanged) are not
symbols of rank `1`.
Catalogue: rt-def-lusztig-shoji-symbol. -/
theorem not_mem_symbols :
    (⟨{1, 5}, {0}⟩ : LusztigSymbol) ∉ symbols 2 3 1 2 ∧
      (⟨{0, 4}, {2}⟩ : LusztigSymbol) ∉ symbols 2 3 1 1 ∧
      (⟨{0}, {1, 5}⟩ : LusztigSymbol) ∉ symbols 2 3 1 1 := by
  simp only [symbols, Set.mem_ofPred_eq]; decide

/-- For `(a, b) = (2, 3)` and `(α, β) = ((1), ∅)`: the symbol is `({1, 5} / {0})` at `N = 1`, a
symbol of rank `1`.
Catalogue: rt-con-symbol-attached-bipartition-entries-i-j. -/
theorem ofBipartition_one_empty :
    ofBipartition 2 3 1 (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 0) =
        ⟨{1, 5}, {0}⟩ ∧
      ofBipartition 2 3 1 (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 0) ∈
        symbols 2 3 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [symbols, Set.mem_ofPred_eq]; decide

/-- Replacing `N = 1` by `N = 2` applies the stabilization map: for `(a, b) = (2, 3)` and
`((1), ∅)` the symbol at `N = 2` is `({1, 3, 7} / {0, 2})`, the image of `({1, 5} / {0})`.
Catalogue: rt-con-symbol-attached-bipartition-entries-i-j. -/
theorem ofBipartition_succ :
    ofBipartition 2 3 2 (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 0) =
        ⟨{1, 3, 7}, {0, 2}⟩ ∧
      ofBipartition 2 3 2 (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 0) =
        stabilize 2 3 (ofBipartition 2 3 1 (Nat.Partition.indiscrete 1)
          (Nat.Partition.indiscrete 0)) := by
  refine ⟨?_, ?_⟩ <;> rw [LusztigSymbol.ext_iff] <;> decide

/-- For `(a, b, N) = (1, 0, 2)` and `(α, β) = ((2, 1), (1))`: `λ = (0 + α₂, 1 + α₁) = (1, 3)`,
`μ = (0 + β₂, 1 + β₁) = (0, 2)`, a symbol of rank `|α| + |β| = 4`.
Catalogue: rt-con-symbol-attached-bipartition-entries-i-j. -/
theorem ofBipartition_twoOne_one :
    ofBipartition 1 0 2 (Nat.Partition.ofSums 3 {2, 1} rfl) (Nat.Partition.indiscrete 1) =
        ⟨{1, 3}, {0, 2}⟩ ∧
      ofBipartition 1 0 2 (Nat.Partition.ofSums 3 {2, 1} rfl) (Nat.Partition.indiscrete 1) ∈
        symbols 1 0 2 4 := by
  refine ⟨?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [symbols, Set.mem_ofPred_eq]; decide

/-- For `Z̃ = {0, 0, 1, 2}` (singles `{1, 2}`, double `0`) and `Y = {2}`: `Λ_Y = ({0, 1} / {0, 2})`,
which lies in the fibre `π₂⁻¹(Z̃)` for `(a, b) = (1, 0)` and in `Sy²_{1,0;1}`.
Catalogue: rt-con-symbol-lambda-y-attached-subset-y-singles-multiset. -/
theorem ofSingles_doubles :
    ofSingles {0, 0, 1, 2} {2} = ⟨{0, 1}, {0, 2}⟩ ∧
      ofSingles {0, 0, 1, 2} {2} ∈ fibre 1 0 2 {0, 0, 1, 2} ∧
      ofSingles {0, 0, 1, 2} {2} ∈ symbols 1 0 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [fibre, Set.mem_ofPred_eq]; decide
  · rw [symbols, Set.mem_ofPred_eq]; decide

/-- With `r = 1` (`(a, b) = (1, 1)`, `N = 1`): for `Z̃ = {0, 1, 2}` and `Y = {1}`,
`Λ_Y = ({0, 2} / {1})` lies in the fibre `π₁⁻¹(Z̃)`, with `N + r = 2` top entries.
Catalogue: rt-con-symbol-lambda-y-attached-subset-y-singles-multiset. -/
theorem ofSingles_r_one :
    ofSingles {0, 1, 2} {1} = ⟨{0, 2}, {1}⟩ ∧ ofSingles {0, 1, 2} {1} ∈ fibre 1 1 1 {0, 1, 2} := by
  refine ⟨?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [fibre, Set.mem_ofPred_eq]; decide

/-- Elements of `Y` that are not singles are ignored, whether a double (`0`) or not an entry at
all (`5`): `Λ_{{0, 2, 5}} = Λ_{{2}}` for `Z̃ = {0, 0, 1, 2}`.
Catalogue: rt-con-symbol-lambda-y-attached-subset-y-singles-multiset. -/
theorem ofSingles_inter_singles :
    ofSingles {0, 0, 1, 2} {0, 2, 5} = ofSingles {0, 0, 1, 2} {2} := by
  rw [LusztigSymbol.ext_iff]; decide

/-- For `(a, b) = (2, 3)`: `{0, 1, 5} ↦ {0, 1, 2, 3, 7} ∈ M²_{2,3;1}`, and `Z̃⁰` at `N = 1` goes to
`Z̃⁰` at `N = 2`.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
theorem stabilizeMultiset_two_three :
    stabilizeMultiset 2 3 {0, 1, 5} = {0, 1, 2, 3, 7} ∧
      ({0, 1, 2, 3, 7} : Multiset ℕ) ∈ admissibleMultisetsOfRank 2 3 2 1 ∧
      stabilizeMultiset 2 3 (baseMultiset 2 3 1) = baseMultiset 2 3 2 := by
  simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- With `b' = 0` both new entries are `0`: for `(a, b) = (1, 0)`, `{0, 2} ↦ {0, 0, 1, 3}`,
which lies in `M²_{1,0;2}`.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
theorem stabilizeMultiset_doubles :
    stabilizeMultiset 1 0 {0, 2} = {0, 0, 1, 3} ∧
      ({0, 0, 1, 3} : Multiset ℕ) ∈ admissibleMultisetsOfRank 1 0 2 2 := by
  simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide

/-- In `M_{2,3;1}`, `{0, 1, 5}` at `N = 1` and `{0, 1, 2, 3, 7}` at `N = 2` are the same point.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
theorem stableMultiset_mk_eq :
    (Quot.mk _ ⟨1, ⟨{0, 1, 5}, by
        simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide⟩⟩ :
        StableMultiset 2 3 1) =
      Quot.mk _ ⟨2, ⟨{0, 1, 2, 3, 7}, by
        simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide⟩⟩ :=
  Quot.sound ⟨rfl, by decide⟩

/-- In `M_{1,0;2}`, `{0, 2}` and `{1, 1}` at `N = 1` are different points (the number of entries
`≥ N` is invariant under stabilization).
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
theorem stableMultiset_mk_ne :
    (Quot.mk _ ⟨1, ⟨{0, 2}, by
        simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]; decide⟩⟩ :
        StableMultiset 1 0 2) ≠
      Quot.mk _ ⟨1, ⟨{1, 1}, by
        simp only [admissibleMultisetsOfRank, admissibleMultisets, Set.mem_ofPred_eq]
        decide⟩⟩ := by
  intro h
  have key := congrArg (Quot.lift (fun p : Σ N, ↥(admissibleMultisetsOfRank 1 0 N 2) ↦
    (p.2 : Multiset ℕ).countP (p.1 ≤ ·)) ?compat) h
  case compat =>
    rintro ⟨N, Z, hZ⟩ ⟨M, W, hW⟩ ⟨hM, hZW⟩
    simp only at hM hZW
    subst hM hZW
    simp [stabilizeMultiset, Multiset.countP_eq_card_filter, Multiset.filter_map]
  exact absurd key (by decide)

/-- For `(a, b) = (2, 3)`: `({1, 5} / {0}) ↦ ({1, 3, 7} / {0, 2}) ∈ Sy²_{2,3;1}`, compatibly with
`π_N` and the stabilization of multisets.
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
theorem stabilize_two_three :
    stabilize 2 3 ⟨{1, 5}, {0}⟩ = ⟨{1, 3, 7}, {0, 2}⟩ ∧
      toMultiset (stabilize 2 3 ⟨{1, 5}, {0}⟩) = stabilizeMultiset 2 3 (toMultiset ⟨{1, 5}, {0}⟩) ∧
      stabilize 2 3 ⟨{1, 5}, {0}⟩ ∈ symbols 2 3 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · decide
  · rw [symbols, Set.mem_ofPred_eq]; decide

/-- With `b' = 0`: for `(a, b) = (1, 0)`, `({0, 1} / {0, 2}) ↦ ({0, 1, 2} / {0, 1, 3})`, over
`{0, 0, 1, 1, 2, 3}`, the stabilization of `{0, 0, 1, 2}`.
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
theorem stabilize_doubles :
    stabilize 1 0 ⟨{0, 1}, {0, 2}⟩ = ⟨{0, 1, 2}, {0, 1, 3}⟩ ∧
      toMultiset (stabilize 1 0 ⟨{0, 1}, {0, 2}⟩) = stabilizeMultiset 1 0 {0, 0, 1, 2} := by
  refine ⟨?_, ?_⟩
  · rw [LusztigSymbol.ext_iff]; decide
  · decide

/-- In `Sy_{2,3;1}`, `({1, 5} / {0})` at `N = 1` and `({1, 3, 7} / {0, 2})` at `N = 2` are the same
point.
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
theorem stableSymbol_mk_eq :
    (Quot.mk _ ⟨1, ⟨⟨{1, 5}, {0}⟩, by rw [symbols, Set.mem_ofPred_eq]; decide⟩⟩ :
        StableSymbol 2 3 1) =
      Quot.mk _ ⟨2, ⟨⟨{1, 3, 7}, {0, 2}⟩, by rw [symbols, Set.mem_ofPred_eq]; decide⟩⟩ :=
  Quot.sound ⟨rfl, by rw [LusztigSymbol.ext_iff]; decide⟩

/-- In `Sy_{1,0;1}`, `({1} / {0})` and `({0} / {1})` at `N = 1` are different points (the number
of top entries `≥ N` is invariant under stabilization).
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
theorem stableSymbol_mk_ne :
    (Quot.mk _ ⟨1, ⟨⟨{1}, {0}⟩, by rw [symbols, Set.mem_ofPred_eq]; decide⟩⟩ :
        StableSymbol 1 0 1) ≠
      Quot.mk _ ⟨1, ⟨⟨{0}, {1}⟩, by rw [symbols, Set.mem_ofPred_eq]; decide⟩⟩ := by
  intro h
  have key := congrArg (Quot.lift (fun p : Σ N, ↥(symbols 1 0 N 1) ↦
    ((p.2 : LusztigSymbol).top.filter (p.1 ≤ ·)).card) ?compat) h
  case compat =>
    rintro ⟨N, Λ, hΛ⟩ ⟨M, Λ', hΛ'⟩ ⟨hM, hΛΛ'⟩
    simp only at hM hΛΛ'
    subst hM hΛΛ'
    simp [stabilize, Finset.filter_insert, Finset.filter_image,
      Finset.card_image_of_injective _ (add_left_injective 1)]
  exact absurd key (by decide)

end LusztigSymbol.Sanity
