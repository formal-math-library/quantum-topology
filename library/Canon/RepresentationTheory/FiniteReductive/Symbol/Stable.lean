import Canon.RepresentationTheory.FiniteReductive.Symbol
import Mathlib.Combinatorics.Enumerative.Partition.Basic

namespace LusztigSymbol

/-- The base multiset `Z̃⁰ = {0, a, …, (N-1)a, b', a + b', …, (N+r-1)a + b'}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
def baseMultiset (a b N : ℕ) : Multiset ℕ :=
  (Multiset.range N).map (a * ·) + (Multiset.range (N + b / a)).map (fun i ↦ a * i + b % a)

/-- The set `MN_{a,b}` of multisets `Z̃ = {z̃₁ ≤ ⋯ ≤ z̃_{2N+r}}` of naturals such that: if
`b' = 0`, `Z̃` has at least `N + r` distinct entries, none repeated more than twice, all
divisible by `a`; if `b' > 0`, the entries are distinct, `N` of them divisible by `a` and
`N + r` of them `≡ b' mod a`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
def admissibleMultisets (a b N : ℕ) : Set (Multiset ℕ) :=
  {Z | Multiset.card Z = 2 * N + b / a ∧
    (b % a = 0 → N + b / a ≤ Z.toFinset.card ∧ (∀ z ∈ Z, Z.count z ≤ 2) ∧ ∀ z ∈ Z, z % a = 0) ∧
    (b % a ≠ 0 → Z.Nodup ∧ Z.countP (· % a = 0) = N ∧ Z.countP (· % a = b % a) = N + b / a)}

/-- The singles of a multiset `Z̃`: its entries of multiplicity one (the set `Z` of §22.6).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
def singles (Z : Multiset ℕ) : Finset ℕ := Z.toFinset.filter (Z.count · = 1)

/-- The doubles of a multiset `Z̃`: its other entries (multiplicity two on `MN_{a,b}`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-set-multisets-mn-b-singles-doubles. -/
def doubles (Z : Multiset ℕ) : Finset ℕ := Z.toFinset.filter (Z.count · ≠ 1)

/-- The rank of `Z̃ ∈ MN_{a,b}`: the `n` with `Σ z̃ₖ - Σ Z̃⁰ = a n`, i.e.
`Σ z̃ₖ = an + aN² + N(b - a) + a·C(r,2) + b'r`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-rank-multiset-z-mn-b. -/
def rank (a b N : ℕ) (Z : Multiset ℕ) : ℕ := (Z.sum - (baseMultiset a b N).sum) / a

/-- The set `MN_{a,b;n}` of multisets in `MN_{a,b}` of rank `n`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-def-rank-multiset-z-mn-b. -/
def admissibleMultisetsOfRank (a b N n : ℕ) : Set (Multiset ℕ) :=
  {Z | Z ∈ admissibleMultisets a b N ∧ rank a b N Z = n}

/-- The set `SyN_{a,b;n}` of symbols `Λ = (λ₁ < ⋯ < λ_{N+r} / μ₁ < ⋯ < μ_N)` with every `λᵢ ≡ b'`
and every `μⱼ ≡ 0 mod a`, and `Σλᵢ + Σμⱼ = an + Σ Z̃⁰ = an + aN² + N(b - a) + a·C(r,2) + b'r`.
The map `π_N : SyN_{a,b;n} → MN_{a,b;n}` is `LusztigSymbol.toMultiset`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.7.
Catalogue: rt-def-lusztig-shoji-symbol. -/
def symbols (a b N n : ℕ) : Set LusztigSymbol :=
  {Λ | Λ.top.card = N + b / a ∧ Λ.bottom.card = N ∧ (∀ x ∈ Λ.top, x % a = b % a) ∧
    (∀ y ∈ Λ.bottom, y % a = 0) ∧ Λ.toMultiset.sum = a * n + (baseMultiset a b N).sum}

/-- The part `α_{j+1}` of a partition `α` (parts in non-increasing order, `0` past the last
part), computed as the number of columns of the Young diagram of `α` of length `> j`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-con-symbol-attached-bipartition-entries-i-j. -/
def partEntry {k : ℕ} (α : k.Partition) (j : ℕ) : ℕ :=
  ((Finset.range k).filter (fun c ↦ j < α.parts.countP (c < ·))).card

/-- The symbol `Λ` of a bipartition `(α, β)`: `λᵢ = a(α_{N+r-i+1} + i - 1) + b'` for
`i ∈ [1, N + r]` and `μⱼ = a(β_{N-j+1} + j - 1)` for `j ∈ [1, N]`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.10.
Catalogue: rt-con-symbol-attached-bipartition-entries-i-j. -/
def ofBipartition (a b N : ℕ) {k l : ℕ} (α : k.Partition) (β : l.Partition) : LusztigSymbol where
  top := (Finset.range (N + b / a)).image
    (fun i ↦ a * (partEntry α (N + b / a - 1 - i) + i) + b % a)
  bottom := (Finset.range N).image (fun j ↦ a * (partEntry β (N - 1 - j) + j))

/-- The symbol `Λ_Y` (for `b' = 0`) attached to a multiset `Z̃` and a subset `Y` of its singles
`Z`: top row `(Z - Y) ∪ doubles`, bottom row `Y ∪ doubles`; `Y` is read as `Y ∩ Z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.23.
Catalogue: rt-con-symbol-lambda-y-attached-subset-y-singles-multiset. -/
def ofSingles (Z : Multiset ℕ) (Y : Finset ℕ) : LusztigSymbol where
  top := (singles Z \ Y) ∪ doubles Z
  bottom := (singles Z ∩ Y) ∪ doubles Z

/-- The one-step relation `(N, x) ~ (N + 1, f x)` on `Σ N, S N`, whose generated equivalence
relation defines the inductive limit of a sequence of sets `S N` along a map `f`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.7.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
def StepRel {X : Type} (S : ℕ → Set X) (f : X → X) (p q : Σ N, S N) : Prop :=
  q.1 = p.1 + 1 ∧ (q.2 : X) = f p.2

/-- The stabilization map `MN_{a,b} → M^{N+1}_{a,b}`, `{z̃ₖ} ↦ {0, b', z̃₁ + a, …, z̃_{2N+r} + a}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
def stabilizeMultiset (a b : ℕ) (Z : Multiset ℕ) : Multiset ℕ :=
  {0, b % a} + Z.map (· + a)

/-- The inductive limit `M_{a,b;n}` of `(MN_{a,b;n})_N` along the stabilization maps.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.6.
Catalogue: rt-con-stabilization-maps-multisets-mn-b-n-inductive-limit-m-b-n. -/
def StableMultiset (a b n : ℕ) : Type :=
  Quot (StepRel (fun N ↦ admissibleMultisetsOfRank a b N n) (stabilizeMultiset a b))

/-- The stabilization map `SyN_{a,b;n} → Sy^{N+1}_{a,b;n}`,
`(λ₁, …, λ_{N+r} / μ₁, …, μ_N) ↦ (b', λ₁ + a, …, λ_{N+r} + a / 0, μ₁ + a, …, μ_N + a)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.7.
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
def stabilize (a b : ℕ) (Λ : LusztigSymbol) : LusztigSymbol where
  top := insert (b % a) (Λ.top.image (· + a))
  bottom := insert 0 (Λ.bottom.image (· + a))

/-- The inductive limit `Sy_{a,b;n}` of `(SyN_{a,b;n})_N` along the stabilization maps.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.7.
Catalogue: rt-con-stabilization-maps-symbols-syn-b-n-inductive-limit-sy-b-n. -/
def StableSymbol (a b n : ℕ) : Type :=
  Quot (StepRel (fun N ↦ symbols a b N n) (stabilize a b))

end LusztigSymbol
