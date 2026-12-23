import Canon.Quantum.CSSCode
import Mathlib.Data.Real.Basic

/-!
# Clustering of approximate codewords

A vector that violates only a few checks of a code need not be close to a codeword. A CSS code
*clusters approximate codewords* when, up to the row space of the opposite check matrix, such a
vector is either very light or very heavy. Families of quantum codes with this property give local
Hamiltonians without trivial states of low energy.

## Main definitions

* `Published.Quantum.weightModulo S y`: the least weight of a vector `y + s` with `s` in `S`.
* `Published.Quantum.approximateCodewords H δ`: the vectors that violate at most the fraction `δ` of
  the checks of `H`.
* `Published.Quantum.Clusters H H' c₁ c₂ δ₀`: the approximate codewords of `H` are light or heavy
  modulo the row space of `H'`.
* `Published.Quantum.ClustersCodewords C c₁ c₂ δ₀`: the same for both check matrices of a CSS code.
* `Published.Quantum.IsClusteringFamily C`: a family of CSS codes does so with common constants.
-/

namespace Published.Quantum

variable {n m m' : ℕ}

/-- The weight of a binary vector `y` modulo a set `S` of vectors: the least Hamming weight of the
vectors `y + s` with `s` in `S`, which is the Hamming distance from `y` to `S`.

See more: abn-nlts-hamiltonians-good p.4
Convention: the value for the empty set is 0. -/
noncomputable def weightModulo (S : Set (Fin n → ZMod 2)) (y : Fin n → ZMod 2) : ℕ :=
  sInf ((fun s => hammingNorm (y + s)) '' S)

/-- The approximate codewords of a check matrix `H` with `m` rows: the vectors `y` that violate at
most `δ m` of the checks, so that `H y` has weight at most `δ m`.

See more: abn-nlts-hamiltonians-good p.4 -/
def approximateCodewords (H : Matrix (Fin m) (Fin n) (ZMod 2)) (δ : ℝ) : Set (Fin n → ZMod 2) :=
  {y | hammingNorm (H.mulVec y) ≤ δ * m}

/-- The clustering property of a check matrix `H` with respect to a second one, `H'`, with the
constants `c₁`, `c₂` and `δ₀`: for `0 ≤ δ < δ₀`, a vector that violates at most the fraction `δ` of
the checks of `H` has weight at most `c₁ δ n` or at least `c₂ n` modulo the row space of `H'`.

See more: abn-nlts-hamiltonians-good p.4 -/
def Clusters (H : Matrix (Fin m) (Fin n) (ZMod 2)) (H' : Matrix (Fin m') (Fin n) (ZMod 2))
    (c₁ c₂ δ₀ : ℝ) : Prop :=
  ∀ δ, 0 ≤ δ → δ < δ₀ → ∀ y ∈ approximateCodewords H δ,
    weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y ≤ c₁ * δ * n ∨
      c₂ * n ≤ weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y

/-- A CSS code clusters approximate codewords, with the constants `c₁`, `c₂` and `δ₀`: each of its
check matrices has the clustering property with respect to the other one. The row space of `HX` is
the dual of the code `ker HX`.

See more: abn-nlts-hamiltonians-good p.4
Convention: the constants are arguments, since it matters only for a family of codes that there are some. -/
def ClustersCodewords (C : _root_.Quantum.CSSCode n m m') (c₁ c₂ δ₀ : ℝ) : Prop :=
  Clusters C.HZ C.HX c₁ c₂ δ₀ ∧ Clusters C.HX C.HZ c₁ c₂ δ₀

/-- A family of CSS codes clusters approximate codewords when positive constants `c₁`, `c₂` and `δ₀`
serve for all its members.

See more: abn-nlts-hamiltonians-good p.4 -/
def IsClusteringFamily {I : Type*} {n mX mZ : I → ℕ}
    (C : ∀ i, _root_.Quantum.CSSCode (n i) (mX i) (mZ i)) : Prop :=
  ∃ c₁ c₂ δ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₀ ∧ ∀ i, ClustersCodewords (C i) c₁ c₂ δ₀

end Published.Quantum
