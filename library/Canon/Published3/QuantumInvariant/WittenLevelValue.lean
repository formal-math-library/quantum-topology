/-
The invariant of closed 3-manifolds of a simple Lie algebra at a level, normalised by `S¹ × S²`.
-/
import Canon.QuantumGroup.LevelParameter
import Canon.QuantumInvariant.WRT.Level
import Canon.RootSystem.QuantumDimension
import Canon.Verlinde.Basic

/-!
# Witten's normalisation of the invariant at a level

Let `𝔤` be a simple Lie algebra with Cartan datum `C` and `k` a natural number, the level.  The
modules `V_λ` of the quantum group of `𝔤`, for the dominant weights `λ` of level at most `k`, are
the simple objects of a modular category.  The positive square root `𝒟` of the sum of the squares of
their dimensions is the rank of this category.  The invariant of closed oriented 3-manifolds that
the category gives has in Witten's normalisation the value `1` on `S¹ × S²`, and then the value
`𝒟⁻¹` on the 3-sphere.

## Main definitions

* `Published3.levelRank C k`: the rank `𝒟`.
* `Published3.IsWittenLevelValue C k M o z`: the number `z` is the invariant of `(M, o)` in Witten's
  normalisation.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT.Lie

noncomputable section

namespace Published3

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)

/-- The **rank** `𝒟` of the modular category of a simple Lie algebra at the level `k`: the positive
square root of `∑ λ, (dim_q V_λ)²`, the sum over the dominant weights `λ` of level at most `k`, with
the quantum dimensions at `q = exp (2 π i / (k + h^∨))`.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: standard notion (Hansen, Reshetikhin–Turaev invariants of Seifert 3–manifolds and a rational surgery
formula, arXiv:math/0111057, Section 3)
Convention: the quantum dimension is a rational function of `v`, evaluated at `v = s ^ D` for the root `s` of the level; its value is a positive real number, so the squares are those of the absolute values; a datum that is not simple has no weights of any level and the value `0`. -/
def levelRank : ℝ :=
  √(∑ x ∈ Verlinde.levelWeights C k, ‖RatFunc.eval (algebraMap ℚ ℂ)
    ((C.levelRMatrixRoot k : ℂ) ^ C.index) (C.quantumDimension x)‖ ^ 2)

/-- The value `Δ ^ σ * 𝒟 ^ (-σ - m - 1) * F (L; Ω)` of the surgery formula on the closure `L` of
the braid word `w`, a framed link with `m` components and a linking matrix of signature `σ`.  Here
`F (L; Ω)` is the invariant of `L` with the Kirby colour of the level on every component and
`Δ = F (U₋; Ω)`, for the unknot `U₋` with framing `-1`. -/
def IsWittenLevelValue.surgeryValue {N n : ℕ}
    (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
    (w : List (Fin (n - 1) × Bool)) : ℂ :=
  let σ := ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).signature
  IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ^ σ *
    (levelRank C k : ℂ) ^ (-σ - Fintype.card (ReshetikhinTuraev.Component w) - 1) *
      IsLevelValue.linkValue C k ⊤ ρ col c w

/-- The number `z` is the Witten–Reshetikhin–Turaev invariant `Z_k(M)` of the oriented 3-manifold
`(M, o)` at the level `k`, for the simply connected compact group with Cartan datum `C`, such as
`SU(n)`, in Witten's normalisation `Z_k(S¹ × S²) = 1`.

The manifold is obtained from the 3-sphere by surgery along a framed link `L`, the closure of a
braid word, and `z = Δ ^ σ * 𝒟 ^ (-σ - m - 1) * F (L; Ω)`.  Here `L` has `m` components and a
linking matrix of signature `σ`, `Ω = ∑ dim_q (V_λ) V_λ` is the sum over the dominant weights of
level at most `k`, `F` is the coloured link invariant of the quantum group at
`q = exp (2 π i / (k + h^∨))`, `Δ = F (U₋; Ω)` for the unknot `U₋` with framing `-1`, and `𝒟` is
the rank.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: standard notion (Hansen, Reshetikhin–Turaev invariants of Seifert 3–manifolds and a rational surgery
formula, arXiv:math/0111057, Section 3, formula (2))
Convention: a relation, the independence of the surgery presentation being a theorem; `F` is computed in a sum of highest weight modules over rational functions and evaluated at the root of the level, which for these weights is the invariant of the modular category; Witten's framing of `M` is the canonical one. -/
def IsWittenLevelValue (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  C.IsSimple ∧ ∃ (N : ℕ)
    (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    IsLevelValue.IsModule C k ρ col w₀ ∧ Braid.IsClosureSurgery w M o ∧
      z = IsWittenLevelValue.surgeryValue C k ρ col (braiding C ratParam ρ ρ w₀) w

end Published3

end
