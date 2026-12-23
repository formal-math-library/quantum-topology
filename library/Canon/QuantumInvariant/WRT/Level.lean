/-
The Witten-Reshetikhin-Turaev invariant of a compact group with simple Lie algebra at a level.
-/
import Canon.QuantumInvariant.WRT
import Canon.RootSystem.LacingNumber
import Canon.RootSystem.LevelWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The invariant of a compact group with simple Lie algebra at a level

Let `C` be the Cartan datum of a simple Lie algebra `𝔤`.  A connected compact Lie group `G` with
this Lie algebra is given by its lattice `L` of characters, between the root lattice and the
weight lattice: `L = ⊤` is the simply connected group, and for `sl₂` the even weights are `SO(3)`.
Let `k` be a positive integer, the level, and let `r = k + h∨` with the dual Coxeter number
`h∨`.  In the form on weights that gives the long roots the square length `2` the
parameter of the quantum group is `q = exp (2 π i / r)`.  In the form of this library, which
gives the short roots the square length `2`, the parameter is `exp (2 π i / (d r))`, with `d` the
lacing number, and all powers that occur are powers of

`s = exp (2 π i / (2 d D r))`,

the value given to the variable `v ^ (1 / D)`, where `D` is the determinant of the Cartan matrix.

The Kirby colour is `Ω = ∑ dim_q (V_λ) V_λ` over the dominant weights in `L` of level at most
`k`.  For `L ≠ ⊤` the level has to be one at which the category of `G` is modular, that is, has no
transparent label but `0`; for `SO(3)` these are the levels with `r` odd.  Then
the invariant of the manifold given by surgery on a framed link `L` is
`F (L; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)`.

The coloured link invariants `F` are those of `QuantumInvariant.IsLinkValue`: invariants of the
closures of braid words, computed over rational functions of the variable in a sum of highest
weight modules and evaluated at `s`.  For the weights of level at most `k` they are the
invariants that the tilting category of the quantum group at the root of unity assigns.

## Main definitions

* `WRT.Lie.IsLevelValue C k L M o z`: the complex number `z` is the invariant at level `k` of
  the oriented 3-manifold `(M, o)` for the group with character lattice `L`.  Its ingredients are
  `WRT.Lie.IsLevelValue.param`, the root `s`; `WRT.Lie.IsLevelValue.colour`, the Kirby colour;
  `WRT.Lie.IsLevelValue.linkValue`, the number `F (L; Ω)`; `WRT.Lie.IsLevelValue.formula`, the
  surgery formula; and `WRT.Lie.IsLevelValue.IsModular`, the condition on the level for a group
  that is not simply connected.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)
  (L : AddSubgroup (I → ℤ))

/-- The value `s = exp (2 π i / (2 d D (k + h∨)))` of the variable `v ^ (1 / D)` at level `k`,
with `d` the lacing number, `D` the determinant of the Cartan matrix and `h∨` the dual Coxeter
number: its power `2 d D` is `exp (2 π i / (k + h∨))`. -/
noncomputable def IsLevelValue.param : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I /
    (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))

section Module

variable {N n : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
  (w₀ : List I)

open Classical in
/-- The Kirby colour at level `k`, as the function that gives the coefficient of each module: the
quantum dimension for a dominant weight in the lattice `L` of level at most `k`, and zero for the
other weights. -/
noncomputable def IsLevelValue.colour (μ : I → ℤ) : RatFunc ℂ :=
  if μ ∈ C.levelWeights k ∧ μ ∈ L then IsStrongKirbyLevel.quantumDim C ratParam ρ col μ else 0

/-- The number `F (L; Ω)`: the invariant of the closure of the braid word `w` with every
component coloured by the Kirby colour of level `k`, evaluated at `s`. -/
noncomputable def IsLevelValue.linkValue (w : List (Fin (n - 1) × Bool)) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
    (IsLinkValue.braidValue C ratParam ρ col c w fun _ => IsLevelValue.colour C k L ρ col)

/-- The surgery formula `F (L; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)` on the closure `L` of the
braid word `w`.  The unknots `U₊`, `U₋` with the framings `1`, `-1` are the closures of one
crossing on two strands, and `σ₊`, `σ₋` count the positive and the negative eigenvalues of the
linking matrix of `L`. -/
noncomputable def IsLevelValue.formula (w : List (Fin (n - 1) × Bool)) : ℂ :=
  IsLevelValue.linkValue C k L ρ col c w /
    (IsLevelValue.linkValue C k L ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
      IsLevelValue.linkValue C k L ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia)

open Classical in
/-- No label but `0` is transparent: for each nonzero weight `μ` in `L` of level at most `k` some
nonzero such weight `ν` gives the Hopf link with the colours `V_ν`, `V_μ` a value at `s` other
than the product `dim_q (V_ν) dim_q (V_μ)` of the unlink.  (The colour `V_0` always gives this
product.)  This is the modularity of the category of the group at the level
(`WRT.Lie.IsLevelValue.isModular_iff`). -/
def IsLevelValue.IsModular : Prop :=
  ∀ μ ∈ C.levelWeights k, μ ∈ L → μ ≠ 0 → ∃ ν ∈ C.levelWeights k, ν ∈ L ∧ ν ≠ 0 ∧
    RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
        (IsLinkValue.braidValue C ratParam ρ col c
          ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) fun j =>
            Pi.single (if j = ReshetikhinTuraev.Component.mk _ 0 then ν else μ) 1) ≠
      RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col ν) *
        RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col μ)

/-- The matrices `ρ` with colours `col` are a sum of highest weight modules that contains `V_λ`
for every weight `λ` of level at most `k`, and `w₀` is a reduced word of the longest element of
the Weyl group, along which the braiding is computed. -/
def IsLevelValue.IsModule : Prop :=
  IsLinkValue.IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
    C.levelWeights k ⊆ Set.range col

end Module

/-- The complex number `z` is the Witten-Reshetikhin-Turaev invariant `τ_r^G (M)` of the oriented
3-manifold `(M, o)` at the positive level `k`, `r = k + h∨`, for the connected compact Lie group `G`
with simple Lie algebra of Cartan datum `C` and lattice `L` of characters: the surgery formula in
the category of tilting modules of `G` at this level modulo negligible morphisms, which has to be
modular (`WRT.Lie.isLevelValue_iff_isStabilisedValue`).

This means: `(M, o)` is surgery on a framed closed braid `K`, and `z` is
`F (K; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)`, with `Ω = ∑ dim_q (V_λ) V_λ` over the dominant `λ`
in `L` with `⟨λ, θ^∨⟩ ≤ k`, `θ` the highest root, the coloured link invariant `F` of the quantum
group at `s = exp (2 π i / (2 d D r))`, and the numbers `σ₊`, `σ₋` of positive and negative
eigenvalues of the linking matrix of `K`.

See more: standard textbooks
See more: ohtsuki-problems-invariants p.99
Convention: a relation; `h∨` and `r` presuppose a simple Lie algebra, so a semisimple `G` is read as one with simple Lie algebra, given by its character lattice; independence of the presentation, modularity for simply connected `G` and the non-vanishing of `F (U±; Ω)` are theorems; `F` is the rational-function link invariant evaluated at `s`, which on these weights is that of the semisimplified tilting category; links are closed braids with blackboard framing. -/
def IsLevelValue (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  C.IsSimple ∧ 0 < k ∧ (∀ i, C.toWeight (Pi.single i 1) ∈ L) ∧
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsLevelValue.IsModule C k ρ col w₀ ∧
        (L = ⊤ ∨ IsLevelValue.IsModular C k L ρ col (braiding C ratParam ρ ρ w₀)) ∧
        Braid.IsClosureSurgery w M o ∧
        z = IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w

end Lie

end WRT
