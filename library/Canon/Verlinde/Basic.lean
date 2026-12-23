/-
The Verlinde ring of a simple Lie algebra at a level, and the Verlinde numbers.
-/
import Canon.Frobenius.Handle
import Canon.Frobenius.Semisimple
import Canon.QuantumGroup.WeylCharacter
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.LevelWeights
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Verlinde ring and the Verlinde numbers

Let `C` be the Cartan datum of a simple complex Lie algebra `g`, and let `k` be a natural
number, the level.  The Verlinde ring of `g` at level `k` is the ring of the classes `V_x` of
the representations of level `k`, one for each dominant weight `x` of level at most `k`, with
the fusion product; its complexification is a semisimple commutative Frobenius algebra, with
one projector `P_σ` for each such weight `σ`, whose trace is the square `S_{0σ}²` of an entry of
the modular `S`-matrix of Kac and Peterson.  This file builds the ring inside this algebra: the
class `V_x` is the function whose value at `σ` is the value of the character of the simple
`g`-module of highest weight `x` at the point `t_σ = exp (2 π i (σ + ρ) / (k + h^∨))` of the
maximal torus.  The Euler class of the algebra is `∑ σ, (S_{0σ})⁻² • P_σ`, and the genus `g`
Verlinde number is `∑ σ, (S_{0σ}) ^ (2 - 2 g)`.

## Main definitions

* `Verlinde.levelWeights C k`: the finite set of dominant integral weights of level at most `k`.
* `Verlinde.projectorTrace C k σ`: the real number `S_{0σ}²`.
* `Verlinde.ring C k`: the Verlinde ring, a subring of the semisimple commutative Frobenius
  algebra over `ℂ` with the projector traces `S_{0σ}²`.
* `Verlinde.number C k g`: the Verlinde number `N_g`, the trace of the `g`-th power of the
  Euler class.
-/

universe u

namespace Verlinde

open QuantumGroup

variable {I : Type u} [Fintype I] (C : CartanDatum I)

open Classical in
/-- The dominant integral weights of level at most `k`, as a finite set of weights in
fundamental weight coordinates: the dominant weights `x` with `⟨x, θ^∨⟩ ≤ k` for the highest
root `θ`, that is with `⟨x + ρ, θ^∨⟩ < k + h^∨`.  They label the simple objects of the fusion
category of `g` at level `k` and the idempotents of the Verlinde algebra.

See more: egno-tensor-categories p.252
See more: sawin-roots-of-unity p.18
Convention: the level `k` bounds `⟨x, θ^∨⟩`, which is the bound `⟨x + ρ, θ^∨⟩ < l` of the sources for `l = k + h^∨`, with `h^∨` the dual Coxeter number; a datum that is not of finite type and indecomposable has no such weights, and the value is the empty finite set; the set is finite for every datum, so the other default, for an infinite set, is never taken. -/
noncomputable def levelWeights (k : ℕ) : Finset (I → ℤ) :=
  if h : (C.levelWeights k).Finite then h.toFinset else ∅

/-- The trace `θ_σ = S_{0σ}²` of the idempotent of the Verlinde algebra at the weight `σ`: the
product over the positive roots `β` of `(2 sin (π (β, σ + ρ) / (k + h^∨)))²`, divided by
`(k + h^∨) ^ r * |P / Q^∨|`, where `r` is the rank and `|P / Q^∨| = det a * ∏ i, (θ, θ) / (α_i, α_i)`
is the index of the coroot lattice in the weight lattice.  These are the values at the projectors
of the trace, the linear form that gives the multiplicity of the vacuum in the class of every
representation: `FurtherNotions.FusionRing.apply_projector_eq_projectorTrace_iff`.  For `sl₂` and
`σ = n` the value is `(2 / (k + 2)) * sin ((n + 1) π / (k + 2)) ^ 2`.

See more: teleman-five-lectures-tft p.9
See more: teleman-five-lectures-tft p.3
Convention: for a datum without a highest root (decomposable, or not of finite type) the value is a default: an infinite product over positive roots is read as 1, a division by zero as 0; the form gives the highest root square length 2 for any symmetrizers; the constant is that of Kac and Peterson's S-matrix. -/
noncomputable def projectorTrace [DecidableEq I] (k : ℕ) (σ : I → ℤ) : ℝ :=
  (∏ᶠ β ∈ C.positiveRoots,
      (2 * Real.sin (Real.pi * (2 * (C.form β (σ + C.rho) : ℝ)) /
        ((C.rootNorm C.highestRoot : ℝ) * ((k : ℝ) + (C.dualCoxeterNumber : ℝ))))) ^ 2) /
    (((k : ℝ) + (C.dualCoxeterNumber : ℝ)) ^ Fintype.card I * (C.cartan.det : ℝ) *
      ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)))

/-- The value `e^μ (t_σ) = exp (2 π i (μ, σ + ρ) / (k + h^∨))` of the character `e^μ` of the
maximal torus at the point `t_σ = exp (2 π i (σ + ρ) / (k + h^∨))`, for weights `μ` and `σ` in
fundamental weight coordinates and the form `( , )` on the weights in which the highest root `θ`
has square length `2`: with `D` the determinant of the Cartan matrix, `(μ, ν)` is
`2 * scaledWeightForm μ ν / (D * rootNorm θ)`. -/
noncomputable def torusCharacter [DecidableEq I] (k : ℕ) (μ σ : I → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (2 * (C.scaledWeightForm μ (σ + C.rho) : ℂ)) /
    ((C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * ((k : ℂ) + (C.dualCoxeterNumber : ℂ))))

/-- The class `V_x` of the representation of level `k` and highest weight `x`, as a function on
the dominant weights of level at most `k`: its value at `σ` is the value
`χ_x (t_σ) = ∑ μ, m_x(μ) e^μ (t_σ)` at the point `t_σ` of the Weyl character `χ_x`, where
`m_x(μ)` is the coefficient of `e^μ` in `χ_x`. -/
noncomputable def simpleClass [DecidableEq I] (k : ℕ) (x : I → ℤ) :
    CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ) :=
  fun σ => (C.weylCharacter x).coeff.sum fun μ m => (m : ℂ) * torusCharacter C k μ σ

/-- The **Verlinde ring** of the Lie algebra of `C` at level `k`: the Grothendieck ring of the
representations of level `k` of the loop group with the fusion product, whose Frobenius trace is the
multiplicity of the vacuum (`Verlinde.exists_basis_ring_conformalBlocks`).  It is also the
Grothendieck ring of the fusion category of the quantum group at this level
(`Verlinde.exists_ringEquiv_grothendieckRing_fusion`), and for `sl₂` the ring with the truncated
Clebsch–Gordan rule (`SharedLemmasB.Sl2Verlinde.exists_basis_isSl2VerlindeRing`).

The ring is built from the characters.  It is generated by the classes `V_x` of the representations
of level `k`, for the dominant weights `x` of level at most `k`, inside the semisimple commutative
Frobenius algebra over `ℂ` with one projector `P_σ` for each such weight `σ`, of trace
`θ_σ = Verlinde.projectorTrace C k σ`.  The class `V_x` is the function `σ ↦ χ_x (t_σ)`, the Weyl
character of `x` at the point `t_σ = exp (2 π i (σ + ρ) / (k + h^∨))`; the product is that of
functions, the unit is the class `V_0` of the vacuum, and the Frobenius trace is the restriction of
the trace `f ↦ ∑ σ, θ_σ * f σ` of the algebra.

For `sl₂` the classes are the functions `V_n : σ ↦ sin ((n + 1) x_σ) / sin x_σ` with
`x_σ = (σ + 1) π / (k + 2)`, for `n = 0, …, k`: they form a basis of the ring over `ℤ`,
`V_1 V_n = V_{n - 1} + V_{n + 1}` with `V_{k + 1} = 0`, and the trace of `V_n` is `1` for `n = 0`
and `0` otherwise, the multiplicity of the vacuum.

The group is simple and simply connected, as in the source, so that a level is one number and
the datum is indecomposable.  A semisimple group `G = G_1 × ⋯ × G_r` has a level `(k_1, …, k_r)`,
one number for each factor, and is not entered as one decomposable datum: its Verlinde algebra
`Ver_{k_1} ⊗ ⋯ ⊗ Ver_{k_r}` is `Verlinde.productRing` of the family of the data of its factors,
which for one factor is this ring.  On a datum that is not of finite type and indecomposable, to
which the notion does not apply, there are no weights of any level and the ring is the zero ring.

See more: teleman-five-lectures-tft p.9
See more: egno-tensor-categories p.96
Convention: the ring is given by its characters: a class is the function σ ↦ χ(t_σ) on the level k weights, the fusion product is the product of functions, the trace that of the algebra of all complex functions, with projector traces S_{0σ}²; a datum not of finite indecomposable type gives the zero ring. -/
noncomputable def ring [DecidableEq I] (k : ℕ) :
    Subring (CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) :=
  Subring.closure (simpleClass C k '' ↑(levelWeights C k))

/-- The Verlinde number `N_g` of the Lie algebra of `C` at level `k`: the dimension of the space
of conformal blocks, the sections of the line bundle `O(k)` on the moduli of `G`-bundles over a
surface of genus `g` (`KTheory.ConjugationTwisting.conformalBlockDim_eq_number`).  By Verlinde's
formula it is the Frobenius trace of the `g`-th power of the Euler class (the handle element) of
the complexified Verlinde ring, the semisimple commutative Frobenius algebra with the projector
traces `θ_σ = Verlinde.projectorTrace C k σ`.  It is the value of the two-dimensional field theory
of this algebra on a closed surface of genus `g`, and it equals `∑ σ, θ_σ ^ (1 - g)` over the
dominant weights `σ` of level at most `k`.  For a Cartan datum that is not of finite type and
indecomposable there are no such weights, and the number is `0`.

See more: teleman-five-lectures-tft p.9
See more: teleman-five-lectures-tft p.3
Convention: defined by the field theory, as the trace `θ(α^g) = ∑ σ, θ_σ ^ (1 - g)` of the `g`-th power of the Euler class `α` of the Verlinde algebra, the right side of Verlinde's formula, which the source quotes as the dimension of the space of conformal blocks; it is 0 outside finite indecomposable type. -/
noncomputable def number [DecidableEq I] (k g : ℕ) : ℂ :=
  Coalgebra.counit (R := ℂ) (FrobeniusAlgebra.handleElement ℂ (CommFrobAlgCat.ofTraces
    fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) ^ g)

end Verlinde
