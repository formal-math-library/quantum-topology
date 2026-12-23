import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace RandomMatrix

/-- The Taylor coefficients of `p/q` at `x₀`: `p(x₀+u)/q(x₀+u) = Σ_j ratTaylorCoeff p q x₀ j u^j`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def ratTaylorCoeff (p q : Polynomial ℂ) (x₀ : ℂ) (j : ℕ) : ℂ :=
  PowerSeries.coeff j
    (((Polynomial.taylor x₀ p : Polynomial ℂ) : PowerSeries ℂ) *
      ((Polynomial.taylor x₀ q : Polynomial ℂ) : PowerSeries ℂ)⁻¹)

/-- The Laplacian `Σ_{u,v} G_{uv} ∂_u ∂_v` of a propagator `G`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def laplacian {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) : Module.End ℂ (MvPolynomial σ ℂ) :=
  ∑ u, ∑ v, G u v • (MvPolynomial.pderiv u).toLinearMap ∘ₗ (MvPolynomial.pderiv v).toLinearMap

/-- The Wick moment `(2^k k!)⁻¹ Δ_G^k p |₀`: the normalised Gaussian integral with covariance `G`
of the degree-`2k` part of `p`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def wickMoment {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (k : ℕ) (p : MvPolynomial σ ℂ) : ℂ :=
  ((2 : ℂ) ^ k * k.factorial)⁻¹ * MvPolynomial.constantCoeff ((laplacian G ^ k) p)

/-- `Σ_{k ≤ K} w_k A^k`, the degree-`≤ K` part of the matrix power series `Σ_k w_k A^k`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def matPowerSum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
    (w : ℕ → ℂ) (K : ℕ) (A : Matrix ι ι R) : Matrix ι ι R :=
  ∑ k ∈ range (K + 1), w k • A ^ k

/-- The coefficients of `(f(y) - f(x₀ + b))/(y - x₀ - b) = Σ_k c_k b^k` for `f = p/q`. The divided
difference is regular at `y = x₀`, where `c_k` is the Taylor coefficient `t_{k+1}` of `f` at `x₀`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def divDiffCoeff (p q : Polynomial ℂ) (x₀ y : ℂ) (k : ℕ) : ℂ :=
  if y = x₀ then ratTaylorCoeff p q x₀ (k + 1) else
    (p.eval y / q.eval y - ∑ j ∈ range (k + 1), ratTaylorCoeff p q x₀ j * (y - x₀) ^ j) /
      (y - x₀) ^ (k + 1)

/-- The formal two-matrix model: potentials `V₁' = numer₁/denom₁`, `V₂' = numer₂/denom₂`, the saddle
points `(X_i, Y_i)` it expands around, and the filling `n = Σ n_i`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
structure TwoMatrixModel where
  /-- Numerator of `V₁'`. -/ numer₁ : Polynomial ℂ
  /-- Denominator `D₁` of `V₁'`. -/ denom₁ : Polynomial ℂ
  /-- Numerator of `V₂'`. -/ numer₂ : Polynomial ℂ
  /-- Denominator `D₂` of `V₂'`. -/ denom₂ : Polynomial ℂ
  /-- `V₁'` is in lowest terms. -/ coprime₁ : IsCoprime numer₁ denom₁
  /-- `V₂'` is in lowest terms. -/ coprime₂ : IsCoprime numer₂ denom₂
  /-- Number of saddle points used. -/ d : ℕ
  /-- The points `X_i`. -/ saddleX : Fin d → ℂ
  /-- The points `Y_i`. -/ saddleY : Fin d → ℂ
  /-- The saddle points are distinct. -/
  saddle_injective : Function.Injective fun i => (saddleX i, saddleY i)
  /-- `D₁(X_i) ≠ 0`. -/ denom₁_ne : ∀ i, denom₁.eval (saddleX i) ≠ 0
  /-- `D₂(Y_i) ≠ 0`. -/ denom₂_ne : ∀ i, denom₂.eval (saddleY i) ≠ 0
  /-- `V₁'(X_i) = Y_i`. -/
  saddle₁ : ∀ i, numer₁.eval (saddleX i) / denom₁.eval (saddleX i) = saddleY i
  /-- `V₂'(Y_i) = X_i`. -/
  saddle₂ : ∀ i, numer₂.eval (saddleY i) / denom₂.eval (saddleY i) = saddleX i
  /-- `V₁''(X_i) V₂''(Y_i) ≠ 1`. -/ nondegenerate : ∀ i,
    ratTaylorCoeff numer₁ denom₁ (saddleX i) 1 * ratTaylorCoeff numer₂ denom₂ (saddleY i) 1 ≠ 1
  /-- The filling fractions `n_i`. -/ filling : Fin d → ℕ

namespace TwoMatrixModel

variable (m : TwoMatrixModel)

/-- The entry variables: block `i`, matrix (`false`: `M_i - X_i`, `true`: `M̃_i - Y_i`), row and
column.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
abbrev Var : Type := Σ i : Fin m.d, Bool × Fin (m.filling i) × Fin (m.filling i)

/-- The total size `n = Σ_i n_i`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def size : ℕ := ∑ i, m.filling i

/-- `V₁''(X_i)` (for `s = false`) or `V₂''(Y_i)` (for `s = true`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def hess (s : Bool) (i : Fin m.d) : ℂ :=
  if s then ratTaylorCoeff m.numer₂ m.denom₂ (m.saddleY i) 1
  else ratTaylorCoeff m.numer₁ m.denom₁ (m.saddleX i) 1

/-- The propagator at `T = 1`: `⟨A_ab A_cd⟩ = V₂''/(n(V₁''V₂''-1)) δ_ad δ_bc`, `⟨B B⟩` with `V₁''`,
`⟨A B⟩` with `1`, within one block.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def propagator (u v : m.Var) : ℂ :=
  if u.1 = v.1 ∧ (u.2.2.1 : ℕ) = v.2.2.2 ∧ (u.2.2.2 : ℕ) = v.2.2.1 then
    ((m.size : ℂ) * (m.hess false u.1 * m.hess true u.1 - 1))⁻¹ *
      if u.2.1 = v.2.1 then m.hess (!u.2.1) u.1 else 1
  else 0

/-- The matrix of entry variables of `M_i - X_i` (`s = false`) or `M̃_i - Y_i` (`s = true`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def entryMatrix (s : Bool) (i : Fin m.d) :
    Matrix (Fin (m.filling i)) (Fin (m.filling i)) (MvPolynomial m.Var ℂ) :=
  Matrix.of fun a b => MvPolynomial.X ⟨i, s, a, b⟩

/-- `Π_{i>j} det(M_i ⊗ 1 - 1 ⊗ M_j) det(M̃_i ⊗ 1 - 1 ⊗ M̃_j)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def vandermonde : MvPolynomial m.Var ℂ :=
  ∏ i, ∏ j, if j < i then
    ((m.saddleX i • 1 + m.entryMatrix false i) ⊗ₖ 1 -
      1 ⊗ₖ (m.saddleX j • 1 + m.entryMatrix false j)).det *
    ((m.saddleY i • 1 + m.entryMatrix true i) ⊗ₖ 1 -
      1 ⊗ₖ (m.saddleY j • 1 + m.entryMatrix true j)).det
  else 1

/-- The Taylor coefficients of `δV_{1,i}` (`s = false`) or `δV_{2,i}`: `V^{(k)}/k!` for `k ≥ 3`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def deltaVCoeff (s : Bool) (i : Fin m.d) (k : ℕ) : ℂ :=
  if 3 ≤ k then (if s then ratTaylorCoeff m.numer₂ m.denom₂ (m.saddleY i) (k - 1)
    else ratTaylorCoeff m.numer₁ m.denom₁ (m.saddleX i) (k - 1)) / k else 0

/-- `Σ_i Tr δV_{1,i}(M_i) + Tr δV_{2,i}(M̃_i)` to degree `K`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def deltaV (K : ℕ) : MvPolynomial m.Var ℂ :=
  ∑ i, ((matPowerSum (m.deltaVCoeff false i) K (m.entryMatrix false i)).trace +
    (matPowerSum (m.deltaVCoeff true i) K (m.entryMatrix true i)).trace)

/-- `A_{k,l}` for an observable given by its truncations `obs K` (exact in degrees `≤ K`):
`(-n)^l / l!` times the Wick moment of the degree-`2(k+l)` part of `Π det · (Σ Tr δV)^l · obs`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def integralCoeff (obs : ℕ → MvPolynomial m.Var ℂ) (k l : ℕ) : ℂ :=
  (-(m.size : ℂ)) ^ l / l.factorial * wickMoment m.propagator (k + l)
    (m.vandermonde * m.deltaV (2 * (k + l)) ^ l * obs (2 * (k + l)))

/-- The formal integral `Σ_k T^k Σ_{l ≤ 2k} A_{k,l}` of an observable.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def formalIntegral (obs : ℕ → MvPolynomial m.Var ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ l ∈ range (2 * k + 1), m.integralCoeff obs k l

/-- The partition function `Z_2MM = Σ_k T^k Σ_{j ≤ 2k} A_{k,j}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Def. 10.2.
Catalogue: qt-def-two-matrix-model. -/
def partitionFunction : PowerSeries ℂ := m.formalIntegral fun _ => 1

end TwoMatrixModel

/-- The formal `-ln Z = -ln Z₀ + Σ_{j ≥ 1} (-1)^j (Z/Z₀ - 1)^j / j` (principal `ln Z₀`).
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-21).
Catalogue: qt-def-formal-free-energy-of-the-two-matrix-model. -/
def formalNegLog (Z : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if k = 0 then -Complex.log (PowerSeries.constantCoeff Z) else
    ∑ j ∈ Icc 1 k, (-1) ^ j / (j : ℂ) *
      PowerSeries.coeff k ((PowerSeries.C (PowerSeries.constantCoeff Z)⁻¹ * Z - 1) ^ j)

namespace TwoMatrixModel

variable (m : TwoMatrixModel)

/-- The formal free energy `F_2MM = -ln Z_2MM = Σ_k T^k B_k`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-21).
Catalogue: qt-def-formal-free-energy-of-the-two-matrix-model. -/
def freeEnergy : PowerSeries ℂ := formalNegLog m.partitionFunction

/-- The formal expectation `⟨obs⟩ = (formal integral of obs) / Z_2MM`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def expectation (obs : ℕ → MvPolynomial m.Var ℂ) : PowerSeries ℂ :=
  m.formalIntegral obs * m.partitionFunction⁻¹

/-- Block `i` of `1/(x - M₁)` to degree `K`: `Σ_{k ≤ K} (M_i - X_i)^k / (x - X_i)^{k+1}`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def resolventBlock (x : ℂ) (i : Fin m.d) (K : ℕ) :=
  matPowerSum (fun k => ((x - m.saddleX i) ^ (k + 1))⁻¹) K (m.entryMatrix false i)

/-- `y(x) = V₁'(x) - (T/n) ⟨Tr 1/(x - M₁)⟩`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def resolventY (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (m.numer₁.eval x / m.denom₁.eval x) -
    PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ *
      m.expectation fun K => ∑ i, (m.resolventBlock x i K).trace

end TwoMatrixModel

end RandomMatrix

namespace ComplementaryLemmas.TwoMatrixModel

open RandomMatrix

/-- The divided difference of a function at the distinct points `z i`, where `z i` is taken
`k i + 1` times: the sum over `i` of the residues at `z i` of `f(u) / Π_j (u - z j)^(k j + 1)`. The
function is given by its Taylor coefficients `f i` at `z i`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def dividedDifference {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (f : ι → ℕ → ℂ)
    (k : ι → ℕ) : ℂ :=
  ∑ i, PowerSeries.coeff (k i) (PowerSeries.mk (f i) *
    ∏ j ∈ univ.erase i, (PowerSeries.C (z i - z j) + PowerSeries.X)⁻¹ ^ (k j + 1))

variable (m : RandomMatrix.TwoMatrixModel)

/-- The part of `Tr f(M₁) g(M₂)` that links the blocks of a set `S`, to degree `K`: the sum over
`k` and `l` of `f[S,k] g[S,l] Π_{i ∈ S} Tr A_i^{k_i} B_i^{l_i}`, with `A_i = M_i - X_i` and
`B_i = M̃_i - Y_i`. Here `f[S,k]` is the divided difference of `f` at the points `X_i`, `i ∈ S`,
where `X_i` is taken `k_i + 1` times, and `g[S,l]` is that of `g` at the points `Y_i`. The functions
are given by their Taylor coefficients `f i` at `X_i` and `g i` at `Y_i`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def mixedTrace (f g : Fin m.d → ℕ → ℂ) (S : Finset (Fin m.d)) (K : ℕ) : MvPolynomial m.Var ℂ :=
  ∑ k : S → Fin (K + 1), ∑ l : S → Fin (K + 1),
    (dividedDifference (fun i : S => m.saddleX i) (fun i => f i) (fun i => k i) *
      dividedDifference (fun i : S => m.saddleY i) (fun i => g i) (fun i => l i)) •
      ∏ i : S, (m.entryMatrix false i ^ (k i : ℕ) * m.entryMatrix true i ^ (l i : ℕ)).trace

/-- The formal expectation `⟨Tr f(M₁) g(M₂) · obs⟩` for an observable `obs` of the blocks. The
matrices `M₁` and `M₂` are not block diagonal in the same basis: the integral over the blocks is
what remains of the integral over `M₁` and `M₂` once the unitary matrix between their bases is
integrated out. The average of `Tr f(M₁) g(M₂)` over this unitary matrix is the sum of
`(-T/n)^(|S| - 1) mixedTrace f g S` over the nonempty sets `S` of blocks. With a single block it is
the plain trace; for `f(M₁) = 1/(x - M₁)` and `g(M₂) = 1/(y - M₂)` it is
`(n/T) (1 - Π_i (1 - (T/n) Tr 1/(x - M_i) 1/(y - M̃_i)))`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def mixedExpectation (f g : Fin m.d → ℕ → ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) : PowerSeries ℂ :=
  ∑ S : Finset (Fin m.d) with S.Nonempty,
    (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹)) ^ (S.card - 1) *
      m.expectation fun K => mixedTrace m f g S K * obs K

/-- `⟨Tr[(1/(x - M₁)) (V₂'(y) - V₂'(M₂))/(y - M₂)] · obs⟩`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def mixedResolvent (x y : ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) : PowerSeries ℂ :=
  mixedExpectation m (fun i k => ((x - m.saddleX i) ^ (k + 1))⁻¹)
    (fun i => divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y) obs

end ComplementaryLemmas.TwoMatrixModel

namespace RandomMatrix

namespace TwoMatrixModel

open ComplementaryLemmas.TwoMatrixModel

variable (m : TwoMatrixModel)

/-- `U(x,y) = x - V₂'(y) + (T/n) ⟨Tr (1/(x - M₁)) (V₂'(y) - V₂'(M₂))/(y - M₂)⟩`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def resolventU (x y : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (x - m.numer₂.eval y / m.denom₂.eval y) +
    PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ * mixedResolvent m x y fun _ => 1

/-- `U(x,y;x') = ⟨Tr[(1/(x - M₁)) (V₂'(y) - V₂'(M₂))/(y - M₂)] Tr 1/(x' - M₁)⟩_c`, the connected
expectation `⟨P Q⟩ - ⟨P⟩⟨Q⟩` of `P = Tr[(1/(x - M₁)) (V₂'(y) - V₂'(M₂))/(y - M₂)]` and
`Q = Tr 1/(x' - M₁)`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eq. (10-24).
Catalogue: qt-def-resolvent-matrix-model. -/
def resolventUTwo (x y x' : ℂ) : PowerSeries ℂ :=
  mixedResolvent m x y (fun K => ∑ i, (m.resolventBlock x' i K).trace) -
    mixedResolvent m x y (fun _ => 1) * m.expectation fun K => ∑ i, (m.resolventBlock x' i K).trace

/-- `E(x,y) = (y - V₁'(x))(x - V₂'(y)) + T`
`- (T/n) ⟨Tr (V₁'(x) - V₁'(M₁))/(x - M₁) (V₂'(y) - V₂'(M₂))/(y - M₂)⟩`, a power series in `T`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Eqs. (10-24),
(10-25).
Catalogue: qt-def-resolvent-matrix-model. -/
def loopPolynomial (x y : ℂ) : PowerSeries ℂ :=
  PowerSeries.C ((y - m.numer₁.eval x / m.denom₁.eval x) *
      (x - m.numer₂.eval y / m.denom₂.eval y)) - PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹ *
    mixedExpectation m (fun i => divDiffCoeff m.numer₁ m.denom₁ (m.saddleX i) x)
      (fun i => divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y) (fun _ => 1) + PowerSeries.X

end TwoMatrixModel

end RandomMatrix

namespace MvPolynomial

/-- `M_λ(z) = Σ_{i_1, …, i_ℓ pairwise distinct} z_{i_1}^{λ_1} ⋯ z_{i_ℓ}^{λ_ℓ}` for the parts `λ`.
The source (p. 62) defines `M_λ` as a sum of such monomials over indices subject to a chain of
inequalities.
The printed condition is the chain `i_1 ≠ i_2 ≠ … ≠ i_{k−3}`. It is read here as: the indices are
pairwise distinct (the sum is over injective `f`); read to the letter, a chain asks only that
consecutive indices differ. The number of indices is the number `ℓ` of parts given.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Remark 10.1,
Eq. (10-103).
Catalogue: qt-not-monomial-symmetric-polynomial. -/
def augmentedMsymm (σ R : Type*) [CommSemiring R] [Fintype σ] [DecidableEq σ] {ℓ : ℕ}
    (l : Fin ℓ → ℕ) : MvPolynomial σ R :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin ℓ → σ => Function.Injective f), ∏ j, X (f j) ^ l j

/-- `n_i(λ) = #{j | λ_j = i}`, the number of parts of `λ` equal to `i`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Remark 10.1,
Eq. (10-103).
Catalogue: qt-not-monomial-symmetric-polynomial. -/
def partMultiplicity {ℓ : ℕ} (l : Fin ℓ → ℕ) (i : ℕ) : ℕ := (Finset.univ.filter (l · = i)).card

end MvPolynomial
