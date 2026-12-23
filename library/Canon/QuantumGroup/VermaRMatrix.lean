/-
The quasi-R-matrix, the diagonal part, the R-matrix and the braiding on the tensor square of a
Verma module of a quantum group.
-/
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.VermaPBW
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The R-matrix on the tensor square of a Verma module

Let `C` be a Cartan datum with a longest reduced word `w` of length `t`, with roots `γ_r` and root
vectors `e_r`, `f_r` in the quantized enveloping algebra `U_q(𝔤)` of the root lattice datum, over
a field `k` in which `q` is not a root of unity.  Let `M(λ)` be the Verma module of highest
weight `λ`, with canonical generator `η`.  The vectors `f^n η`, for the ordered monomials `f^n`
in the `f_r`, form the PBW basis of `M(λ)`, and `f^n η` has the weight `λ - ∑ r, n r • γ_r`.

## Main definitions

* `QuantumGroup.VermaModuleB.quasiRMatrix hq hw x`: the quasi-R-matrix `Θ = Θ_t ⋯ Θ_1` on
  `M(λ) ⊗ M(λ)`, where `Θ_r = ∑_n c_n f_r^n ⊗ e_r^n`.
* `QuantumGroup.VermaModuleB.diagonalPart s hq hw x`: the diagonal part `D`, which multiplies
  `y ⊗ z` by `v^(-(|y|, |z|))` for vectors `y`, `z` of weights `|y|`, `|z|`.
* `QuantumGroup.VermaModuleB.rMatrix s hq hw x`: the R-matrix `R = Θ D`.
* `QuantumGroup.VermaModuleB.braiding s hq hw x`: the braiding `B = R σ`, with `σ` the flip.

The weight `λ` is given by its coordinates `x i = ⟨λ, α_i^∨⟩`.  In the last three, `s` is a root
of `q` of order the determinant `N` of the Cartan matrix, so that the powers `v^(-(μ, ν))` make
sense: the form `(μ, ν)` on weights is the invariant form of the datum, with
`(α_i, α_j) = d_i a_ij` and values in `N⁻¹ ℤ`, and `N (μ, ν)` is `CartanDatum.scaledWeightForm`.
When a symmetrizer is `1` it is `CartanDatum.weightForm`, for which the short roots have the
square length `2`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

/-- The coefficient `c_n = (-1)^n p^(-n(n-1)/2) (p - p⁻¹)^n / [n]_p!` of `f^n ⊗ e^n` in the
factor of the quasi-R-matrix attached to a root `γ`, at the parameter `p = v_γ`. -/
noncomputable def quasiRCoeff (p : kˣ) (n : ℕ) : k :=
  (-1) ^ n * ((p ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) : kˣ) : k) * ((p : k) - ((p⁻¹ : kˣ) : k)) ^ n /
    qFactorial p n

/-- The weight `λ - ∑ r, n r • γ_r` of the vector `f^n η` of the Verma module of highest weight
`λ`, in coordinates: `x` holds the coordinates of `λ`, and `γ_r` is the root of the word `w` at
position `r`. -/
noncomputable def pbwWeight (C : CartanDatum I) (w : List I) (x : I → ℤ)
    (n : Fin w.length → ℕ) : I → ℤ :=
  x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r)

section Quasi

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
  (x : I → ℤ)

/-- The PBW basis of the Verma module `M(λ)`, for a longest reduced word `w` and `q` not a root
of unity: the family of the vectors `f^n η`, where `f^n` is the ordered monomial
`Uq.negPBWMonomial k q C w n` in the negative root vectors of `w` and `η` is the canonical
generator. -/
noncomputable def pbwBasis :
    Module.Basis (Fin w.length → ℕ) k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :=
  Module.Basis.mk
    (v := fun n => Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x))
    (linearIndependent_negPBWMonomial_smul_vermaVac hq hw x)
    (span_negPBWMonomial_smul_vermaVac hq hw x).ge

/-- The factor `Θ_r = ∑_n c_n f_r^n ⊗ e_r^n` of the quasi-R-matrix on `M(λ) ⊗ M(λ)` attached to
the position `r` of a longest reduced word: the operator that sends the vector `y ⊗ z` of the
tensor basis of the PBW basis to the sum over `n` of `c_n • (f_r^n y ⊗ e_r^n z)`, where `c_n` is
`quasiRCoeff` at `v_γ = q^((γ, γ)/2)` for the root `γ = γ_r`.  The sum has finitely many non-zero
terms, the root vector `e_r` being locally nilpotent on `M(λ)`. -/
noncomputable def quasiRFactor (r : Fin w.length) :
    Module.End k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :=
  ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).constr k fun p =>
    ∑ᶠ n : ℕ, quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)) n •
      ((Uq.negRootVector k q C w r ^ n • pbwBasis hq hw x p.1) ⊗ₜ[k]
        (Uq.posRootVector k q C w r ^ n • pbwBasis hq hw x p.2))

/-- The quasi-R-matrix `Θ = Θ_t Θ_(t-1) ⋯ Θ_1` on the tensor square `M(λ) ⊗ M(λ)` of the Verma
module of highest weight `λ` of `U_q(𝔤)`, for a longest reduced word `w` of length `t` with roots
`γ_r` and root vectors `e_r`, `f_r`: the composite, the factor of the first letter acting first,
of the operators `Θ_r = ∑_n c_n f_r^n ⊗ e_r^n`, where
`c_n = (-1)^n v_γ^(-n(n-1)/2) (v_γ - v_γ⁻¹)^n / [n]_γ!` for `γ = γ_r` and `v_γ = q^((γ, γ)/2)`.

See more: garoufalidis-le-q-holonomic p.29
See more: garoufalidis-le-q-holonomic p.30
See more: garoufalidis-le-q-holonomic p.30
Convention: `λ = ∑ x i • ϖ_i`; any field `k` and any `q` that is not a root of unity stand for `ℚ(v)` and `v`; positions are counted from `0`; `(γ, γ)` is `CartanDatum.rootNorm`, with `(α_i, α_i) = 2 d_i`; every sum over `n` has finitely many non-zero terms, so no default value enters. -/
noncomputable def quasiRMatrix :
    Module.End k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :=
  (List.ofFn fun r => quasiRFactor hq hw x r).reverse.prod

end Quasi

section Diagonal

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The diagonal part `D` of the quantum R-matrix on the tensor square `M(λ) ⊗ M(λ)` of the Verma
module of highest weight `λ`: the operator with `D (y ⊗ z) = v^(-(|y|, |z|)) y ⊗ z` for vectors
`y`, `z` of weights `|y|`, `|z|`, where `(·, ·)` is the invariant form of the Cartan datum on
weights, with `(α_i, α_j) = d_i a_ij`, the form on which the quantum group of the datum is built.
For a simple Lie algebra given with a symmetrizer `1`, as in the source, this is the form for
which the short roots have the square length `2`.  The operator multiplies the vector
`f^n η ⊗ f^m η` of the tensor basis of the PBW basis, whose factors have the weights
`μ = λ - ∑ r, n r • γ_r` and `ν = λ - ∑ r, m r • γ_r`, by `s ^ (-N (μ, ν))`; here the quantum
group is taken at `q = s ^ N`, with `N` the determinant of the Cartan matrix, and the integer
`N (μ, ν)` is `C.scaledWeightForm μ ν`.

See more: garoufalidis-le-q-holonomic p.30
See more: garoufalidis-le-q-holonomic p.30
Convention: a weight is its coordinates in the fundamental weights; `s` is the source's `v^(1/d)`, `q = s ^ C.index`; the form has `(α_i, α_j) = C.d i * a_ij`, the source's (short roots of square length 2) when a symmetrizer `C.d i` is `1`, and the same formula for every datum; any field `k`. -/
noncomputable def diagonalPart :
    Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :=
  ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).constr k fun p =>
    ((s ^ (-C.scaledWeightForm (pbwWeight C w x p.1) (pbwWeight C w x p.2)) : kˣ) : k) •
      (pbwBasis hq hw x p.1 ⊗ₜ[k] pbwBasis hq hw x p.2)

/-- The quantum R-matrix `R = Θ D` on the tensor square `M(λ) ⊗ M(λ)` of the Verma module of
highest weight `λ`: the composite of the diagonal part `D`, which acts first, and of the
quasi-R-matrix `Θ`.  Both factors are formed with the invariant form of the Cartan datum, the
one with `(α_i, α_j) = d_i a_ij`: `Θ` through `v_γ = q^((γ, γ)/2)`, and `D` through
`v^(-(μ, ν))`.

See more: garoufalidis-le-q-holonomic p.30
See more: garoufalidis-le-q-holonomic p.30
Convention: `s` is the source's `v^(1/N)` with `N = C.index` the determinant of the Cartan matrix: the quantum group is at `q = s ^ C.index`; any field `k` with `q` not a root of unity stands for `ℚ(v^(1/N))`; `Θ` and `D` are `quasiRMatrix` and `diagonalPart`, with their conventions. -/
noncomputable def rMatrix :
    Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :=
  quasiRMatrix hq hw x * diagonalPart s hq hw x

/-- The braiding `B = R ∘ σ` on the tensor square `M(λ) ⊗ M(λ)` of the Verma module of highest
weight `λ`: the composite of the flip `σ (y ⊗ z) = z ⊗ y`, which acts first, and of the quantum
R-matrix `R = Θ D`.

See more: garoufalidis-le-q-holonomic p.30
See more: garoufalidis-le-q-holonomic p.30
Convention: the quantum group is at `q = s ^ C.index`, with `s` a root of the source's `v` of order the determinant of the Cartan matrix, by which the powers `v^(-(μ, ν))` in `D` are formed; any field `k` with `q` not a root of unity is allowed; `R` is `rMatrix`, with its conventions. -/
noncomputable def braiding :
    Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) :=
  rMatrix s hq hw x *
    (TensorProduct.comm k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))).toLinearMap

end Diagonal

end VermaModuleB

end QuantumGroup
