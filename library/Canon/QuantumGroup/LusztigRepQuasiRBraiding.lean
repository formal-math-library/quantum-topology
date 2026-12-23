/-
The braiding of two objects of `Rep_q(G)` made from the quasi-R-matrix and a bilinear form on the
weight lattice.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.QuantumGroup.LusztigRepQuasiR
import Canon.Lemmas.QuantumGroup.LusztigRep.BidegreeScale

/-!
# The braiding of `Rep_q(G)` by the quasi-R-matrix

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`, and let `V`, `W` be objects of `Rep_q(G)` (`QuantumGroup.LusztigRep`).  The braiding
needs two more things:

* a positive integer `N` and a symmetric bilinear form `(-, -)` on `Λ` with values in `(1/N)ℤ`
  such that `(α_i, μ) = d_i ⟨α_i^∨, μ⟩` for every simple root `α_i` and every weight `μ`, with a
  root `q^(1/N)` of `q` in `k`, so that `q^x = (q^(1/N))^(N x)` makes sense for `x` in `(1/N)ℤ`:
  these are the data `D : QuantumGroup.RibbonDatum G k q`;
* a reduced word `w` of the longest element of the Weyl group, along which the quasi-R-matrix
  `Θ` of `V ⊗ W` is written (`QuantumGroup.LusztigRep.quasiR`).

With them `R_(V,W) (v ⊗ w) = q^(-(μ, ν)) Θ (v ⊗ w)` for `v` of weight `μ` and `w` of weight `ν`,
and the braiding is the map `c : W ⊗ V → V ⊗ W` with `c ∘ τ = R_(V,W)`, where `τ` exchanges the
two factors.

## Main definitions

* `QuantumGroup.LusztigRep.quasiRMatrix D V W w`: the endomorphism `R_(V,W)` of `V ⊗ W`.
* `QuantumGroup.LusztigRep.quasiRBraiding D V W w`: the braiding `c : W ⊗ V → V ⊗ W`.
-/

universe u

open TensorProduct

noncomputable section

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The endomorphism `R_(V,W)` of `V ⊗ W`, for two objects `V`, `W` of `Rep_q(G)`, the data `D`
of a bilinear form on the weight lattice and a reduced word `w` of the longest element of the
Weyl group: the linear map with

`R_(V,W) (v ⊗ w) = q^(-(μ, ν)) Θ (v ⊗ w)`

for a vector `v` of `V` of weight `μ` and a vector `w` of `W` of weight `ν`, where `Θ` is the
quasi-R-matrix of `V ⊗ W` along the word (`quasiR`) and `q^(-(μ, ν))` is the inverse of
`D.bicharacter μ ν`.  The tensors of weight vectors span `V ⊗ W`, and the map is the composite
of `Θ` with the operator that multiplies `v ⊗ w` by `q^(-(μ, ν))` (`bidegreeScale`). -/
def quasiRMatrix (D : RibbonDatum G k q) (V W : LusztigRep G k q) (w : List I) :
    Module.End k (V.V ⊗[k] W.V) :=
  quasiR V W w ∘ₗ bidegreeScale V W fun μ ν => (((D.bicharacter μ ν)⁻¹ : kˣ) : k)

/-- The **braiding `c : W ⊗ V → V ⊗ W` of two objects `V`, `W` of `Rep_q(G)`** made from the
quasi-R-matrix, over a commutative ring `k` with a unit `q`.  It depends on

* the data `D`: an integer `N = D.denom`, not zero, a symmetric bilinear form `(-, -)` on the
  weight lattice `Λ` with values in `(1/N)ℤ`, carried by `D.form = N (-, -)`, such that
  `(α_i, μ) = d_i ⟨α_i^∨, μ⟩` for every simple root `α_i` and every weight `μ`, and a root
  `q^(1/N) = D.qRoot` of `q` in `k`, so that `q^((μ, ν))` is `D.bicharacter μ ν`;
* a reduced word `w` of the longest element of the Weyl group, which orders the positive
  roots and gives the divided powers `E_α^(n)`, `F_α^(n)` of their root vectors.

The quasi-R-matrix is the operator

`Θ = ∏_α ∑_n (-1)^n q^(-n(n-1) d_α / 2) {n}_α F_α^(n) ⊗ E_α^(n)`, `d_α = (α, α) / 2`,
`{n}_α = ∏_(a = 1)^n (q^(a d_α) - q^(-a d_α))`,

on `V ⊗ W`, the product taken in the order of the word (`quasiR`), and

`R_(V,W) (v ⊗ w) = q^(-(μ, ν)) Θ (v ⊗ w)`

for `v` in `V` of weight `μ` and `w` in `W` of weight `ν` (`quasiRMatrix`).  The braiding is
the linear map `c : W ⊗ V → V ⊗ W` with `c ∘ τ = R_(V,W)`, where `τ : V ⊗ W → W ⊗ V` exchanges
the two factors: `c (w ⊗ v) = q^(-(μ, ν)) Θ (v ⊗ w)`.

The formula is Lusztig's, for the tensor product through his coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`.  `tensorObj` takes the opposite coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`; read in `tensorObj`, `c` becomes `τ ∘ c ∘ τ`, from
`tensorObj V W` to `tensorObj W V`.

See more: ganev-jordan-safronov p.29
See more: ganev-jordan-safronov p.30
See more: ganev-jordan-safronov p.29
See more: ganev-jordan-safronov p.30
Convention: the braiding is given as a `k`-linear map, for all objects of `Rep_q(G)` and all lists `w`, where the source takes objects that are flat over the ring: the quasi-R-matrix is `quasiR`, which is `0` for a list that is not a reduced word of the longest element and reads a sum with infinitely many non-zero terms as `0`; the integer `N`, the form and the root of `q` are those of `RibbonDatum`, whose `parity` is not used, and `N` may be negative; the parameter `t` of the source is the unit `q`. -/
def quasiRBraiding (D : RibbonDatum G k q) (V W : LusztigRep G k q) (w : List I) :
    W.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] W.V :=
  quasiRMatrix D V W w ∘ₗ (TensorProduct.comm k W.V V.V).toLinearMap

end LusztigRep

end QuantumGroup

end
