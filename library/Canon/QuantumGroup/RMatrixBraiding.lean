import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Map
import Canon.Hopf.Representation
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm

/-!
# The braiding of modules of a quantum group given by the universal R-matrix

Let `C` be a Cartan datum on a finite index set, `k` a field and `s` a unit of `k`, thought of as
`q ^ (1 / D)`, where `D` is the determinant of the Cartan matrix. The quantum group is the Hopf
algebra `Uq k (s ^ D) (RootDatum.rootLattice C)`, with parameter `q = s ^ D`; it acts on the
tensor product of two modules through its coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`.

The universal R-matrix is `R = R₀ Θ`, where `R₀` multiplies `v ⊗ w` by `q ^ (x, y)` for `v` of
weight `x` and `w` of weight `y`, and `Θ = 1 ⊗ 1 + ⋯` is a sum of terms with products of the
`E_i` in the first factor and products of the `F_i` in the second. The terms in which only one
index `i` occurs are those of the R-matrix of quantum `sl₂` at `q_i = q ^ (d i)`,
`∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n`. The braiding of two
modules is `v ⊗ w ↦ flip (R (v ⊗ w))`.

## Main definitions

* `QuantumGroup.IsRMatrixBraiding C s c`: the linear map `c : V ⊗ W → W ⊗ V` is the braiding
  given by the universal R-matrix.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- The action of the quantum group `U_q(𝔤)` on a module `V` over it, as a representation: the
element `a` of `U_q(𝔤)` acts as the linear map `v ↦ a • v`. -/
def IsRMatrixBraiding.action {I Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
    {C : CartanDatum I} (R : LatticeDatum C Λ) (V : Type*) [AddCommGroup V] [Module k V]
    [Module (Uq k q R) V] [IsScalarTower k (Uq k q R) V] : Uq k q R →ₐ[k] Module.End k V where
  toFun a :=
    { toFun := fun v => a • v
      map_add' := smul_add a
      map_smul' := fun r v => smul_comm a r v }
  map_one' := LinearMap.ext fun v => one_smul (Uq k q R) v
  map_mul' a b := LinearMap.ext fun v => mul_smul a b v
  map_zero' := LinearMap.ext fun v => zero_smul (Uq k q R) v
  map_add' a b := LinearMap.ext fun v => add_smul a b v
  commutes' r := LinearMap.ext fun v => algebraMap_smul (Uq k q R) r v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)
variable {k : Type*} [Field k] (s : kˣ)

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- The linear map `c : V ⊗ W → W ⊗ V` is the braiding of the modules `V` and `W` of the quantum
group `U_q(𝔤)`, `q = s ^ D`, given by the universal R-matrix `R = R₀ Θ`: the map
`v ⊗ w ↦ flip (R (v ⊗ w))`. The Cartan matrix is nonsingular, `D ≠ 0`, as for every Cartan datum
of finite type, and `s` is not a root of unity, so that `q` is not a root of unity; `V` is
generated over the quantum group by weight vectors killed by every `E_i`, and `W` is the sum of
its weight spaces, as for the modules of finite dimension and type 1. Then:

* `c` is a homomorphism of representations of the Hopf algebra `U_q(𝔤)`, from the tensor product
  of `V` and `W` to that of `W` and `V`: it commutes with the action of every element of
  `U_q(𝔤)`, which acts on a tensor product of two modules through the coproduct;
* `c` sends `v ⊗ w` to `q ^ (x, y) • w ⊗ v` whenever `v` is a vector of weight `x` killed by every
  `E_i` and `w` is a vector of weight `y`: the factor `R₀` multiplies `v ⊗ w` by `q ^ (x, y)`, and
  of `Θ` only the term `1 ⊗ 1` contributes;
* for an index `i`, a vector `v` of weight `x` such that every `E_j` with `j ≠ i` kills all the
  vectors `E_i ^ n v`, and a vector `w` of weight `y`, only the terms of `Θ` with the index `i`
  alone contribute, and `c` sends `v ⊗ w` to the flip of the sum over `n` of
  `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (x + n α_i, y - n α_i)` times
  `E_i ^ n v ⊗ F_i ^ n w`, where `q_i = q ^ (d i)`; the sum is over `n < N` for any `N` with
  `E_i ^ N v = 0`.

Here `(x, y)` is the invariant form on weights with `(α_i, α_i) = 2 d i`, and `q ^ (x, y)` stands
for `s ^ (D (x, y))`; the simple root `α_i` has the coordinates `j ↦ a j i`.

For quantum `sl₂` the last property gives `c` on all tensors of weight vectors: it is the flip
composed with `R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`, where `R₀`
multiplies the tensor of vectors of weights `i` and `j` by `q ^ (i j / 2) = s ^ (i j)`. In
general the first two properties determine `c`: a homomorphism on `V ⊗ W` is determined by its
values on the tensors `v ⊗ w` with `v` among generators of `V`. The normalisation is
`R ≡ 1 + ħ r` modulo `ħ ^ 2` with `r + r₂₁ = t`, for `q = exp (ħ / 2)`.

See more: egno-tensor-categories p.217
See more: egno-tensor-categories p.286
Convention: coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` of Etingof et al. (for the opposite one the two vectors change roles); the braiding is given by properties that determine it, with the `sl₂` series along each simple root; the same for every nonsingular Cartan datum, no map for a singular one. -/
def IsRMatrixBraiding (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) : Prop :=
  let q : kˣ := s ^ C.index
  let L := RootDatum.rootLattice C
  C.index ≠ 0 ∧ (∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) ∧
    Submodule.span (Uq k q L)
        {v : V | (∃ x : ι → ℤ, v ∈ weightSpace q L V (C.weight x)) ∧
          ∀ i, Uq.E k q L i • v = 0} = ⊤ ∧
      (⨆ y : ι → ℤ, weightSpace q L W (C.weight y)) = ⊤ ∧
        (∀ a : Uq k q L,
            c ∘ₗ Hopf.tensorRep (IsRMatrixBraiding.action k q L V)
                (IsRMatrixBraiding.action k q L W) a =
              Hopf.tensorRep (IsRMatrixBraiding.action k q L W)
                (IsRMatrixBraiding.action k q L V) a ∘ₗ c) ∧
          (∀ (x y : ι → ℤ) (v : V) (w : W),
              v ∈ weightSpace q L V (C.weight x) → (∀ i, Uq.E k q L i • v = 0) →
                w ∈ weightSpace q L W (C.weight y) →
                  c (v ⊗ₜ[k] w) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • w ⊗ₜ[k] v) ∧
            ∀ (i : ι) (x y : ι → ℤ) (v : V) (w : W) (N : ℕ),
              v ∈ weightSpace q L V (C.weight x) →
                (∀ j, j ≠ i → ∀ n : ℕ, Uq.E k q L j • Uq.E k q L i ^ n • v = 0) →
                  Uq.E k q L i ^ N • v = 0 → w ∈ weightSpace q L W (C.weight y) →
                    c (v ⊗ₜ[k] w) = TensorProduct.comm k V W (∑ n ∈ Finset.range N,
                      (((q ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) *
                          (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)) ^ n /
                          qFactorial (q ^ C.d i) n *
                        ((s ^ C.scaledWeightForm (x + (n : ℤ) • fun j => C.cartan j i)
                          (y - (n : ℤ) • fun j => C.cartan j i) : kˣ) : k)) •
                        (Uq.E k q L i ^ n • v) ⊗ₜ[k]
                          (Uq.F k q L i ^ n • w))

end QuantumGroup
