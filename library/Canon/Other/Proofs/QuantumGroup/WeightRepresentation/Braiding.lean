import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# R-matrix braidings of weight representations

The braiding given by the universal R-matrix is the flip after `R₀ Θ`, where `R₀` is `q ^ (μ, ν)` on
vectors of weights `μ`, `ν` and the quasi-R-matrix `Θ` is a series of tensors of monomials in the
`E i` and in the `F i` of equal degree, with constant term `1`. One series serves all pairs of
weight representations, and the flips after it make them a braided category: they are natural
isomorphisms and satisfy the hexagons.

## Main definitions

* `Canon.WeightRepresentation.IsSeriesMap`: a morphism is given by a series of monomials.
* `Canon.WeightRepresentation.IsStandardSeries`: a series has the properties of the standard one.
* `Canon.WeightRepresentation.IsRMatrixBraiding`: a morphism is the braiding of the R-matrix.
-/

open scoped TensorProduct
open CategoryTheory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}

/-- The operator `E_{i₁} ⋯ E_{iₖ}` of the word `i₁ ⋯ iₖ`. -/
def monomialE (V : WeightRepresentation R q) (a : List I) : Module.End S V.space :=
  (a.map V.E).prod

/-- The operator `F_{i₁} ⋯ F_{iₖ}` of the word `i₁ ⋯ iₖ`. -/
def monomialF (V : WeightRepresentation R q) (a : List I) : Module.End S V.space :=
  (a.map V.F).prod

/-- `c` is the flip after `R₀ ∑ θ a b • (E_a ⊗ F_b)`, `R₀` given by `κ`: on weights `μ`, `ν` it
sends `v ⊗ w` to the finite sum over the words `a` with `E_a v ≠ 0` and the words `b` of
`θ a b κ (μ + |a|, ν - |a|) • (F_b w ⊗ E_a v)`. -/
def IsSeriesMap (κ : X → X → Sˣ) (θ : List I → List I →₀ S) {V W : WeightRepresentation R q}
    (c : tensor V W ⟶ tensor W V) : Prop :=
  ∀ μ ν, ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν, ∃ s : Finset (List I),
    (∀ a ∉ s, V.monomialE a v = 0) ∧
    c.toLinearMap (v ⊗ₜ[S] w) = ∑ a ∈ s, (θ a).sum fun b r =>
      (r * (κ (μ + (a.map R.root).sum) (ν - (a.map R.root).sum) : S)) •
        (W.monomialF b w ⊗ₜ[S] V.monomialE a v)

variable (R q) in
/-- `θ` is the series of a standard universal R-matrix with Cartan part `κ`: `θ a b` is zero unless
the words `a`, `b` have equal degree, the constant term is `1`, the flips after `R₀ Θ` give a
braided structure to the monoidal category of weight representations, and the coefficient `a_n` of
`E_i ^ n ⊗ F_i ^ n` has `[n]_i ! a_n = q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n` whenever `E_i ^ n`
is not zero on some weight representation. -/
def IsStandardSeries (κ : X → X → Sˣ) (θ : List I → List I →₀ S) : Prop :=
  θ [] = Finsupp.single [] 1 ∧ (∀ a, ∀ b ∈ (θ a).support, a.Perm b) ∧
    (∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ U U', IsSeriesMap κ θ (b.braiding U U').hom) ∧
    ∀ i n, (∃ U : WeightRepresentation R q, U.E i ^ n ≠ 0) →
      qFactorial (q ^ D.d i) n * θ (List.replicate n i) (List.replicate n i) =
        (((q ^ D.d i) ^ (n * (n - 1) / 2) : Sˣ) : S) *
        (((q ^ D.d i : Sˣ) : S) - (((q ^ D.d i)⁻¹ : Sˣ) : S)) ^ n

/-- `c : V ⊗ W ⟶ W ⊗ V` is the component at `V`, `W` of the braiding by the flip after the standard
universal R-matrix `R₀ Θ` whose Cartan part `R₀` is `κ`: here `κ μ ν` is a value of `q ^ (μ, ν)`,
that is a symmetric bicharacter with `κ α_i μ = q_i ^ ⟨h_i, μ⟩`, and `Θ = ∑ θ a b • (E_a ⊗ F_b)` is
an element of the completion of the tensor square, as its sums are finite on every pair of
representations. A standard series exists and `c` is the flip after `R₀ Θ` for every one of them.
So it holds of at most one map, whatever the parameters, and of one in finite type over a domain
where `q` is no root of unity and the standard series exists; at other parameters it may hold of no
map.


-/
def IsRMatrixBraiding (κ : X → X → Sˣ) {V W : WeightRepresentation R q}
    (c : tensor V W ⟶ tensor W V) : Prop :=
  (∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) ∧ (∀ μ ν, κ μ ν = κ ν μ) ∧
    (∀ i μ, κ (R.root i) μ = KValue R q i μ) ∧
    (∃ θ, IsStandardSeries R q κ θ) ∧ ∀ θ, IsStandardSeries R q κ θ → IsSeriesMap κ θ c

end WeightRepresentation

end Canon

end
