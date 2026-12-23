/-
The quantum Killing form of the quantum group of a simple Lie algebra.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm
import Mathlib.Analysis.Complex.Basic

/-!
# The quantum Killing form

Habiro and Lê obtain the quantum Killing form of the quantum group `U_h(𝔤)` from the clasp element
`c = (S ⊗̂ id)(R₂₁ R)`, formed with the antipode `S` and the universal R-matrix `R`.  After a square
root of `h` is adjoined, the submodule `X_h` of `U_√h` is a core subalgebra, and the quantum Killing
form is its clasp form: the bilinear form, defined on pairs of an element of the closure of `X_h`
and an element of `X_h`, that is dual to `c`.

## Main definitions

* `ComplementaryLemmas.IsDualToClasp hB L`: the bilinear form `L` is the clasp form of the core subalgebra
  `B` for every presentation of the clasp element.
* `ComplementaryLemmas.IsQuantumKillingForm C hC w B L`: the bilinear form `L` is the quantum Killing form of
  the simple Lie algebra with Cartan datum `C`.
* `ComplementaryLemmas.powerClosure k B n`: the closure of `B^{⊗ n}` in the completed tensor power of the
  algebra.
* `ComplementaryLemmas.IsTensorPowerForm L T`: the bilinear form `T` is the extension of `L` to tensor powers.
-/

noncomputable section

open PowerSeries QuantumGroup

namespace ComplementaryLemmas

section Core

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]

/-- The bilinear form `L`, defined on pairs `(x, y)` with `x` in the closure of a core subalgebra `B`
and `y` in `B`, is dual to the clasp element `c = (S ⊗̂ id)(R₂₁ R)`: for every presentation
`c = ∑ c'(i) ⊗ c''(i)` by two topological bases of `B` that tend to `0` in the algebra,
`L(∑ aᵢ c''(i), ∑ bᵢ c'(i)) = ∑ aᵢ bᵢ`.  A core subalgebra has a presentation, so there is at most one
such form, with no choice made. -/
def IsDualToClasp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {S : A →ₗ[k⟦X⟧] A}
    {R : Hadic.completedTensor k A A} {g : A} {B : Subalgebra k⟦X⟧ A}
    (_ : Hadic.IsCoreSubalgebra k Δ S R g B)
    (L : Hadic.closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧) : Prop :=
  ∀ (ι : Type u) (c' c'' : ι → B), Hadic.IsClaspPresentation k S R B c' c'' →
    Hadic.IsClaspForm k B c' c'' L

variable (k) in
/-- The closure of `B^{⊗ n}` in the completed tensor power `A^{⊗̂ n}`, for a subalgebra `B` of `A`: the
closure, for the topology of the powers of `X`, of the span of the tensors `x₁ ⊗ ⋯ ⊗ xₙ` with all `xᵢ`
in `B`.

See more: habiro-le-unified-simple-lie p.52 -/
def powerClosure (B : Subalgebra k⟦X⟧ A) (n : ℕ) :
    Submodule k⟦X⟧ (Hadic.completedPower k A n) :=
  Hadic.closure k (Submodule.span k⟦X⟧ (Set.range fun x : Fin n → B =>
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : A))))

/-- The bilinear form `T` is the extension to `n`-fold tensor powers of a bilinear form `L` that is
defined on pairs of an element of the closure of a subalgebra `B` and an element of `B`, in the source
the quantum Killing form.  Its first argument lies in the closure of `B^{⊗ n}` in the completed tensor
power of the algebra, its second one in the completed tensor power `B^{⊗̂ n}`, and

`T(x₁ ⊗ ⋯ ⊗ xₙ, y₁ ⊗ ⋯ ⊗ yₙ) = ∏ⱼ L(xⱼ, yⱼ)`.

It is continuous in the first argument: it may be applied term by term to a sum that converges in the
completed tensor power of the algebra.

See more: habiro-le-unified-simple-lie p.52
See more: habiro-le-unified-simple-lie p.51
Convention: continuity in the second argument, for the topology of `B^{⊗̂ n}`, follows from linearity. -/
structure IsTensorPowerForm {B : Subalgebra k⟦X⟧ A}
    (L : Hadic.closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧) {n : ℕ}
    (T : powerClosure k B n →ₗ[k⟦X⟧] Hadic.completedPower k B n →ₗ[k⟦X⟧] k⟦X⟧) : Prop where
  /-- `T(x₁ ⊗ ⋯ ⊗ xₙ, y₁ ⊗ ⋯ ⊗ yₙ) = ∏ⱼ L(xⱼ, yⱼ)`. -/
  apply_tprod : ∀ (x : Fin n → Hadic.closure k (Subalgebra.toSubmodule B)) (y : Fin n → B)
    (z : powerClosure k B n), (z : Hadic.completedPower k A n) =
      Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : A)) →
    T z (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ y)) = ∏ i, L (x i) (y i)
  /-- The form is continuous in the first argument. -/
  hasSum_apply : ∀ (x : ℕ → powerClosure k B n) (s : powerClosure k B n)
    (y : Hadic.completedPower k B n),
    Hadic.HasSum k (fun i => (x i : Hadic.completedPower k A n)) (s : Hadic.completedPower k A n) →
      Hadic.HasSum k (fun i => T (x i) y) (T s y)

end Core

/-- The quantum Killing form of the simple complex Lie algebra with Cartan datum `C`.  Let `U_√h` be the
quantum group over `ℂ⟦X⟧`, `X = √h`, and `w` a longest reduced word.  The submodule `X_h` of `U_√h` is
the underlying module of a core subalgebra `B`, for the coproduct, the antipode, the universal R-matrix
`R` along `w` and the balanced element `K_(-2ρ)`, and `L` is the clasp form of `B`: the bilinear form,
defined on pairs of an element of the closure of `X_h` and an element of `X_h`, that is dual to the clasp
element `c = (S ⊗̂ id)(R₂₁ R)`.  For the topological bases `c'(n) = h^{‖n‖/2} e_h(n)` and `c''(n)` of
`X_h` with `c = ∑ c'(n) ⊗ c''(n)` it has the values `L(c''(n), c'(m)) = δ_(n,m)`.

See more: habiro-le-unified-simple-lie p.50
See more: habiro-le-unified-simple-lie p.51
Convention: the variable `X` is `√h`. That `X_h` is a core subalgebra is a theorem of the source and part of the definition here; `L` is dual to every presentation of `c`, not only to the one by monomials. -/
def IsQuantumKillingForm {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (w : List I) (B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C))
    (L : Hadic.closure ℂ (Subalgebra.toSubmodule B) →ₗ[ℂ⟦X⟧] B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) : Prop :=
  C.IsLongestWord w ∧ Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w ∧
    ∃ hB : Hadic.IsCoreSubalgebra ℂ (UhB.comul ℂ C (UhSqrt.parameter ℂ))
        (UhB.antipode ℂ C (UhSqrt.parameter ℂ)) (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
        (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B,
      IsDualToClasp hB L

end ComplementaryLemmas
