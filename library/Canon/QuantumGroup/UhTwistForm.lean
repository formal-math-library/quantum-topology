/-
The twist forms of the quantum group as partially defined linear functionals.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The partially defined functionals `T₊` and `T₋` of a quantum group

Habiro and Lê describe `T₊` and `T₋` as `ℂ⟦h⟧`-valued functionals that make sense only on a
submodule of `U_h(𝔤)`: the pairing, by the quantum Killing form, with the ribbon element and with
its inverse.  The pairing is constructed after a square root of `h` is adjoined: on the submodule
`X_h` of `U_√h`, a core subalgebra, the quantum Killing form is the clasp form, the form dual to
the clasp element `c = (S ⊗̂ id)(R₂₁ R)`.  A functional on `U_h` is therefore obtained by
restriction along the map `U_h → U_√h`, `h ↦ (√h)²`, to the elements at which the pairing is
defined and lies in `ℂ⟦h⟧`.

## Main definitions

* `Hadic.IsTwistPartialMap k hB ε T`: the partially defined functional `T` is the twist form of
  sign `ε` of the core subalgebra `B`, with domain exactly `B`.
* `QuantumGroup.UhSqrt.IsTwistForm C hC w ε T`: the same for the quantum group `U_√h` of a simple
  Lie algebra and its core subalgebra `X_h`.
* `QuantumGroup.UhB.IsTwistForm C hC w ε T`: the partially defined functional `T` on `U_h` is the
  twist form `T_ε`.
-/

open PowerSeries

namespace Hadic

universe u v

variable (k : Type v) [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A}

/-- The partially defined functional `T` on `A` is the twist form of sign `ε` of the core
subalgebra `B`: its domain is `B`, and on `B` it is the twist form for every presentation of the
clasp element, the pairing with `r ^ ε` under the clasp form.  A core subalgebra has a
presentation, so there is at most one such functional, with no choice made. -/
def IsTwistPartialMap (hB : IsCoreSubalgebra k Δ S R g B) (ε : ℤˣ)
    (T : A →ₗ.[k⟦X⟧] k⟦X⟧) : Prop :=
  T.domain = Subalgebra.toSubmodule B ∧
    ∀ (ι : Type u) (c' c'' : ι → B), IsClaspPresentation k S R B c' c'' →
      ∃ T₀ : B →ₗ[k⟦X⟧] k⟦X⟧, Hadic.IsTwistForm k hB c' c'' ε T₀ ∧
        ∀ (y : T.domain) (z : B), (y : A) = z → T y = T₀ z

end Hadic

namespace QuantumGroup

/-- The partially defined functional `T` on the quantum group `U_√h` over `ℂ⟦X⟧`, `X = √h`, is
the twist form `T₊` (for `ε = 1`) or `T₋` (for `ε = -1`) of `X_h`: `w` is a longest reduced word,
`X_h` is the underlying module of a core subalgebra for the coproduct, the antipode, the
universal R-matrix `R` along `w` and the balanced element `g = K_(-2ρ)`, and `T` has the domain
`X_h` and is there the pairing with `r ^ ε` under the clasp form, for `r = ∑ S(R₁) g R₂` and
`r⁻¹ = ∑ R₂ g R₁`. -/
def UhSqrt.IsTwistForm {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (w : List I) (ε : ℤˣ) (T : UhSqrt ℂ C →ₗ.[ℂ⟦X⟧] ℂ⟦X⟧) : Prop :=
  C.IsLongestWord w ∧
    ∃ (B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C))
      (hB : Hadic.IsCoreSubalgebra ℂ
        (UhB.comul ℂ C (UhSqrt.parameter ℂ))
        (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
        (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
        (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) B),
      Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w ∧
        Hadic.IsTwistPartialMap ℂ hB ε T

/-- The ring homomorphism `Θ : U_h → U_√h` is the extension of scalars along `h ↦ X ^ 2`: it is
semilinear over `p(X) ↦ p(X ^ 2)` and keeps the generators.  There is exactly one. -/
def UhSqrt.IsScalarExtension {I : Type} [DecidableEq I] (C : CartanDatum I)
    (Θ : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →+* UhSqrt ℂ C) : Prop :=
  (∀ (r : ℂ⟦X⟧) (u : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧))),
      Θ (r • u) = expand 2 two_ne_zero r • Θ u) ∧
    (∀ i, Θ (UhB.E ℂ C _ i) = (UhB.E ℂ C _ i : UhSqrt ℂ C)) ∧
    (∀ i, Θ (UhB.F ℂ C _ i) = (UhB.F ℂ C _ i : UhSqrt ℂ C)) ∧
    ∀ i, Θ (UhB.H ℂ C _ i) = (UhB.H ℂ C _ i : UhSqrt ℂ C)

/-- The partially defined functional `T : U_h ⇢ ℂ⟦h⟧` on the quantized enveloping algebra of the
simple complex Lie algebra with Cartan datum `C` is the twist form `T₊` (for `ε = 1`) or `T₋`
(for `ε = -1`), formally `x ↦ ⟨x, r ^ ε⟩` with the ribbon element `r` and the quantum Killing
form `⟨·,·⟩`.

The pairing is defined on the core subalgebra `X_h` of `U_√h`, where it is the clasp form, the
form dual to `(S ⊗̂ id)(R₂₁ R)` for the universal R-matrix `R` along the longest reduced word `w`.
So the domain of `T` consists of the `x` in `U_h` whose image in `U_√h` lies in `X_h` and has
there its pairing with `r ^ ε` in `ℂ⟦h⟧`, and `T x` is that pairing.

There is one such `T` for each sign, and it does not depend on `w`: `X_h` is a core subalgebra with
twist forms, and it is the same for every longest reduced word
(`QuantumGroup.UhSqrt.exists_isCoreSubalgebra_and_twistForm_invariant`).

See more: habiro-le-unified-simple-lie p.10
See more: habiro-le-unified-simple-lie p.10
See more: habiro-le-unified-simple-lie p.50
Convention: the quantum Killing form is the source's (90) and Remark 4.11: the clasp form of `X_h` in `U_√h`, a core subalgebra by its Theorem 4.9; it is defined at `x` in `U_h` when the image lies in `X_h` and pairs into `ℂ⟦h⟧`; `X` is `h` for `U_h`, `√h` for `U_√h`; at most one `T`. -/
def UhB.IsTwistForm {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (w : List I) (ε : ℤˣ)
    (T : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →ₗ.[ℂ⟦X⟧] ℂ⟦X⟧) : Prop :=
  ∃ (Θ : UhB ℂ C ((2⁻¹ : ℚ) • (1 : ℂ⟦X⟧)) →+* UhSqrt ℂ C)
    (T' : UhSqrt ℂ C →ₗ.[ℂ⟦X⟧] ℂ⟦X⟧),
    UhSqrt.IsScalarExtension C Θ ∧ UhSqrt.IsTwistForm C hC w ε T' ∧
      (∀ x, x ∈ T.domain ↔ ∃ (h : Θ x ∈ T'.domain) (p : ℂ⟦X⟧),
        T' ⟨Θ x, h⟩ = expand 2 two_ne_zero p) ∧
      ∀ (x : T.domain) (h : Θ x ∈ T'.domain), T' ⟨Θ x, h⟩ = expand 2 two_ne_zero (T x)

end QuantumGroup
