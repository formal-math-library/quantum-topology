/-
The transfer of a covering on singular chains and cochains.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The transfer of a covering

Let `p : E → X` be a covering with finitely many sheets.  A singular simplex of `X` has as many
lifts to `E` as there are sheets, and the sum of its lifts is a singular chain of `E`.  This map of
singular chains goes in the direction opposite to that of `p`.  The dual map takes the singular
cochains of `E` to those of `X`.

## Main definitions

* `Published3.chainTransfer p n`: the transfer from the singular chains of `X` to those of `E`.
* `Published3.cochainTransfer p φ`: the transfer of a singular cochain `φ` of `E`.
-/

universe u v

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Published3

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- The lifts of a singular simplex `σ` of `X` along `p : E → X`: the singular simplices `τ` of `E`
with `p ∘ τ = σ`. -/
def simplexLifts (p : C(E, X)) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Set ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :=
  {τ | (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) τ = σ}

/-- The **transfer** of a covering `p : E → X` with finitely many sheets, on singular chains: the
linear map from the chains of `X` to those of `E` that sends a singular simplex to the sum of its
lifts.

See more: standard notion (Friedl, Algebraic Topology I–VI, §59.2)
Convention: `p` may be any continuous map; a singular simplex with infinitely many lifts is sent to zero. -/
def chainTransfer (p : C(E, X)) (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain E n :=
  Finsupp.linearCombination ℤ fun σ => ∑ᶠ τ ∈ simplexLifts p σ, Finsupp.single τ 1

/-- The **transfer** of a covering `p : E → X` on singular cochains: the cochain `φ` of `E` goes to
the cochain of `X` whose value at a singular simplex is the sum of the values of `φ` at its lifts.
The covering may have infinitely many sheets if `φ` has compact support, since then a singular
simplex has only finitely many lifts at which `φ` is not zero.

See more: standard notion (Friedl, Algebraic topology I-VI, §59.2)
Convention: `p` may be any continuous map; the value is zero at a singular simplex with infinitely many lifts at which `φ` is not zero. -/
def cochainTransfer (p : C(E, X)) {A : Type v} [AddCommGroup A] {n : ℕ} (φ : singularCochain E A n)
    :
    singularCochain X A n :=
  fun σ => ∑ᶠ τ ∈ simplexLifts p σ, φ τ

end Published3
