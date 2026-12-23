/-
States of a lattice system that split along a set of sites.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Quantum.Lattice.OnSite

/-!
# Split states

A state of a quasi-local algebra splits along a set `Γ` of sites when it is quasi-equivalent to
the product of its restrictions to the algebras of `Γ` and of the other sites.

## Main definitions

* `Quantum.Lattice.IsQuasiLocalAlgebra.restrictRegion`: the restriction of a functional.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsSplit`: the split property.
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The restriction of a functional to the algebra of a set of sites.

See more: ogata-classification-pure-states p.6 -/
noncomputable def restrictRegion (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (ω : A →ₗ[ℂ] ℂ) :
    hι.regionAlgebra Γ →ₗ[ℂ] ℂ :=
  ω.comp (hι.regionAlgebra Γ).subtype.toAlgHom.toLinearMap

/-- The state `ω` has the split property with respect to `Γ` and its complement: it is
quasi-equivalent to the state whose value at `a * b`, for `a` of `Γ` and `b` of the other sites,
is `ω a * ω b`, the tensor product of its two restrictions.

See more: ogata-classification-pure-states p.6
Convention: the split property is taken in the quasi-equivalence form, which for pure states of the chain is the same as the generated algebra of the half chain being a type I factor; it is stated for any state and any set of sites. -/
def IsSplit (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ ∧
    (∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, φ (a * b) = ω a * ω b) ∧
    LinearMap.AreQuasiEquivalent ω φ

end Quantum.Lattice.IsQuasiLocalAlgebra
