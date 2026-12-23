/-
The contravariant forms of the Weyl modules of a quantum group.
-/
import Canon.Lemmas.Links3.Tilting.WeylForm
import Canon.Published3.Hopf.BraidedForm
import Canon.Tilting.WeylModule

/-!
# The contravariant forms of the Weyl modules

Let `W` be a Weyl module of a quantum group at a value `ζ` of the parameter, for example a root of
unity, and let `v` be its highest weight vector.  For each of the two usual antiinvolutions of the
quantum group that exchange the raising and the lowering operators there is exactly one form on `W`
with value `1` at `(v, v)` for which the antiinvolution takes every element to its adjoint.

## Main definitions

* `Published3.QuantumGroup.weylPolarization C B ζ x`: the polarization, a bilinear form.
* `Published3.QuantumGroup.weylHermitianForm C x σ hσ hζ`: the hermitian form, for a parameter `ζ`
  on the unit circle.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup Tilting

variable {I : Type*} (C : CartanDatum I)

/-- The **polarization** of the Weyl module `W(x)` at the value `ζ` of the parameter: the bilinear
form `( , )` with `(v, v) = 1` for the highest weight vector `v` and `(u a, b) = (a, φ(u) b)` for
the antiinvolution `φ` of the polarization.  These properties determine it, and `(u v, u' v)` is the
coefficient of `v` in `φ(u) u' v`.  At a root of unity it can be degenerate.

See more: standard notion (Andersen, Tensor products of quantized tilting modules) -/
def weylPolarization (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ) :
    LinearMap.BilinForm B (WeylModule C B ζ x) :=
  have h : ∃! β : LinearMap.BilinForm B (WeylModule C B ζ x),
      β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1 ∧
        IsContravariant (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ)
          (WeylModule.action C B ζ x) (WeylModule.action C B ζ x) β :=
    ContravariantForm.existsUnique_weylPolarization C x B ζ
  h.choose

/-- The **hermitian form** of the Weyl module `W(x)` at a parameter `ζ` on the unit circle: the form
`⟨ , ⟩`, antilinear in the first variable, with `⟨v, v⟩ = 1` for the highest weight vector `v` and
`⟨u a, b⟩ = ⟨a, u* b⟩` for the star structure with `E_i* = F_i` and `K_μ* = K_(-μ)`.  These
properties determine it, and `⟨u v, u' v⟩` is the coefficient of `v` in `u* u' v`.

See more: standard notion (Wenzl, C* tensor categories from quantum groups)
Convention: any commutative ring `B` with an involution `σ` such that `σ ζ = ζ⁻¹`, in place of the complex numbers; the form is then antilinear for `σ`. -/
def weylHermitianForm {B : Type*} [CommRing B] {ζ : Bˣ} (x : I → ℤ) (σ : B →+* B)
    (hσ : ∀ b, σ (σ b) = b) (hζ : Units.map (σ : B →* B) ζ = ζ⁻¹) :
    WeylModule C B ζ x →ₛₗ[σ] WeylModule C B ζ x →ₗ[B] B :=
  have h : ∃! β : WeylModule C B ζ x →ₛₗ[σ] WeylModule C B ζ x →ₗ[B] B,
      β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1 ∧
        IsContravariant (specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star
          (WeylModule.action C B ζ x) (WeylModule.action C B ζ x) β :=
    ContravariantForm.existsUnique_weylHermitianForm C x σ hσ hζ
  h.choose

end Published3.QuantumGroup

end
