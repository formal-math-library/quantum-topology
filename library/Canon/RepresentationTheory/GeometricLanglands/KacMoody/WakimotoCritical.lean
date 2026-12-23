import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Induction
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

universe u v w

open scoped TensorProduct

noncomputable section

namespace Module

variable {U M Z : Type*} [Ring U] [AddCommGroup M] [Module U M] [CommRing Z]

/-- `I·M`, the `U`-submodule spanned by `ζ(i) m`, `i ∈ I`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §15.1, prose.
Catalogue: rt-con-base-changed-modules-reg-mw0-reg. -/
def centralIdealSubmodule (ζ : Z →+* Module.End U M) (I : Ideal Z) : Submodule U M :=
  Submodule.span U {m | ∃ i ∈ I, ∃ m' : M, m = ζ i m'}

/-- The base-changed module `M ⊗_Z Z/I = M / I·M` of a `U`-module `M` on which `Z` acts by
`U`-endomorphisms (`Π^reg = Π ⊗_{Z^nilp} Z^reg`, `M_{w0,reg} = M̄_{w0} ⊗_{Z^nilp} Z^reg` for
`U = U_crit(ĝ)`, `Z = Z^nilp_𝔤`, `Z/I = Z^reg_𝔤`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §15.1, prose.
Catalogue: rt-con-base-changed-modules-reg-mw0-reg. -/
abbrev CentralBaseChange (ζ : Z →+* Module.End U M) (I : Ideal Z) : Type _ :=
  M ⧸ centralIdealSubmodule ζ I

end Module

namespace AlgebraicGeometry

variable {k : Type*} [CommRing k] {ι : Type*} (B : Type*) [CommRing B]
  [Algebra (MvPolynomial ι k) B]

/-- The Koszul form `eᵢ ↦ π^*(xᵢ) - uᵢ` on `B^{(ι)}`, cutting out the fibre over `u`.
See more: Frenkel, Langlands correspondence for loop groups, §10.4.4, unnumbered, p. 349.
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
def springerKoszulForm (u : ι → k) : Module.Dual B (ι →₀ B) :=
  Finsupp.linearCombination B fun i ↦
    algebraMap (MvPolynomial ι k) B (MvPolynomial.X i - MvPolynomial.C (u i))

/-- The thickened DG Springer fibre `Sp̃^DG_u`: the DG algebra
`O_{g̃} ⊗^L_{O_g} C_u = (⋀_B B^{(ι)}, d)`, `d(eᵢ) = π^*(xᵢ) - uᵢ` extended as the
contraction (a square-zero antiderivation), for `B = O_{g̃}` over `O_g = k[xᵢ]`; this is `d`.
Here `g̃ → g` is the source's Grothendieck alteration `^L𝔤̃ → ^L𝔤` (one tilde), and the
source describes the (non-reduced) DG scheme by
`𝒪_{S̃p^DG_u} = 𝒪_{^L𝔤̃} ⊗^L_{𝒪_{^L𝔤}} ℂ_u` (p. 349).
See more: Frenkel, Langlands correspondence for loop groups, §10.4.4, unnumbered, p. 349.
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
def thickenedDGSpringerFiber (u : ι → k) : Module.End B (ExteriorAlgebra B (ι →₀ B)) :=
  CliffordAlgebra.contractLeft (springerKoszulForm B u)

end AlgebraicGeometry
