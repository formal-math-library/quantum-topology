import Canon.RepresentationTheory.Smooth.Parahoric
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.NumberTheory.HeckeRing.Defs

noncomputable section

open HopfAlgebra

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G} {Z : Type*} [Zero Z]

open Classical in
/-- The function `G → Z` of a formal combination `f = Σ a_D D` of double cosets `D = H₁gH₂`,
`g ∈ Δ`: its value at `g ∈ Δ` is the coefficient of the double coset of `g`, and it vanishes off
`Δ`. It is left `H₁`- and right `H₂`-invariant, `Σ a_D 1_D`.
See more: clay-harmonic-analysis-trace-formula, §6.9, p. 578, prose.
Catalogue: nt-def-hecke-algebra-4. -/
def toFun (f : HeckeCosetModule Δ H₁ H₂ Z) (g : G) : Z :=
  if h : g ∈ Δ then f (HeckeCoset.mk H₁ H₂ ⟨g, h⟩) else 0

end HeckeCosetModule

namespace HeckeRing

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G} {Z : Type*} [CommRing Z]

open Classical in
/-- The product of the Hecke ring of `Γ`: the coefficient of the double coset `D` in `f * g` is
the convolution `Σ_{yΓ ∈ G/Γ} f(y) g(y⁻¹ξ)` of the bi-invariant functions of `f` and `g` at a
representative `ξ` of `D` (Haar measure with `vol(Γ) = 1`). It is `0` if that has infinite
support (a junk value; never for a Hecke pair).
See more: clay-harmonic-analysis-trace-formula, §6.9, p. 578, prose.
Catalogue: nt-def-hecke-algebra-4. -/
def mul (f g : HeckeRing Δ Γ Z) : HeckeRing Δ Γ Z :=
  let φ : HeckeCoset Δ Γ Γ → Z := fun D =>
    Γ.sphericalConvolution (HeckeCosetModule.toFun f) (HeckeCosetModule.toFun g)
      ((Quotient.out (s := HeckeCoset.setoid Δ Γ Γ) D : Δ) : G)
  if h : (Function.support φ).Finite then HeckeCosetModule.of (Finsupp.ofSupportFinite φ h) else 0

end HeckeRing

namespace AlgebraicGeometry

variable (O : Type*) [CommRing O] (H : Type*) [CommRing H] [HopfAlgebra O H]
  (F : Type*) [CommRing F] [Algebra O F] (𝔭 : Ideal O)
  {HB : Type*} [CommRing HB] [HopfAlgebra O HB]

/-- The Iwahori–Hecke algebra `H_I = C_c(I\G(F)/I)` with coefficients in `Ω`: the Hecke ring of
the standard Iwahori subgroup `I ⊆ G(F)` (the preimage of `B(𝒪/𝔭)` in `G(𝒪)`, for `B ⊆ G` given
by `q_B : H → H_B`), i.e. the finite `Ω`-combinations of the `1_{IgI}`, `g ∈ G(F)`, with the
convolution `HeckeRing.mul` for the Haar measure giving `I` volume `1`.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 341.
Catalogue: nt-def-iwahori-hecke-algebra. -/
abbrev IwahoriHeckeAlgebra (qB : H →ₐc[O] HB) (Ω : Type*) [CommRing Ω] :=
  HeckeRing (⊤ : Submonoid (Points O H F)) (standardIwahoriSubgroup O H F 𝔭 qB) Ω

end AlgebraicGeometry
