import Canon.AlgebraicGeometry.Perverse.SemisimpleTrace
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.GroupTheory.DoubleCoset

universe u w

open CategoryTheory

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (I : Subgroup G)

/-- The centre `Z(H_I)` of the Iwahori–Hecke algebra `H_I = C_c(I\G/I)`: the `I`-bi-invariant
`z ∈ C_c^∞(G)` that commute, for the convolution with `vol(I) = 1`, with every element of `H_I`.
See more: clay-harmonic-analysis-trace-formula, Theorem 11.3 and surrounding text, p. 626.
Catalogue: nt-def-bernstein-function. -/
def heckeCenter (Ω : Type*) [CommRing Ω] : Set (G → Ω) :=
  {z | z ∈ I.sphericalHeckeAlgebra Ω ∧
    ∀ f ∈ I.sphericalHeckeAlgebra Ω, I.sphericalConvolution z f = I.sphericalConvolution f z}

/-- The Bernstein map `z ↦ z ∗ 1_K` from `Z(H_I)` to `H_K = C_c(K\G/K)` (`I ≤ K`), the convolution
taken for the Haar measure with `vol(I) = 1`: `(z ∗ 1_K)(x) = Σ_{yI ∈ G/I} z(y) 1_K(y⁻¹x)`.
See more: clay-harmonic-analysis-trace-formula, Theorem 11.3 and surrounding text, p. 626.
Catalogue: nt-def-bernstein-function. -/
def bernsteinMap (K : Subgroup G) {Ω : Type*} [CommRing Ω] (z : G → Ω) : G → Ω :=
  I.sphericalConvolution z ((K : Set G).indicator 1)

/-- The test function `φ_r ∈ H_{I_r}`: supported on the union of the `I_r w I_r`, `w ∈ Adm(μ)`
(`adm`), with `φ_r(I_r w I_r) = Tr^ss(Φ_p^r, RΨ_{w⁻¹}) = Σ_i (-1)^i Tr^ss(Φ; H^i(RΨ_{w⁻¹}))`, where
`Ψ v` is the stalk of the nearby cycles at (a `k_r`-point of) the orbit indexed by `v`, `filt` an
admissible filtration of each of its cohomology representations and `Φ = Φ_p^r`.
See more: clay-harmonic-analysis-trace-formula, §11.1.3, unnumbered, pp. 625–626.
Catalogue: nt-def-the-test-function-r-in-the-iwahori-hecke-algebra. -/
def iwahoriTestFunction {G : Type*} [Group G] (I : Subgroup G)
    (adm : Set (DoubleCoset.Quotient (I : Set G) I)) {Λ : Type u} [Field Λ] [CharZero Λ]
    {Γ : Type*} [Group Γ] {J : Subgroup Γ} [J.Normal]
    (Ψ : DoubleCoset.Quotient (I : Set G) I → CochainComplex (Rep.{w} Λ Γ) ℤ)
    (filt : ∀ v i, ((Ψ v).homology i).ρ.AdmissibleFiltration J) (Φ : Γ) (g : G) : Λ :=
  open Classical in
  if DoubleCoset.mk I I g ∈ adm then
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • (filt (DoubleCoset.mk I I g⁻¹) i).semisimpleTrace Φ
  else 0

end Subgroup

/-- A Bernstein function `z_{λ,r}`: an element of the centre `Z(H_I)` whose image under the
Bernstein map, multiplied by `p^{⟨ρ,λ⟩} = s^d` (`s = p^{1/2}`, `d = ⟨2ρ, λ⟩ = dim M_λ`), is the
spherical function `f_λ = 1_{K λ(p) K}` (`t = λ(p)`, `λ` minuscule dominant, `K ⊇ I` hyperspecial).
See more: clay-harmonic-analysis-trace-formula, Theorem 11.3 and surrounding text, p. 626.
Catalogue: nt-def-bernstein-function. -/
structure BernsteinFunction {G : Type*} [Group G] [TopologicalSpace G] (I K : Subgroup G)
    (Ω : Type*) [CommRing Ω] (t : G) (s : Ω) (d : ℕ) where
  /-- The function `z_{λ,r}` on `G`. -/
  toFun : G → Ω
  /-- `z_{λ,r} ∈ Z(H_I)`. -/
  mem_heckeCenter : toFun ∈ I.heckeCenter Ω
  /-- `p^{⟨ρ,λ⟩} (z_{λ,r} ∗ 1_K) = 1_{K λ(p) K}`. -/
  bernsteinMap_eq : s ^ d • I.bernsteinMap K toFun = (DoubleCoset.doubleCoset t K K).indicator 1

/-- The base change homomorphism `b : Z(H_{I_r}) → Z(H_I)` for centres of Iwahori–Hecke algebras
(`I_r ⊆ K_r ⊆ G_r = G(L_r)`, `I ⊆ K ⊆ G = G(ℚ_p)`): a unital homomorphism of centres which, through
the Bernstein maps, induces the given spherical base change `bK : H_{K_r} → H_K`, i.e.
`b(z) ∗ 1_K = bK(z ∗ 1_{K_r})`. Its values off `Z(H_{I_r})` are unconstrained.
See more: clay-harmonic-analysis-trace-formula, Remark 1 after Proposition 11.4, p. 627.
Catalogue: nt-def-base-change-homomorphism-hecke-algebra. -/
structure IwahoriBaseChange {G' G : Type*} [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] (I' K' : Subgroup G') (I K : Subgroup G) (Ω : Type*) [CommRing Ω]
    (bK : (G' → Ω) → G → Ω) where
  /-- The map `b`, read on `Z(H_{I_r})`. -/
  toFun : (G' → Ω) → G → Ω
  /-- `b` maps `Z(H_{I_r})` to `Z(H_I)`. -/
  mapsTo_heckeCenter : ∀ z ∈ I'.heckeCenter Ω, toFun z ∈ I.heckeCenter Ω
  /-- `b` is additive on `Z(H_{I_r})`. -/
  map_add : ∀ z ∈ I'.heckeCenter Ω, ∀ z' ∈ I'.heckeCenter Ω, toFun (z + z') = toFun z + toFun z'
  /-- `b` is `Ω`-linear on `Z(H_{I_r})`. -/
  map_smul : ∀ (c : Ω), ∀ z ∈ I'.heckeCenter Ω, toFun (c • z) = c • toFun z
  /-- `b(1_{I_r}) = 1_I`. -/
  map_one : toFun ((I' : Set G').indicator 1) = (I : Set G).indicator 1
  /-- `b` is multiplicative on `Z(H_{I_r})`. -/
  map_mul : ∀ z ∈ I'.heckeCenter Ω, ∀ z' ∈ I'.heckeCenter Ω,
    toFun (I'.sphericalConvolution z z') = I.sphericalConvolution (toFun z) (toFun z')
  /-- Compatibility with the spherical base change: `b(z) ∗ 1_K = bK(z ∗ 1_{K_r})`. -/
  bernsteinMap_comp : ∀ z ∈ I'.heckeCenter Ω, I.bernsteinMap K (toFun z) = bK (I'.bernsteinMap K' z)

end
