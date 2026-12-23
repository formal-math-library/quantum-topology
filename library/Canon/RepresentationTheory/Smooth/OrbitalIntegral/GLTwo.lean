import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Classical
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.GLTwo
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.Topology.Algebra.ContinuousMonoidHom

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace LieSubalgebra

variable (K : Type*) [CommRing K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤]
  [Module.Free K 𝔤]

/-- `t_reg`: the elements of `t` that are regular semisimple in `𝔤` (`LieAlgebra.IsRegular`, the
Weyl discriminant `D(X)` is non-zero).
See more: clay-harmonic-analysis-trace-formula, §7.6, prose.
Catalogue: nt-def-t-reg-g-rs-and-the-open-pieces-g-t-rs. -/
def regularLocus (t : LieSubalgebra K 𝔤) : Set 𝔤 :=
  {X | X ∈ t ∧ LieAlgebra.IsRegular K X}

/-- `𝔤^T_rs`: the `Y ∈ 𝔤_rs` that are `G`-conjugate to an element of `t_reg`, `t = Lie(T)`.
`G` acts through the explicit `ρ : G → Aut(𝔤)` by Lie automorphisms, the source's `Ad`. It is
never an instance action: `GL_n(F)` acts on `M_n(F)` by left multiplication as an instance.
See more: clay-harmonic-analysis-trace-formula, §7.6, prose.
Catalogue: nt-def-t-reg-g-rs-and-the-open-pieces-g-t-rs. -/
def conjugateRegularLocus {G : Type*} (ρ : G → (𝔤 ≃ₗ⁅K⁆ 𝔤)) (t : LieSubalgebra K 𝔤) :
    Set 𝔤 :=
  {Y | LieAlgebra.IsRegular K Y ∧ ∃ g : G, ρ g Y ∈ t.regularLocus K}

end LieSubalgebra

/-- Harish-Chandra's descent for discrete-series characters `Θ i` of `G = G(ℝ)`, from the elliptic
torus `T_G` to a maximal torus `T`. On `T_G,reg` the product `Δ_{T_G} Θ i` is a `ℤ`-combination of
exponentials (characters). The algorithm `descend` turns these coefficients into `ℤ`-coefficients,
locally constant on `T_reg`, expanding `Δ_T Θ i` on `T_reg`.
See more: arthur-intro-trace-formula, p. 159, prose.
Catalogue: nt-con-harish-chandra-s-algorithm-for-discrete-series-character-val. -/
structure DiscreteSeriesCharacterDescent {G : Type*} [Group G] [TopologicalSpace G] (Greg : Set G)
    (TG T : Subgroup G) (ΔG : TG → ℂ) (ΔT : T → ℂ) {ι : Type*} (Θ : ι → G → ℂ) where
  /-- Harish-Chandra's integral coefficients of `Δ_{T_G} Θ i` on `T_G,reg`. -/
  ellipticCoeff : ι → ContinuousMonoidHom TG ℂˣ →₀ ℤ
  /-- Harish-Chandra's formula on the elliptic torus. -/
  elliptic_formula : ∀ i (t : TG), (t : G) ∈ Greg →
    ΔG t * Θ i t = (ellipticCoeff i).sum fun χ n => (n : ℂ) * (χ t : ℂ)
  /-- The algorithm: elliptic coefficients to coefficients on `T`, as a function of `t ∈ T`. -/
  descend : (ContinuousMonoidHom TG ℂˣ →₀ ℤ) → T → ContinuousMonoidHom T ℂˣ →₀ ℤ
  /-- The output coefficients are locally constant on `T_reg`. -/
  isLocallyConstant_descend : ∀ c,
    IsLocallyConstant fun t : {t : T // (t : G) ∈ Greg} => descend c t
  /-- The character values on `T_reg` computed by the algorithm. -/
  formula : ∀ i (t : T), (t : G) ∈ Greg →
    ΔT t * Θ i t = (descend (ellipticCoeff i) t).sum fun χ n => (n : ℂ) * (χ t : ℂ)

/-- The abstract Hecke algebra `T^S = ℤ[G(𝔸_f^S)//K^S]`: compactly supported, `K^S`-bi-invariant
`ℤ`-valued functions on `G = G(𝔸_f^S)`, for `K^S` (a product of hyperspecial subgroups).
See more: caraiani-scholze-generic-part, p. 87, prose.
Catalogue: nt-def-abstract-hecke-algebra. -/
def Subgroup.abstractHeckeAlgebra {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Submodule ℤ (G → ℤ) :=
  K.sphericalHeckeAlgebra ℤ

namespace Matrix.GeneralLinearGroup

variable (O : Type*) [CommRing O] {F : Type*} [Field F] [TopologicalSpace F] [Algebra O F]

/-- `1_λ`: the indicator of `GL_n(O) diag(ϖ^{λ_1}, …, ϖ^{λ_n}) GL_n(O) ⊆ GL_n(F)`.
See more: getz-hahn, §9.2, unnumbered.
Catalogue: nt-not-double-coset-indicator-1-for-gl-n. -/
def dominantCosetIndicator {n : ℕ} (ϖ : Fˣ) (μ : Fin n → ℤ) : GL (Fin n) F → ℂ :=
  doubleCosetIndicator (map (n := Fin n) (algebraMap O F)).range
    (Units.map (diagonalRingHom (Fin n) F).toMonoidHom (MulEquiv.piUnits.symm fun i => ϖ ^ μ i))

variable (F)

/-- `L₀ = O_1|_H`: evaluation at `1` on `H = C_c^∞(GL₂(F)//GL₂(O))`.
See more: clay-harmonic-analysis-trace-formula, §5.6, unnumbered.
Catalogue: nt-def-the-linear-functionals-l-0-l-1-on-the-spherical-hecke-algebr. -/
def sphericalL0 : (BruhatTits.integralGL2 O F).sphericalHeckeAlgebra ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.proj 1).comp (Submodule.subtype _)

/-- `L₁ = O_u|_H`: the orbital integral `O_u(f) = ∫_{G_u\G} f(g⁻¹ug) dġ` (the library's
`MeasureTheory.orbitalIntegral`) for `u = [[1,1],[0,1]]`, a measure `dġ` on the right cosets of
the centraliser `G_u`, restricted to `f ∈ H = C_c^∞(GL₂(F)//GL₂(O))`.
See more: clay-harmonic-analysis-trace-formula, §5.6, unnumbered.
Catalogue: nt-def-the-linear-functionals-l-0-l-1-on-the-spherical-hecke-algebr. -/
def sphericalL1 [MeasurableSpace (GL (Fin 2) F)] (dg : Measure (Quotient (QuotientGroup.rightRel
      (Subgroup.centralizer {SpecialLinearGroup.mapGL F ModularGroup.T}))))
    (f : (BruhatTits.integralGL2 O F).sphericalHeckeAlgebra ℂ) : ℂ :=
  orbitalIntegral (SpecialLinearGroup.mapGL F ModularGroup.T) dg (f : GL (Fin 2) F → ℂ)

end Matrix.GeneralLinearGroup

/-- A morphism is G-unramified (EGA's ⸢unramified⸣, EGA IV 17.3.1): formally unramified and
locally of finite presentation. The source's ⸢unramified⸣ asks only local finite type.
Original citation: Poonen (2017), Rational points on varieties, §C.1.
See more: Stacks Project, More on Morphisms, Lemma 37.6.8; Morphisms, Definition 29.35.1; Achinger,
Fundamental groups in algebraic geometry, Definition 4.1.4.
Catalogue: nt-not-g-unramified-terminology. -/
def AlgebraicGeometry.IsGUnramified {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  FormallyUnramified f ∧ LocallyOfFinitePresentation f

namespace BruhatTits

variable (O : Type*) [CommRing O] (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]

/-- `ṽ_A(h,g;D) = 2(D − d(v) − d(w)) + 1`, `v = g v₀`, `w = h v₀`, for every real `D`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered (equations (9.4.1)-(9.4.2)).
Catalogue: nt-con-the-simplified-weight-factors-a-g-for-gl2. -/
def simplifiedWeightFactorTorus (h g : GL (Fin 2) F) (D : ℝ) : ℝ :=
  2 * (D - distToApartment O F (g • treeBase O F) - distToApartment O F (h • treeBase O F)) + 1

variable {F} in
/-- `ṽ_G(h,g;D) = 1` for all `h, g` and every real `D`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered (equations (9.4.1)-(9.4.2)).
Catalogue: nt-con-the-simplified-weight-factors-a-g-for-gl2. -/
def simplifiedWeightFactorGroup : GL (Fin 2) F → GL (Fin 2) F → ℝ → ℝ :=
  fun _ _ _ => 1

/-- `J^D(f₁,f₂)` for `GL₂`: `½ ∫_{𝔞_reg} |D(X)| ∫∫_{(A\G)²} f₁(h⁻¹Xh) f₂(g⁻¹Xg) ṽ_A dh dg dX`
plus `Σ_i ½ ∫_{𝔱_i,reg} |D(X)| ∫∫_{(A_G\G)²} f₁(h⁻¹Xh) f₂(g⁻¹Xg) ṽ_G dz dz dX` over the elliptic
tori `T_i`, for every real `D`.
See more: clay-harmonic-analysis-trace-formula, equation (10.1.3), unnumbered.
Catalogue: nt-con-the-modified-kernel-pairing-j-d-f1-f2-for-gl2. -/
def modifiedKernelPairing {F : Type*} [NormedField F] [Algebra O F] [IsFractionRing O F]
    [MeasurableSpace (GL (Fin 2) F)] [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)] {ι : Type*}
    [Fintype ι] (𝔱 : ι → LieSubalgebra F (Matrix (Fin 2) (Fin 2) F))
    (dXA : Measure (Matrix (Fin 2) (Fin 2) F)) (dX : ι → Measure (Matrix (Fin 2) (Fin 2) F))
    (dh : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus F))))
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) F)))))
    (f₁ f₂ : Matrix (Fin 2) (Fin 2) F → ℂ) (D : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ X in (LieSubalgebra.lieSpan F _ (Set.range Matrix.diagonal)).regularLocus F,
      (‖LieAlgebra.weylDiscriminant F X‖ : ℂ) * ∫ h, ∫ g,
        f₁ ((h.out⁻¹ : GL (Fin 2) F) * X * (h.out : GL (Fin 2) F)) *
        f₂ ((g.out⁻¹ : GL (Fin 2) F) * X * (g.out : GL (Fin 2) F)) *
        (simplifiedWeightFactorTorus O F h.out g.out D : ℂ) ∂dh ∂dh ∂dXA +
    ∑ i, (1 / 2 : ℂ) * ∫ X in (𝔱 i).regularLocus F,
      (‖LieAlgebra.weylDiscriminant F X‖ : ℂ) * ∫ h, ∫ g,
        f₁ ((h.out⁻¹ : GL (Fin 2) F) * X * (h.out : GL (Fin 2) F)) *
        f₂ ((g.out⁻¹ : GL (Fin 2) F) * X * (g.out : GL (Fin 2) F)) *
        (simplifiedWeightFactorGroup h.out g.out D : ℂ) ∂dz ∂dz ∂dX i

end BruhatTits
