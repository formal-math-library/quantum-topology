import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Complex
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.LaumonFunctor
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf
import Canon.AlgebraicGeometry.Stack.BunG.TorsionSheaf
import Canon.AlgebraicGeometry.Perverse.Weight.Basic
import Canon.AlgebraicGeometry.Stack.BunG.HeckeStack
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic

noncomputable section

universe t w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits ShriekSheafFormalism

namespace Representation

variable {k : Type*} [Field k]

/-- The local system `E_ρ` associated to a rank-`n` local system `E : Γ →* GL_n(k)` and a
representation `ρ` of `GL_n(k)` on `V`: the composite `ρ ∘ E`. FGV's `E_µ` is `ρ = V_µ`, the
irreducible representation of lowest weight `µ`, and `E` is `ℓ`-adic (`Γ` the étale `π₁` of the
curve over `𝔽_q`). `Γ` is any group (the topological `π₁(X, x₀)`, a Weil group, …), and `E` is
not required to be continuous.
See more: fgv-whittaker-patterns, §4.11, unnumbered.
Catalogue: rt-con-local-system-e-sheaf-e. -/
def associatedLocalSystem {Γ : Type*} [Group Γ] {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module k V] (ρ : Representation k (GL (Fin n) k) V) (E : Γ →* GL (Fin n) k) :
    Representation k Γ V :=
  ρ.comp E

end Representation

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {k : Type*} [Field k]

/-- The rank-one local system `E_Jac` on the Jacobian attached to a rank-one local system
`χ : π₁(X, x₀) →* kˣ`: `χ` factors through `π₁(X, x₀)^ab`, and `E_Jac = χ^ab ∘ ι⁻¹` for the
identification `ι : π₁(X, x₀)^ab ≅ H₁(X, ℤ) ≅ H¹(X, ℤ) ≅ π₁(Jac, 0)`.
See more: frenkel-lectures-langlands-cft, §4.3, p. 51, prose.
Catalogue: rt-con-local-system-e-jac-jacobian-associated-rank-one-local-system. -/
def jacobianLocalSystem {J : Type*} [TopologicalSpace J] {j₀ : J}
    (χ : FundamentalGroup X x₀ →* kˣ)
    (ι : Abelianization (FundamentalGroup X x₀) ≃* FundamentalGroup J j₀) :
    FundamentalGroup J j₀ →* kˣ :=
  (Abelianization.lift χ).comp ι.symm.toMonoidHom

end FundamentalGroup

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- FGV's sheaf `E_µ` on `X^µ`: the restriction along the open embedding `j : X^µ ⟶ P` (the
complement of all diagonals in `P = X^{(m_1)} × ⋯ × X^{(m_s)}`, projections `pr_i`) of
`S_1 ⊠ ⋯ ⊠ S_s = pr_1^* S_1 ⊗ ⋯ ⊗ pr_s^* S_s`, where `S_i = (E_{µ_i})^{(m_i)}`.
See more: fgv-whittaker-patterns, §4.11, unnumbered.
Catalogue: rt-con-local-system-e-sheaf-e. -/
def diagonalComplementSheaf {s : ℕ} {Y : Fin s → C} {P Xmu : C} (pr : ∀ i, P ⟶ Y i)
    (j : Xmu ⟶ P) (S : ∀ i, F.D (Y i)) : F.D Xmu :=
  (F.pull j).obj ((List.ofFn fun i => (F.pull (pr i)).obj (S i)).foldr (· ⊗ ·) (𝟙_ _))

/-- FGV's sheaf `'E_µ := τ_µ^*(E_µ)` on `Q^µ`, for `τ_µ : Q^µ ⟶ X^µ` remembering the marked points
`(x_1, …, x_m)`; its fibre at `(M, (s̃_i), (x_j))` is `⊗_j E_{µ_j, x_j}`.
See more: fgv-whittaker-patterns, §4.11, unnumbered.
Catalogue: rt-con-local-system-e-sheaf-e. -/
def markedPointSheaf {s : ℕ} {Y : Fin s → C} {P Xmu Qmu : C} (pr : ∀ i, P ⟶ Y i) (j : Xmu ⟶ P)
    (τ : Qmu ⟶ Xmu) (S : ∀ i, F.D (Y i)) : F.D Qmu :=
  (F.pull τ).obj (diagonalComplementSheaf F pr j S)

variable {F} {κ : Type t} [Field κ] {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full] [ι.Faithful]

/-- The summand `A_{λ,x}[-m]((-m/2)) ⊗ E_x(λ)` of `L^{E,+}_x` on `Gr_x`, `m = |λ|(n-1)`, for a
dominant weight `λ ∈ P_n^{++}` of `GL_n` (`λ_1 ≥ ⋯ ≥ λ_n ≥ 0`, `|λ| = ∑ λ_i`), the IC sheaf
`A_{λ,x} ∈ D(Gr_x)` and the fibre `E_x(λ) ∈ D(pt)` of the local system `E_λ` at `x`.

Here `A_{λ,x}` is perverse of weight `0`: on the open orbit, of dimension `d`, it is
`ℚ_ℓ[d]((d/2))`. Laumon's sheaf is neither shifted nor twisted at a torsion sheaf with distinct
points of support, so its pull-back to the orbit of `λ = (1, 0, …, 0)`, a projective space of
dimension `n - 1`, is the constant sheaf `E_x` in degree `0`. This fixes the signs.
See more: fgkv-geometric-whittaker, formula (7.1), p. 32.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
def localLaumonSummand (τ : F.HalfTateTwist ι) {n : ℕ} {Gr : C}
    (A : {lam : Fin n → ℕ // Antitone lam} → F.D Gr)
    (Ex : {lam : Fin n → ℕ // Antitone lam} → F.D (𝟙_ C))
    (lam : {lam : Fin n → ℕ // Antitone lam}) : F.D Gr :=
  (τ.normalize Gr (-(((∑ i, lam.1 i : ℕ) : ℤ) * ((n : ℤ) - 1)))).obj
    (A lam ⊗ (F.pull (toUnit Gr)).obj (Ex lam))

/-- FGKV's sheaf `L^{E,+}_x = ∐_{λ ∈ P_n^{++}} A_{λ,x}[-|λ|(n-1)]((-|λ|(n-1)/2)) ⊗ E_x(λ)` on the
local affine Grassmannian `Gr_x`, for a rank-`n` local system `E`. The pull-back
`L^{E,+}_{X(k)} = δ_k^* L_E` restricts on the fibre over `(x_1, …, x_k)` to `⊠_i L^{E,+}_{x_i}`.
See more: fgkv-geometric-whittaker, formula (7.1), p. 32.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
def localLaumonSheaf (τ : F.HalfTateTwist ι) {n : ℕ} {Gr : C}
    (A : {lam : Fin n → ℕ // Antitone lam} → F.D Gr)
    (Ex : {lam : Fin n → ℕ // Antitone lam} → F.D (𝟙_ C))
    [HasCoproduct (localLaumonSummand τ A Ex)] : F.D Gr :=
  ∐ localLaumonSummand τ A Ex

variable (F)

/-- FGKV's `B_{λ,x}`: the intersection cohomology sheaf of the stratum `U = Coh^λ_{n,m}(x)`, i.e.
the Goresky–MacPherson extension along `j^* : P ⥤ PU` (`P` perverse sheaves on the closure,
`PU = Perv(U)`) of the constant perverse sheaf `ℚ_ℓ[d]` on `U`, `d = dim U ∈ ℤ` (negative for
`m ≥ 1`: `dim Coh_{n,m}(x) = -m`), with `real : PU ⥤ D(U)` the inclusion (fully faithful, so
`const` is determined by `constIso`).
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-b-x-intersection-cohomology-sheaf-stratum-coh-n-m. -/
structure StratumICSheaf {P PU : Type*} [Category P] [Category PU] (j : P ⥤ PU) {U : C}
    (real : PU ⥤ F.D U) [real.Full] [real.Faithful] (d : ℤ) where
  /-- The constant perverse sheaf `ℚ_ℓ[d]` on the stratum. -/ const : PU
  /-- `const` is `ℚ_ℓ[d]`. -/ constIso : real.obj const ≅ (𝟙_ (F.D U))⟦d⟧
  /-- `B_{λ,x} = j_{!*}(ℚ_ℓ[d])`. -/ ext : IntermediateExtension j const

end AlgebraicGeometry.Laumon
