import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Toric
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TensorProduct MeasureTheory

namespace Representation

variable {Γ : Type*} [Group Γ] [Fintype Γ] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ Γ (V i))

/-- The weight factor `ũ_M(g₁,g₂;µ) = |Z_M|^{-1} Σ_{s ∈ Z_M} EP(s, L(g₁,g₂;µ)|_{Y_M})`, for
`Γ = Z_M` acting on `V i = Hⁱ(Y_M, L(g₁,g₂;µ)|_{Y_M})` by `ρ`.
See more: clay-harmonic-analysis-trace-formula, §23.6, eq. (23.6.1).
Catalogue: nt-def-weight-factor-m. -/
def averageLefschetzNumber : ℂ :=
  (∑ s : Γ, lefschetzNumber ρ s) / Fintype.card Γ

/-- The weight factor `ṽ_M(g₁,g₂;µ) = |Z_M|^{-1} EP(L(g₁,g₂;µ)|_{Y_M})`, `EP = EP(1, -)`, for
`Γ = Z_M` acting on `V i = Hⁱ(Y_M, L(g₁,g₂;µ)|_{Y_M})` by `ρ`.
See more: clay-harmonic-analysis-trace-formula, §23.6, eq. (23.6.2).
Catalogue: nt-def-weight-factor-m-scalar-trivial-character-version. -/
def normalizedEulerChar : ℂ :=
  lefschetzNumber ρ 1 / Fintype.card Γ

end Representation

namespace AlgebraicGeometry.Scheme

variable {Y X : Scheme.{0}} {i : Y ⟶ X} [IsClosedImmersion i] (T : Scheme.KTheoryMaps i)
  (Γ : Type*) [Group Γ] [Fintype Γ] (Lb : X.Modules)
  (hL : SheafOfModules.IsQuasicoherent Lb ∧ SheafOfModules.IsFiniteType Lb)

/-- The `K`-theoretic weight factor `ṽ_M(g₁,g₂) = |Z_M|^{-1} (i_M)_* i_M^* [L(g₁,g₂)] ∈ K(V)_ℂ`,
for `Γ = Z_M`, `i = i_M : Y_M → V` and `Lb = L(g₁,g₂)` (`µ = 0`).
See more: clay-harmonic-analysis-trace-formula, §24.5, eq. (24.5.3).
Catalogue: nt-def-k-theoretic-weight-factor-m-g1-g2-k-v-c. -/
def KTheoryMaps.weightFactor : ℂ ⊗[ℤ] X.CoherentKGroup :=
  (Fintype.card Γ : ℂ)⁻¹ ⊗ₜ T.pushforward (T.pullback (.mk Lb hL))

/-- The functional `λ_P : K(V)_ℂ → ℂ`, the ℂ-linear extension of `K(V) → K(V^P) → ℤ`, restriction
along `i : V^P = V^L → V` followed by `EP` (pushforward to a point) on `V^P`.
See more: clay-harmonic-analysis-trace-formula, §24.5, p. 516.
Catalogue: nt-def-linear-functionals-p-on-k-v-c-associated-to-parabolic-subgro. -/
def KTheoryMaps.parabolicFunctional {Z : Over (Spec (.of ℂ))} {j : Z.left ⟶ X} [IsClosedImmersion j]
    (S : Scheme.KTheoryMaps j) [EnoughInjectives (SheafOfModules.{0} Z.left.ringCatSheaf)]
    (EP : Scheme.EulerCharHom Z) : ℂ ⊗[ℤ] X.CoherentKGroup →ₗ[ℂ] ℂ :=
  AlgebraTensorModule.rid ℤ ℂ ℂ ∘ₗ (EP.toHom.comp S.pullback).toIntLinearMap.baseChange ℂ

/-- The Chern character `ch : K(X)_ℂ ≃ H^•(X, ℂ)`: a ℂ-linear isomorphism onto the commutative
ℂ-algebra `H = H^•(X(ℂ), ℂ)`, graded by `𝒜` with top degree `2r` (`r = dim X`) and orientation
`𝒜(2r) ≃ ℂ` (the fundamental class), such that `ch[𝒪_X] = 1`, `ch[F ⊗ G] = ch[F] ch[G]` for `F`,
`G` locally free, the degree-0 part of `ch[F]` is the rank of a locally free `F`, `ch[L] - 1` lies
in positive even degree and `ch[L] = exp c₁(L) = Σ_{k ≤ r} c^k / k!`, `c` the degree-2 part of
`ch[L]`, for `L` invertible, and the skyscraper sheaf `p_* 𝒪` of a closed point `p : Spec ℂ → X`
has top component `1`.
See more: clay-harmonic-analysis-trace-formula, §24.6.
See more: clay-harmonic-analysis-trace-formula, §24.10, eq. (24.10.1)-(24.10.2).
Catalogue: nt-def-cohomological-weight-factor-v-m-g1-g2-h-v-c. -/
structure ChernCharacter (X : Scheme.{0}) (H : Type*) [CommRing H] [Algebra ℂ H] where
  /-- The isomorphism `ch`. -/
  toLinearEquiv : ℂ ⊗[ℤ] X.CoherentKGroup ≃ₗ[ℂ] H
  map_unit : ∀ h, toLinearEquiv (1 ⊗ₜ .mk (SheafOfModules.unit X.ringCatSheaf) h) = 1
  /-- The grading `H = ⨁_k H^k(X(ℂ), ℂ)`. -/
  𝒜 : ℕ → Submodule ℂ H
  /-- `H` is a graded algebra for `𝒜`. -/
  gradedAlgebra : GradedAlgebra 𝒜
  /-- The dimension `r`: `2r` is the top degree of `H`. -/
  r : ℕ
  top : ∀ k, 2 * r < k → 𝒜 k = ⊥
  /-- The orientation `H^{2r}(X(ℂ), ℂ) ≃ ℂ`. -/
  ori : 𝒜 (2 * r) ≃ₗ[ℂ] ℂ
  map_mul : ∀ (F G : X.Modules) (hF) (hG) (hFG),
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, Nonempty (F.restrict U.ι ≅
      ∐ fun _ : Fin n => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, Nonempty (G.restrict U.ι ≅
      ∐ fun _ : Fin n => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    toLinearEquiv (1 ⊗ₜ .mk ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (show _root_.PresheafOfModules X.ringCatSheaf.obj from
        tensorObj (C := _root_.PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat))
          F.val G.val)) hFG) =
      toLinearEquiv (1 ⊗ₜ .mk F hF) * toLinearEquiv (1 ⊗ₜ .mk G hG)
  rank_eq : ∀ (F : X.Modules) (hF) (n : ℕ),
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (F.restrict U.ι ≅
      ∐ fun _ : Fin n => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    (DirectSum.decompose 𝒜 (toLinearEquiv (1 ⊗ₜ .mk F hF)) 0 : H) = n
  sub_one_mem : ∀ (L : X.Modules) (hL),
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (L.restrict U.ι ≅
      ∐ fun _ : Fin 1 => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    toLinearEquiv (1 ⊗ₜ .mk L hL) - 1 ∈ ⨆ k : ℕ, 𝒜 (2 * (k + 1))
  map_exp : ∀ (L : X.Modules) (hL),
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (L.restrict U.ι ≅
      ∐ fun _ : Fin 1 => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    toLinearEquiv (1 ⊗ₜ .mk L hL) = ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℂ)⁻¹ •
      (DirectSum.decompose 𝒜 (toLinearEquiv (1 ⊗ₜ .mk L hL)) 2 : H) ^ k)
  ori_point : ∀ (p : Spec (.of ℂ) ⟶ X) [IsClosedImmersion p] (h),
    ori (DirectSum.decompose 𝒜 (toLinearEquiv (1 ⊗ₜ .mk ((Scheme.Modules.pushforward p).obj
      (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)) h)) (2 * r)) = 1

attribute [instance] ChernCharacter.gradedAlgebra

variable {H : Type*} [CommRing H] [Algebra ℂ H] (ch : X.ChernCharacter H)

/-- The cohomological weight factor `v_M(g₁,g₂) = ch(ṽ_M(g₁,g₂)) ∈ H^•(V, ℂ)`.
See more: clay-harmonic-analysis-trace-formula, §24.6.
Catalogue: nt-def-cohomological-weight-factor-v-m-g1-g2-h-v-c. -/
def ChernCharacter.weightFactor : H :=
  ch.toLinearEquiv (T.weightFactor Γ Lb hL)

/-- The scalar weight factor `v_M(g₁,g₂) = ⟨λ, v_M(g₁,g₂)⟩`, `λ` the projection of `H^•(V, ℂ)` onto
its top degree `H^{2r}(V, ℂ) ≅ ℂ` (`ch.ori`), `r = ch.r = dim V = dim(A/A_G)`, all read from `ch`.
See more: clay-harmonic-analysis-trace-formula, §24.6, eq. (24.6.1).
Catalogue: nt-def-scalar-weight-factor-v-m-g1-g2-via-top-degree-projection. -/
def ChernCharacter.topDegreeWeightFactor : ℂ :=
  ch.ori (DirectSum.decompose ch.𝒜 (ch.weightFactor T Γ Lb hL) (2 * ch.r))

/-- The class `ch_M[𝓜] ∈ H^•(Y_M, ℂ)` of a line bundle, the Chern character of the sheaf:
`v_M(g) = ch_M[M_g]`, `v'_M(g) = ch_M[M'_g]`.
See more: clay-harmonic-analysis-trace-formula, §24.10, eq. (24.10.1)-(24.10.2).
Catalogue: nt-def-cohomology-classes-v-m-g-v-m-g-h-y-m-c. -/
def ChernCharacter.ofModule : H :=
  ch.toLinearEquiv (1 ⊗ₜ .mk Lb hL)

/-- The modified weight factor `ũ_A(g₁,g₂;µ) = EP(L(g₁,g₂;µ))`, the Euler characteristic on `V`.
See more: clay-harmonic-analysis-trace-formula, equation (23.1.2).
Catalogue: nt-def-modified-smoothed-weight-factor-a-for-the-local-trace-formul. -/
def EulerCharHom.smoothedWeightFactor {V : Over (Spec (.of ℂ))}
    [EnoughInjectives (SheafOfModules.{0} V.left.ringCatSheaf)] (EP : Scheme.EulerCharHom V)
    (Lb : V.left.Modules)
    (hL : SheafOfModules.IsQuasicoherent Lb ∧ SheafOfModules.IsFiniteType Lb) : ℤ :=
  EP.toHom (.mk Lb hL)

end AlgebraicGeometry.Scheme

namespace RootPairing.LeviWeylFan

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {L : Set ι}
  [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)]
  (F : P.LeviWeylFan L) [HasColimit (F.chartDiagram ℂ)]
  [∀ Y : Over (Spec (CommRingCat.of ℂ)), PreservesColimit (F.chartDiagramOver ℂ) (tensorLeft Y)]
  (E : EquivariantLineBundle (P.leviCenter L).X F.toricVariety) {Gp : Type*} [Group Gp]
  (Mₗ K : Subgroup Gp) (U : Set ι → Subgroup Gp)
  (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) (g : Gp)

/-- `E = M_g`: at each `P ∈ P(M)` (root set `Ψ`), `Z(M̂)` acts on the fibre at the fixed point of
the chart of `σ_Ψ` by `H_{P̄}(g)`, `P̄` the opposite parabolic (root set `-Ψ`).
See more: clay-harmonic-analysis-trace-formula, §24.10.
Catalogue: nt-def-the-line-bundles-m-g-and-m-g-on-y-m. -/
def IsOppositeHeightLineBundle : Prop :=
  ∀ Ψ : Set ι, (∃ b : P.Base, b.IsParabolicRootSet Ψ) →
    Ψ ∩ (fun i => P.reflectionPerm i i) ⁻¹' Ψ = L → F.HasFixedPointCharacter E Ψ
      (Mₗ.harishChandraMap (U ((fun i => P.reflectionPerm i i) ⁻¹' Ψ)) K H g)

/-- `E = M'_g`: at each `P ∈ P(M)` (root set `Ψ`), `Z(M̂)` acts on the fibre at the fixed point of
the chart of `σ_Ψ` by `-H_P(g)`.
See more: clay-harmonic-analysis-trace-formula, §24.10.
Catalogue: nt-def-the-line-bundles-m-g-and-m-g-on-y-m. -/
def IsNegHeightLineBundle : Prop :=
  ∀ Ψ : Set ι, (∃ b : P.Base, b.IsParabolicRootSet Ψ) →
    Ψ ∩ (fun i => P.reflectionPerm i i) ⁻¹' Ψ = L →
      F.HasFixedPointCharacter E Ψ (-Mₗ.harishChandraMap (U Ψ) K H g)

end RootPairing.LeviWeylFan

namespace MeasureTheory.QuotientHaarData

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedField F] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra F 𝔤] [Module.Finite F 𝔤]
  [MulAction G 𝔤] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

variable (F) in
/-- The `H^•(Y_M, ℂ)`-valued weighted orbital integral `J_X(f) = |D(X)|^{1/2} ∫_{A_M\G} f(g⁻¹Xg)
v(g) dġ`, `v = v_M` (`J_X`) or `v = v'_M` (`J'_X`), `μ` quotient Haar data on `A_M\G`, `D(X)` the
Weyl discriminant of `X` over the field `F` of `𝔤` (an explicit argument).
See more: clay-harmonic-analysis-trace-formula, §24.10, eq. (24.10.4)-(24.10.5).
Catalogue: nt-def-weighted-orbital-integral-2. -/
def cohomologicalWeightedOrbitalIntegral {A : Subgroup G} (μ : QuotientHaarData G A) (v : G → H)
    (X : 𝔤) (f : 𝔤 → ℂ) : H :=
  (√‖LieAlgebra.weylDiscriminant F X‖ : ℂ) • ∫ q, f (q.out⁻¹ • X) • v q.out ∂μ.quot

end MeasureTheory.QuotientHaarData
