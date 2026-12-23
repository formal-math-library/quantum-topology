import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Parametrization
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationFamily
import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The hyperbolic Dehn surgery theorem for generalised coefficients: proofs
-/

noncomputable section

namespace Canon

open UpperHalfSpace3 OnePoint Topology
open scoped MatrixGroups unitInterval

/-- All generalised coefficients near `(∞, …, ∞)` are those of deformed structures.

Route: Thurston's scheme, a smooth space of holonomies near the complete one with the meridians'
complex lengths as coordinates and developing maps for them
(`IsCuspData.exists_deformedStructures`), their coefficients
(`CoefficientMap.exists_coefficientChart`), and completion at coprime coefficients
(`IsHoroballTruncationBy.exists_nhds_forall_isCompletedBy`,
`IsHoroballTruncationBy.exists_isDehnFillingWithPrimitiveCoefficients`); departures: the dimension
of the space of holonomies comes from the `L²` vanishing theorem for infinitesimal deformations
(`IsCoreCover.exists_eq_sub_adjoint`) and the inverse function theorem on cocycles of a cover of the
core (`CoreCover.exists_moduli`), not from counting equations and Mostow rigidity. -/
theorem exists_nhds_admitsDeformedStructure_proved {ι : Type} [Finite ι] [Nonempty ι] {M : Type}
    [TopologicalSpace M] {e : ι → Torus → M}
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hM : IsHoroballTruncationBy Γ g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, hM.isEmbedding.continuous.comp continuous_subtype_val⟩) :
    ∃ U ∈ 𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ))), ∀ d ∈ U, AdmitsDeformedStructure e φ d := by
  obtain ⟨W, hW, hd⟩ := hM.exists_nhds_forall_isCompletedBy φ hφ
  exact ⟨W, hW, fun d hdW => (hd d hdW).1⟩

/- The statement is read with the instances that `Canon.Manifold.Hyperbolic.Deformation.Statements`
finds, which come through the normed field `ℂ`; the analysis imported here would give others, equal
by definition but not in form. -/
attribute [local instance 2000] NormedField.toNormedCommRing InnerProductSpace.toNormedSpace
  Pi.normedSpace
attribute [local instance 2100] Real.normedCommRing

/-- The deformed structures near the complete one are parametrised analytically by the complex
lengths of the meridians and by their coefficients.

Route: the space of holonomies near the complete one is a complex-analytic manifold with the
traces of the meridians as coordinates and each deformed cusp has an analytic normal form
(`IsCuspData.exists_deformedStructures`), and the coefficients are a chart near `(∞, …, ∞)`
(`CoefficientMap.exists_coefficientChart`), as put together in
`IsHoroballTruncationBy.exists_parametrization_of_family`; departure: smoothness and the
coordinates come from the `L²` vanishing theorem for infinitesimal deformations
(`IsCoreCover.exists_eq_sub_adjoint`). -/
theorem exists_analytic_parametrization_proved {ι : Type} [Fintype ι] {M : Type}
    [TopologicalSpace M]
    {e : ι → Torus → M} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g₀ : ι → SL(2, ℂ)}
    {h₀ : ι → ℝ} {a₀ b₀ : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hM : IsHoroballTruncationBy Γ g₀ h₀ a₀ b₀ j e)
    (hΓ : ∀ γ : Γ, ∃ B : SL(2, ℂ), ∀ p : UpperHalfSpace3, γ • p = B • p)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, hM.isEmbedding.continuous.comp continuous_subtype_val⟩)
    (m l : ι → Γ) (hml : ∀ i, IsPeripheralPair e φ i (m i) (l i)) :
    ∃ (U : Set (ι → ℂ)) (F : (ι → ℂ) → HyperbolicDevelopingPair Γ)
      (A : (ι → ℂ) → Γ → SL(2, ℂ)) (v : (ι → ℂ) → ι → ℂ)
      (c : (ι → ℂ) → ι → OnePoint (ℝ × ℝ)) (P : (ι → ℂ) → ι → ℝ × ℝ)
      (g : (ι → OnePoint (ℝ × ℝ)) → ι → ℂ),
      IsOpen U ∧ (0 : ι → ℂ) ∈ U ∧
      (∀ u ∈ U, ∀ i, ∃ u' ∈ U, u' i = -u i ∧ v u' i = -v u i ∧ ∀ j ≠ i, u' j = u j) ∧
      (F 0).developingMap = id ∧
      ContinuousOn (fun x : (ι → ℂ) × UpperHalfSpace3 => (F x.1).developingMap x.2)
        (U ×ˢ Set.univ) ∧
      (∀ u ∈ U, ∀ γ p, (F u).holonomy γ p = A u γ • p) ∧
      (∀ γ a b, AnalyticOnNhd ℂ (fun u => A u γ a b) U) ∧
      v 0 = 0 ∧ AnalyticOnNhd ℂ v U ∧
      (∀ u ∈ U, ∀ i,
        HasComplexLengths ((F u).holonomy (m i)) ((F u).holonomy (l i)) (u i) (v u i) ∧
        HasSurgeryCoefficient e φ (F u) i (m i) (l i) (u i) (v u i) (c u i) ∧
        (u i = 0 → c u i = ∞) ∧
        (u i ≠ 0 → c u i = (P u i : OnePoint (ℝ × ℝ)) ∧
          ∀ p q : ℝ, (p : ℂ) * u i + (q : ℂ) * v u i = 2 * Real.pi * Complex.I →
            (p, q) = P u i)) ∧
      (∀ i, AnalyticOnNhd ℝ (fun u => P u i) (U ∩ {u | u i ≠ 0})) ∧
      IsOpenEmbedding (fun u : U => c u) ∧ (∀ u ∈ U, g (c u) = u) ∧
      (∀ γ a b, ContinuousOn (fun d => A (g d) γ a b) (c '' U) ∧
        AnalyticOnNhd ℝ (fun d : ι → ℝ × ℝ => A (g fun i => (d i : OnePoint (ℝ × ℝ))) γ a b)
          {d | (fun i => (d i : OnePoint (ℝ × ℝ))) ∈ c '' U}) ∧
      (∀ u ∈ U, ∀ d : ι → PrimitiveSurgeryCoefficient, (∀ i, c u i = (d i).toReal) →
        ∀ (N : Type) [TopologicalSpace N] (jN : C(M, N))
          (f : {i : ι // (d i).isSome} → SolidTorus → N),
          IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
              (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN f →
            ∃ k : C(manifoldInterior 3 M, N), IsCompletedBy φ (F u) k ∧
              (jN.restrict (manifoldInterior 3 M)).HomotopicWith k
                fun g => Set.range g ⊆ Set.range k) ∧
      (∀ u ∈ U, ∀ u' ∈ U,
        (∃ h : SL(2, ℂ), ∀ γ p, (F u').holonomy γ (h • p) = h • (F u).holonomy γ p) ↔
          ∀ i, u' i = u i ∨ u' i = -u i) ∧
      ∃ S : Finset (Γ × UpperHalfSpace3), ∃ ε > (0 : ℝ),
        ∀ ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
          (∀ x ∈ S, dist (ρ x.1 x.2) (x.1.1 x.2) < ε) →
          ∃ u ∈ U, ∃ h : SL(2, ℂ), ∀ γ p, ρ γ (h • p) = h • (F u).holonomy γ p := by
  have hh : ∀ i, h₀ i ≤ ‖b₀ i‖ * (h₀ i / ‖b₀ i‖) := fun i =>
    (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (hM.meridian_ne_zero i))).ge
  obtain ⟨K, ρ, U₀, ε, F, k, T, -, -, hε, -, -, hρ, htr, hF, hhol, hT, hKan, hlen, hsym, hrig⟩ :=
    (hM.isCuspData hh).exists_deformedStructures hM.isUniformizingGroup
      (CoreCover.actsLinearly_complex (Γ := Γ) fun γ => by
        obtain ⟨B, hB⟩ := hΓ γ
        exact ⟨B, IsometryEquiv.ext hB⟩)
  exact hM.exists_parametrization_of_family hΓ φ hφ m l hml hh hε hρ htr hF hhol hT hKan hlen
    hsym hrig

end Canon

end
