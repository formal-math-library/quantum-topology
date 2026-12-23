import Canon.Skein.CharacterVariety.Relative
import Canon.Skein.Stated.QuantumModuli.MomentMap

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup LieAlgebra.SpecialLinear
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  (k : Type*) [Field k]

namespace Kauffman

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)}
  {M : ArcMarkedSurface 𝓝' F'} [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  {oM : ManifoldOrientation (𝓝'.prod (modelWithCornersEuclideanHalfSpace 1))
    (F' × Icc (-1 : ℝ) 1)}

/-- `µ : X(Σ) → SL₂^STS`, `µ(χ) = χ(µ_{+1}(N))`, `N = C⁻¹M(α)` in `O_q[SL₂^STS] = S_A(m₁)`, `µ_q`
induced by `i : m₁ → Σ`.
See more: korinman-stated-skein-survey, §4.3, prose before Theorem 4.23.
Catalogue: qt-con-group-valued-quasi-hamiltonian-moment-map. -/
def groupValuedMomentMap {a : S.Edge} {b : M.Edge} (μ : QuantumMomentMapAt S o ℂ 1 M oM 1 a)
    (α : M.Tangle) (hα : α.IsCornerArc oM b b ∧ α.IsOfLiftType oM .d)
    (χ : relativeCharacterVariety S o) : Matrix (Fin 2) (Fin 2) ℂ :=
  (stsMatrix M oM ℂ 1 μ.model α hα).map fun x => χ.1 (μ.toAlgHom x)

end Kauffman
