import Canon.Skein.CharacterVariety.Relative.GroupValuedMomentMap
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open Set unitInterval
open CategoryTheory MvPolynomial
open Matrix.SpecialLinearGroup
open scoped TensorProduct MatrixGroups

attribute [local instance 100]
  LieRing.ofAssociativeRing

namespace Kauffman

-- Model spaces and underlying surfaces: first the target, then the source of the moment map.
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

-- The marked surface carrying the character variety, with its thickening oriented.
variable {S : ArcMarkedSurface 𝓝 F}
  [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation
    (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F × Icc (-1 : ℝ) 1)}

-- The marked surface whose corner arc is transported.
variable {M : ArcMarkedSurface 𝓝' F'}
  [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  {oM : ManifoldOrientation
    (𝓝'.prod (modelWithCornersEuclideanHalfSpace 1))
    (F' × Icc (-1 : ℝ) 1)}

variable {a : S.Edge} {b : M.Edge}
  (μ : QuantumMomentMapAt S o ℂ 1 M oM 1 a)
  (α : M.Tangle)
  (hα : α.IsCornerArc oM b b ∧ α.IsOfLiftType oM .d)
  (χ : relativeCharacterVariety S o)

/-- `µ(χ) ∈ SL₂¹` (entry `a = 0`) exactly when `χ` kills the bad arc `µ_q(α_{-+})`: the bad-arcs
strata are `Xⁱ = µ⁻¹(SL₂ⁱ)`.
Catalogue: qt-con-group-valued-quasi-hamiltonian-moment-map. -/
theorem groupValuedMomentMap_zero_zero_eq_zero_iff :
    groupValuedMomentMap μ α hα χ 0 0 = 0 ↔
      χ.1 (μ.toAlgHom
        (StatedSkeinAlgebra.arcClass M oM ℂ 1 α (-1) 1)) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    simpa [stsMatrix, groupValuedMomentMap,
      ComplementaryLemmas.cMatrixInvMul_eq, arcMatrix] using h

/-- `det µ(χ) = χ(µ_q(α₋₋ α₊₊ − α₋₊ α₊₋))`: `µ` is `χ ∘ µ_q` applied entrywise to `N`, so
`µ(χ) ∈ SL₂` reduces to the determinant relation of `O_q[SL₂]` at `A = +1`.
Catalogue: qt-con-group-valued-quasi-hamiltonian-moment-map. -/
theorem groupValuedMomentMap_det :
    Matrix.det (groupValuedMomentMap μ α hα χ) =
      χ.1 (μ.toAlgHom
        (StatedSkeinAlgebra.arcClass M oM ℂ 1 α (-1) (-1) *
            StatedSkeinAlgebra.arcClass M oM ℂ 1 α 1 1 -
          StatedSkeinAlgebra.arcClass M oM ℂ 1 α (-1) 1 *
            StatedSkeinAlgebra.arcClass M oM ℂ 1 α 1 (-1))) := by
  have mult := χ.2.2
  -- Expand the value on the quantum determinant first, and the matrix determinant last.
  rw [map_sub, map_mul, map_mul, map_sub, mult, mult, Matrix.det_fin_two]
  simp only [stsMatrix, groupValuedMomentMap, map_neg,
    ComplementaryLemmas.cMatrixInvMul_eq, arcMatrix,
    Units.val_one, one_pow, one_smul,
    Matrix.of_apply, Matrix.map_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val']
  ring

end Kauffman
