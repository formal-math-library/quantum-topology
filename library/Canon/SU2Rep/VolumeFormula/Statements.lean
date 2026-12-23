/-
The symplectic volume of the SU(2) character variety of a closed surface: statement.
-/
import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.LiouvilleMeasure
import Canon.SU2Rep.TangentSpace
import Canon.SU2Rep.TraceCharts
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The volume of the moduli space of flat `SU(2)`-connections

The moduli space is the space of classes of representations of the fundamental group, and the
symplectic volume is the total mass of `SU2Rep.liouvilleMeasure`, normalised by
`ω ([a], [b]) = -(1 / 4π²) ∫ tr (a ∧ b)`, the normalisation of level one.
-/

namespace SU2Rep

/-- **Witten's volume formula for `SU(2)`.**  Let `S` be a closed connected oriented surface of
genus `g ≥ 2` and `M = Hom(π₁ S, SU(2)) / SU(2)`.  The irreducible classes form an open dense
subset, a smooth manifold of dimension `6g - 6` in the charts of trace functions, whose tangent
space at the class of `ρ` is the twisted first cohomology `H¹(π₁ S; su(2)_{Ad ρ})`, of dimension
`6g - 6`, by sending a crossed homomorphism to its deformation; the reducible classes have measure
zero, and
the total mass of the Liouville measure `ω^(3g-3) / (3g-3)!` is the finite number
`2 ζ(2g-2) / (2π²)^(g-1)`.

Catalogue: qt-thm-w-symplectic-volume-of-the-su-2-character-variety
Convention: the sentence on c₁ of the level-one prequantum bundle only names the normalisation, fixed by the formula for ω (note); no bundle is asserted. ζ at `2g - 2 ≥ 2` is written as a real part; `|ω ^ n|` forgets the orientation; the tangent space `H¹(Σ; ad A)` is `H¹(π₁ Σ; su(2))`.
First proved or stated (we believe): Witten (1991), On quantum gauge theories in two dimensions. -/
theorem liouvilleMeasure_univ_eq_zeta {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    [MeasurableSpace (RepSpace (FundamentalGroup S x))]
    [BorelSpace (RepSpace (FundamentalGroup S x))] :
    IsOpen (irreducibleLocus (FundamentalGroup S x)) ∧
      Dense (irreducibleLocus (FundamentalGroup S x)) ∧
      (∃ _ : HasTraceCharts (FundamentalGroup S x) (6 * g - 6),
        ∀ ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ, IsIrreducible ρ →
          ∃ (y : irreducibleLocus (FundamentalGroup S x))
            (Φ : FirstCohomology ρ ≃ₗ[ℝ] TangentSpace (modelWithCornersSelf ℝ
              (EuclideanSpace ℝ (Fin (6 * g - 6)))) y),
            IsTangentMap y Φ) ∧
      (∀ ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        IsIrreducible ρ → h1 ρ = 6 * g - 6) ∧
      liouvilleMeasure g (FundamentalGroup S x) (irreducibleLocus (FundamentalGroup S x))ᶜ = 0 ∧
      liouvilleMeasure g (FundamentalGroup S x) Set.univ =
        ENNReal.ofReal (2 * (riemannZeta ((2 * g - 2 : ℕ) : ℂ)).re /
          (2 * Real.pi ^ 2) ^ (g - 1)) :=
  sorry

end SU2Rep
