import Canon.FurtherTheory.KnotTriangulations
import Canon.StateIntegral.Basic
import Canon.StateIntegral.ComplexDilogarithm
import Canon.Hyperbolic.Volume
import Canon.Knot.Complement
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Manifold.Orientation.Sphere
import Canon.QuantumTeichmuller.KnotTriangulations
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Semiclassical asymptotics of state integrals: statements

The relation of the Andersen–Kashaev state integral of the figure-eight knot to the partition
function of a one-vertex H-triangulation, and the exponential decay of the integral as the quantum
parameter tends to zero.
-/

open Filter Topology MeasureTheory QuantumTeichmuller
open scoped Manifold

namespace StateIntegral

open Classical in

/-- **Volume asymptotics of the state integral of the figure-eight knot.** For `0 < b` write
`ℏ = (b + b⁻¹) ^ (-2)`. On `(0, 1]` this is a bijection onto `(0, 1/4]`, with `ℏ / b ^ 2 → 1`
at `0`, and `Φ_b` is meromorphic on the plane and unchanged by `b ↦ b⁻¹`. The integral `χ(0)` of `Φ_b(-y) / Φ_b(y)` over
`ℝ - iε`, which is `dilogRatioIntegral b ε` by `y = -x`, converges absolutely and does not
depend on `ε` in `(0, (b + b⁻¹) / 2)`. As `b → 0⁺` both `2π ℏ log |χ(0)|` and
`2π b ^ 2 log |χ(0)|` tend to minus the hyperbolic volume `2.02988…` of the complement of the
figure-eight knot in the 3-sphere.

The integral is tied to the partition function.  The triangulation `Y` by three tetrahedra,
`FurtherTheory.figureEightHTriangulation`, is a one-vertex H-triangulation of the pair.  It has
shapes whose weights come arbitrarily near to `0` on the knot and to `2π` on the other edges, and a
real polynomial `φ` of degree at most two in the dihedral angles, the same for all `b`, such that,
as the weights tend to these values,
`Φ_b((π - ω(K)) / (2πi√ℏ)) Z_ℏ(Y) exp (-i φ / ℏ)` tends to `exp (-iπ/12) χ(0)`.

Convention: 5_2 and part (1) are dropped, as the result's note allows; F_ℏ(Y) is the partition value, level 0; φ stands inside the limit, taken over shapes; K is smooth in the unit sphere of ℝ⁴, isotopic to the standard figure-eight, Y oriented as the sphere; limits in b at fixed 0 < ε < 1.

First proved or stated (we believe): Andersen, Kashaev (2011), A TQFT from quantum Teichmüller theory.
See more: andersen-kashaev-tqft-quantum-teichmuller p.12

Catalogue: qt-thm-w-volume-asymptotics-of-the-andersenkashaev-invari -/
theorem figureEight_volume_asymptotics
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    let hbar : ℝ → ℝ := fun b => ((b + b⁻¹) ^ 2)⁻¹
    let V : ℝ := (Hyperbolic.volume ↥K.complement).toReal
    Set.BijOn hbar (Set.Ioc 0 1) (Set.Ioc 0 (1 / 4)) ∧
    Tendsto (fun b => hbar b / b ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    (∀ (b : ℝ) (z : ℂ), 0 < b → Complex.faddeevPhi b⁻¹ z = Complex.faddeevPhi b z) ∧
    (∀ b : ℝ, 0 < b → Meromorphic (Complex.faddeevPhi b)) ∧
    (∀ b ε ε' : ℝ, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 → 0 < ε' → ε' < (b + b⁻¹) / 2 →
      Integrable (dilogRatioIntegrand b ε) ∧
        dilogRatioIntegral b ε = dilogRatioIntegral b ε') ∧
    (let Y : OrderedTriangulation := FurtherTheory.figureEightHTriangulation
      let e : Y.Edge := Y.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩
      Y.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) K e ∧
      ∃ φ : MvPolynomial (Y.Tet × Fin 3) ℝ, φ.totalDegree ≤ 2 ∧
        ∀ b ε : ℝ, 0 < b → b ≤ 1 → 0 < ε → ε < (b + b⁻¹) / 2 →
          let L : Filter Y.Shape := comap OrderedTriangulation.Shape.weight
            (𝓝 (Function.update (fun _ : Y.Edge => 2 * Real.pi) e 0))
          L.NeBot ∧ ∃ Z : Y.Shape → ℂ, (∀ᶠ α in L, α.HasPartitionValue (b : ℂ) (Z α)) ∧
            Tendsto (fun α => Complex.faddeevPhiC (b : ℂ)
                  (((Real.pi - α.weight e : ℝ) : ℂ) /
                    (2 * Real.pi * Complex.I * Real.sqrt (hbar b))) * Z α *
                Complex.exp (-(Complex.I *
                  (MvPolynomial.eval (fun s => α.angle s.1 s.2) φ : ℝ)) / hbar b))
              L (𝓝 (Complex.exp (-(Real.pi * Complex.I) / 12) * dilogRatioIntegral b ε))) ∧
    2.02988 < V ∧ V < 2.02989 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ᶠ b in 𝓝[>] 0, dilogRatioIntegral b ε ≠ 0) ∧
      Tendsto (fun b => 2 * Real.pi * hbar b * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) ∧
      Tendsto (fun b => 2 * Real.pi * b ^ 2 * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) := sorry

end StateIntegral
