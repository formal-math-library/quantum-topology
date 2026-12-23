import Canon.FurtherTheory.KnotTriangulations
import Canon.Hyperbolic.Volume
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.SmallTwistKnots
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.StateIntegral.ComplexDilogarithm
import Canon.TuraevViro.IdealTriangulation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The semiclassical limit of the Andersen–Kashaev invariant of `5_2`

* `QuantumTeichmuller.semiclassicalLimit_fiveTwo`: one function `J` gives the partition functions
  of the ideal triangulations of the complement of the knot `5_2` and of an H-triangulation of the
  knot, and decays at the rate of the hyperbolic volume of the complement.
-/

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology Real ContDiff

namespace QuantumTeichmuller

open OrderedTriangulation

open Classical in
/-- **The semiclassical limit of the Andersen–Kashaev invariant of the knot `5_2`.**  For a knot `K`
of this type in the 3-sphere there is a smooth function `J(ℏ, x)` of `ℏ > 0` and real `x` such that,
for every `ℏ = (b + b⁻¹) ^ (-2) > 0`, where `b` is positive or on the unit circle with `re b > 0`:

1. For every ideal triangulation `X` of the complement of `K` that has fully balanced shapes there
   are a gauge invariant linear function `l` and a real polynomial `p` of degree at most two of the
   dihedral angles such that every fully balanced shape has the partition function
   `Z = exp (i p/ℏ) ∫ J(ℏ, x) exp (-x l/√ℏ) dx`.
2. `Y`, by four tetrahedra, is a one-vertex H-triangulation of the 3-sphere with `K`.  There are
   shapes whose weights come arbitrarily near to `0` on the knot and to `2π` on the other edges, and
   for some real polynomial `p` of degree at most two of the dihedral angles
   `Φ_b((π - ω(K))/(2πi√ℏ)) Z exp (-i p/ℏ)` tends to `exp (-iπ/12) J(ℏ, 0)` as the weights tend to
   these values.
3. `2πℏ log |J(ℏ, 0)|` tends to minus the hyperbolic volume of the complement as `ℏ → 0⁺`.

First proved or stated (we believe): Andersen, Kashaev (2011), A TQFT from quantum Teichmüller theory.
See more: andersen-kashaev-tqft-quantum-teichmuller p.12
Catalogue: qt-thm-w-semiclassical-limit-of-the-andersenkashaev-invar
Convention: `l` and `p` are in the angles alone and serve every `ℏ`, as in the source, which writes its powers out; the 3-sphere has the orientation of `Y`, so `K` may be `5_2` or its mirror image, one knot in the table; every `X` is oriented alike and cuts a compact complement into truncated tetrahedra. -/
theorem semiclassicalLimit_fiveTwo
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (J : ℝ → ℝ → ℂ),
      let ħ : ℂ → ℝ := fun b => ((b + b⁻¹).re ^ 2)⁻¹
      let Y : OrderedTriangulation := FurtherTheory.fiveTwoHTriangulation
      let e : Y.Edge := Y.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩
      let L : Filter Y.Shape := comap Shape.weight
        (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ (X : OrderedTriangulation) (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
        K.IsCompactComplement S → T.IsIdeal → X.IsTriangulationOf o T φ →
        (∃ α : X.Shape, α.IsFullyBalanced) →
        ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
          X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
          ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
            Integrable (fun x : ℝ => J (ħ b) x * Real.exp (-(x * l α.angle) / Real.sqrt (ħ b))) ∧
            α.HasPartitionValue b
              (Complex.exp (Complex.I *
                  (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ b) *
                ∫ x : ℝ, J (ħ b) x * Real.exp (-(x * l α.angle) / Real.sqrt (ħ b)))) ∧
      Y.IsOneVertexHTriangulation o K e ∧ L.NeBot ∧
      (∃ p : MvPolynomial (Y.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
        ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
          ∃ Z : Y.Shape → ℂ, (∀ᶠ α in L, α.HasPartitionValue b (Z α)) ∧
            Tendsto (fun α => Complex.faddeevPhiC b
                  (((π - α.weight e : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt (ħ b))) * Z α *
                Complex.exp (-(Complex.I *
                  (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ)) / ħ b))
              L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * J (ħ b) 0))) ∧
      Tendsto (fun h : ℝ => 2 * π * h * Real.log ‖J h 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) :=
  sorry

end QuantumTeichmuller

end
