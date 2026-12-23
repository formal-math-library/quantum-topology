import Canon.Lemmas.FurtherTheory.IdealExterior.Proofs.FiveTwo
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Proofs.FiveTwo
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Mirror
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs.Shapes
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs.SourceTriangulations
import Canon.QuantumTeichmuller.SemiclassicalLimit.Statements

/-!
# The semiclassical limit of `5₂` for the triangulations of Andersen and Kashaev

The one-vertex H-triangulation and the ideal triangulation of Andersen and Kashaev are those of the
pair of the 3-sphere and the knot `5₂` and of its complement, and the partition functions of both
come from one function that decays at the rate of the hyperbolic volume.

`QuantumTeichmuller.semiclassicalLimit_fiveTwo` claims the same of every ideal triangulation of the
complement, which is not proved here.

## Main results

* `QuantumTeichmuller.semiclassicalLimit_fiveTwoTriangulation`
-/

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology Real ContDiff

namespace FurtherTheory.FiveTwo

open QuantumTeichmuller TriangulationSigns

/-- Any two tetrahedra of the H-triangulation are linked by glued sides. -/
theorem isLinked_fiveTwoHTriangulation : IsLinked fiveTwoHTriangulation := by
  have h : ∀ t u : Fin 4, ∃ i, (fiveTwoHTriangulation.partner (t, i)).1 = u ∨
      ∃ j, (fiveTwoHTriangulation.partner
        ((fiveTwoHTriangulation.partner (t, i)).1, j)).1 = u := by
    unfold fiveTwoHTriangulation
    decide
  intro t u
  obtain ⟨i, h | ⟨j, h⟩⟩ := h t u
  · exact .single ⟨i, h⟩
  · exact .tail (.single ⟨i, rfl⟩) ⟨j, h⟩

/-- The H-triangulation is one of the sphere, with one of its orientations, and the knot. -/
theorem exists_isOneVertexHTriangulation
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) :
    ∃ o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      fiveTwoHTriangulation.IsOneVertexHTriangulation o K
        (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩) := by
  rcases isOneVertexHTriangulation_or_reverse isLinked_fiveTwoHTriangulation
    (isGluedPair_fiveTwo hK) (Manifold.sphereOrientation 3) with h | ⟨T, φ, hT, hv⟩
  · exact ⟨_, h⟩
  · exact ⟨_, T, φ, isTriangulationOf_neg hT, hv⟩

end FurtherTheory.FiveTwo

namespace QuantumTeichmuller

open OrderedTriangulation FurtherTheory.FiveTwo

-- As in the statement, the class of the sphere is not found by way of `minSmoothness`.
attribute [local instance 100] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 in
open Classical in
/-- **The semiclassical limit of the Andersen–Kashaev invariant of the knot `5₂`**, for the ideal
triangulation and the H-triangulation that Andersen and Kashaev compute with.

Route: the H-triangulation is reached from the triangulation of the 3-sphere that a braid of the
knot gives by a chain of moves that is checked by computation, and the ideal triangulation from it by
collapsing the edge of the knot; the partition functions are the integrals of Andersen and Kashaev
(`QuantisationTheory.FiveTwo.semiclassicalLimit_signedWaveFunction`), whose decay is found by steepest
descent. -/
theorem semiclassicalLimit_fiveTwoTriangulation
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (J : ℝ → ℝ → ℂ),
      let ħ : ℂ → ℝ := fun b => ((b + b⁻¹).re ^ 2)⁻¹
      let X : OrderedTriangulation := FurtherTheory.fiveTwoTriangulation
      let Y : OrderedTriangulation := FurtherTheory.fiveTwoHTriangulation
      let e : Y.Edge := Y.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩
      let L : Filter Y.Shape := comap Shape.weight
        (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∃ (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
        K.IsCompactComplement S ∧ T.IsIdeal ∧ X.IsTriangulationOf o T φ) ∧
      (∃ α : X.Shape, α.IsFullyBalanced) ∧
      (∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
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
      (∀ᶠ h in 𝓝[>] (0 : ℝ), J h 0 ≠ 0) ∧
      Tendsto (fun h : ℝ => 2 * π * h * Real.log ‖J h 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  obtain ⟨o, hY⟩ := exists_isOneVertexHTriangulation hK
  obtain ⟨hJ, hH, hne, hlim⟩ :=
    QuantisationTheory.FiveTwo.semiclassicalLimit_signedWaveFunction hK 1
  have hX₀ : QuantisationTheory.FiveTwo.IsIdealTriangulation FurtherTheory.fiveTwoTriangulation
      (Equiv.refl (Fin 3)) 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hY₀ : QuantisationTheory.FiveTwo.IsHTriangulation FurtherTheory.fiveTwoHTriangulation
      (Equiv.refl (Fin 4)) 1 := ⟨rfl, fun k => by fin_cases k <;> rfl, fun _ _ => rfl⟩
  refine ⟨o, QuantisationTheory.FiveTwo.signedWaveFunction 1, hJ,
    FurtherTheory.exists_ideal_fiveTwo hY,
    (exists_isFullyBalanced hX₀ (u := 0) (by simp [Real.pi_pos])).imp fun _ h => h.1,
    ?_, hY, neBot_comap_weight hY₀, ?_, hne, hlim⟩
  · obtain ⟨p, hp, h⟩ := hX₀.exists_partitionValue
    refine ⟨_, p, hX₀.isGaugeInvariant, hp, fun b hb him α hα => ?_⟩
    simp only [QuantisationTheory.FiveTwo.signedWaveFunction_eq ⟨hb, him⟩]
    exact h b ⟨hb, him⟩ α hα
  obtain ⟨p, hp, h⟩ := hH _ _ hY₀
  refine ⟨p, hp, fun b hb him => ?_⟩
  obtain ⟨Z, hZ, hlim⟩ := h b hb him
  exact ⟨Z, Eventually.of_forall hZ, hlim⟩

end QuantumTeichmuller

end
