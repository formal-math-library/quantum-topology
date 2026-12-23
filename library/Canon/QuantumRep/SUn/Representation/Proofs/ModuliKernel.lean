/-
The mapping classes in all kernels of the quantum SU(n) representations: proof.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Symplectomorphism
import Canon.Lemmas.QuantisationTheory.ClosedSurfaceKernel
import Canon.QuantumRep.SUn.Representation.Proofs.FlatBundles
import Canon.QuantumRep.SUn.Representation.Proofs.Markings
import Canon.QuantumRep.SUn.Representation.Statements

/-!
# The kernels of the quantum `SU(n)` representations and the moduli space: proof

The flat sections of the projectivised Verlinde bundles detect the maps of the moduli space, so a
mapping class is in the kernels of all levels exactly when it acts trivially there.

## Main results

* `QuantumRep.SUn.iInter_ker_quantumRepresentation_eq_moduliKernel_proved`: the classes in all
  kernels are those that act trivially on the moduli space.
-/

open FlatConnection FurtherTheory.Faithful FurtherNotions.ClosedSurface
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn

/-- **Theorem 7**: a mapping class acts as a scalar at every level exactly when it acts trivially on
the moduli space.

Route: a mapping class acts on the moduli space by a symplectomorphism
(`FurtherTheory.Faithful.exists_isSymplectomorphism`) and lifts to the prequantum line bundle
(`FurtherTheory.Faithful.nonempty_bundleLift_smul`,
`FurtherTheory.Faithful.nonempty_bundleLift_smul_genusTwo`).  The projectively flat connection of
Hitchin and of Axelrod, Della Pietra and Witten is
`FurtherTheory.Faithful.exists_isProjectivelyFlat_of_coprime` and
`FurtherTheory.Faithful.hasFlatVerlindeBundles_genusTwo`.  Departures: Theorems 4 to 6 of the
source, on norms and products of Toeplitz operators and on their asymptotic flatness, are not used,
nor is the growth of the ranks.  In their place sections with peaks
(`FurtherTheory.Faithful.hasPeaks_of_coprime`, by the spectral gap
`FurtherTheory.Faithful.PositiveLine.exists_mul_integral_inner_le` of the `∂̄`-Laplacian) are
compared through averages of functions along flat sections
(`FurtherTheory.Faithful.detectsMaps_of_coprime`), and for `(g, n, d) = (2, 2, 0)`, where the Kähler
form is singular at the reducible classes, through the largest values of their norms with weights
(`FurtherTheory.Faithful.HasSlowMaxima.detectsMaps`).  The converse, for which the source gives no
argument, is `LowDimensionalTopology.SUn.mem_ker_of_fixes`. -/
theorem iInter_ker_quantumRepresentation_eq_moduliKernel_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    {n : ℕ} (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (p : S) (q : ({p}ᶜ : Set S)) :
    (∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ) ∧
    (∀ φ₀ : Surface.Mod Sg.orientation (∅ : Set S),
      ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ φ₀) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ),
      (∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
        ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) ∧
      ∀ Q : QuantumModuli g n d, Q.IsAmple →
        (haveI := Fact.mk hg
         ∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
          IsHomeomorph (fun x : SpecialUnitaryModuli g n d => α • x) ∧
          ∃ f : irreducibleModuli g n d → irreducibleModuli g n d, (∀ m, (f m).1 = α • m.1) ∧
            FurtherTheory.IsSymplectomorphism (I := 𝓡 (2 * ((n ^ 2 - 1) * (g - 1))))
              (I' := 𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (atiyahBottForm n d) (atiyahBottForm n d) f) ∧
        (∀ α : SurfaceGroupExtension.centreAut g,
          Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
        (∀ k h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
        (∀ k : ℕ+, ∃ u, Q.IsProjectiveHitchinConnection k u) ∧
        (∀ (k : ℕ+) (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
          ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg (one_le_two.trans hn) hμ hu ρ) ∧
        ∀ (u : ℕ+ → _) (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)) (ρ : ∀ _ : ℕ+, _),
          (∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg (one_le_two.trans hn) hμ (hu k) (ρ k)) →
            (∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
              (φ ∈ ⨅ k, (ρ k).ker ↔ ∀ x : SpecialUnitaryModuli g n d, α • x = x)) ∧
            (∀ φ₀, (∃ φ ∈ ⨅ k, (ρ k).ker, ForgetsTo φ φ₀) ↔ φ₀ ∈ moduliKernel Sg μ n d) ∧
            ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
                ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} =
              moduliKernel Sg μ n d := by
  have hg0 : 0 < g := two_pos.trans_le hg
  refine ⟨exists_markingPreservesOrientation Sg hg0 p q, exists_forgetsTo Sg p,
    exists_isAmple hg hn hd, fun μ hμ => ⟨exists_inducesExtensionAut Sg hg0 hμ, fun Q _ => ?_⟩⟩
  have hQ := hasFlatVerlindeBundles hd Q
  have hD := detectsMaps_of_coprime_or hd Q
  haveI := Fact.mk hg
  exact ⟨fun _ α _ => exists_isSymplectomorphism α, hQ.nonempty_lift, hQ.finiteDimensional,
    hQ.exists_isProjectiveHitchinConnection,
    fun _ _ hu => hQ.exists_isQuantumRepresentation hu hg _ hμ, fun _ _ _ hρ =>
      ⟨fun _ _ => mem_iInf_ker_iff hD hn hρ, exists_mem_iInf_ker_iff hD hn hρ,
        iInter_ker_eq hD hn hρ⟩⟩

end QuantumRep.SUn

end
