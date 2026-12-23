/-
The proof of the asymptotic faithfulness of the quantum SU(n) representations.
-/
import Canon.Lemmas.QuantisationTheory.ClosedSurfaceKernel
import Canon.QuantumRep.SUn.Representation.Proofs.FlatBundles
import Canon.QuantumRep.SUn.Representation.Proofs.ModuliKernelValue
import Canon.QuantumRep.SUn.Representation.Statements

/-!
# Asymptotic faithfulness of the quantum `SU(n)` representations: proof

The mapping classes in the kernels of all levels are those that act trivially on the moduli space:
only the identity, and in the case `(g, n, d) = (2, 2, 0)` also the hyperelliptic involution.

For `d = 0` the quantum representations are those of the mapping class group of the closed surface:
`FurtherTheory.Faithful.exists_isQuantumRepresentation_closed`.

## Main results

* `QuantumRep.SUn.iInter_ker_quantumRepresentation_eq_proved`: the intersection of the kernels.
-/

open FlatConnection FurtherTheory.Faithful FurtherNotions.ClosedSurface
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn

/-- **Theorem 1**: the intersection of the kernels of the quantum representations.

Route: as in the source from Theorem 7, in the form `FurtherTheory.Faithful.iInter_ker_eq`, and from
the classes that act trivially on the moduli space, `QuantumRep.SUn.moduliKernel_eq_singleton` and
`QuantumRep.SUn.moduliKernel_eq_pair`.  Hitchin's projectively flat connection is in
`FurtherTheory.Faithful.hasFlatVerlindeBundles`.  Departures: the source proves Theorem 7 with
Toeplitz operators, which are asymptotically flat (its Theorem 6) and whose norms are given by
Bordemann, Meinrenken and Schlichenmaier (its Theorem 4); neither is used.  Here sections of high
level concentrate near a point, and averages or maxima over flat sections hardly move along
Teichmüller space, so that a map which fixes the flat sections moves no point
(`FurtherTheory.Faithful.detectsMaps_of_coprime_or`).
And the source quotes the classes that act trivially, or sees them through flat `SL(n, ℂ)`
connections and Teichmüller space.  Here an automorphism that keeps the traces of the holonomies is
inner, up to the hyperelliptic involution (`LowDimensionalTopology.SUn.exists_conj_or_hyperelliptic`), and a
class that induces an inner one is trivial by Baer's theorem
(`Surface.IsOfType.isotopicThrough_one_of_conj`).  In genus two, for `n = 2`, the hyperelliptic
involution acts trivially if `d = 0`
(`QuantumRep.SUn.mem_moduliKernel_of_isHyperellipticInvolution`) and moves a point if `d = 1`
(`QuantumRep.SUn.exists_smul_ne_of_invertedWord`). -/
theorem iInter_ker_quantumRepresentation_eq_proved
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
        (∀ α : SurfaceGroupExtension.centreAut g,
          Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
        (∀ k h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
        (∀ k : ℕ+, ∃ u, Q.IsProjectiveHitchinConnection k u) ∧
        (∀ (k : ℕ+) (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
          (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
            ∃ T, Q.IsCovariantConstant k u hu.toIsHitchinOperator T ∧ T h = s) ∧
          (∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
            Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
              Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ T)) ∧
          ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg (one_le_two.trans hn) hμ hu ρ) ∧
        ∀ (u : ℕ+ → _) (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)) (ρ : ∀ _ : ℕ+, _),
          ∀ hρ : ∀ k,
            Q.IsQuantumRepresentation k (u k) Sg μ hg (one_le_two.trans hn) hμ (hu k) (ρ k)
              subset_rfl,
          ((g = 2 ∧ n = 2 ∧ d = 0) →
            (∃ H, Surface.IsHyperellipticInvolution Sg H) ∧
            ∀ H, Surface.IsHyperellipticInvolution Sg H → orderOf H = 2 ∧
              ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
                ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} = {1, H}) ∧
          (¬(g = 2 ∧ n = 2 ∧ d = 0) → Q.IsAsymptoticallyFaithful Sg μ hρ) := by
  have hg0 : 0 < g := two_pos.trans_le hg
  refine ⟨exists_markingPreservesOrientation Sg hg0 p q, exists_forgetsTo Sg p,
    exists_isAmple hg hn hd, fun μ hμ => ⟨exists_inducesExtensionAut Sg hg0 hμ, fun Q _ => ?_⟩⟩
  have hQ := hasFlatVerlindeBundles hd Q
  have hD := detectsMaps_of_coprime_or hd Q
  refine ⟨hQ.nonempty_lift, hQ.finiteDimensional,
    hQ.exists_isProjectiveHitchinConnection,
    fun k u hu => ⟨fun h hh s hs hne => ?_,
      fun α Ψ T hT => hQ.isFlatSection_translate hu.hasHeatLaws Ψ hT,
      hQ.exists_isQuantumRepresentation hu hg _ hμ⟩, fun u hu ρ hρ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hTh, -⟩ := hQ.hasSmoothFlatSections hu.hasHeatLaws h hh s hs hne
    exact ⟨T, hT, hTh⟩
  · obtain ⟨hH, hord⟩ := hyperelliptic_genus_two Sg h.1
    refine ⟨hH, fun H hH' => ⟨hord H hH', (iInter_ker_eq hD hn hρ).trans ?_⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact moduliKernel_eq_pair Sg hμ hH'
  · intro φ₀ hφ₀
    by_contra! hk
    exact hφ₀ ((((iInter_ker_eq hD hn hρ).trans (moduliKernel_eq_singleton Sg hg hn h)).subset
      (Set.mem_iInter.2 fun k => (hk k).imp fun _ hφ => ⟨hφ.2, hφ.1⟩)))

end QuantumRep.SUn

end
