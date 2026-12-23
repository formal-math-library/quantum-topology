/-
The hyperelliptic class of a surface of genus two lies in the kernels of the quantum SU(2)
representations in degree zero.
-/
import Canon.Bridge.Proofs.Surface.HyperellipticCentre
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.FlatSections
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Teichmuller
import Canon.QuantumRep.SUn.Representation.Proofs.Setting

/-!
# The hyperelliptic class in the kernels for `(g, n, d) = (2, 2, 0)`

A closed oriented surface of genus two is the standard one, so the transported half turn inverts
a system at every point and is, up to isotopy, every hyperelliptic diffeomorphism.  The
automorphisms it induces therefore fix the moduli space of flat `SU(2)` connections, and with it
the flat sections of every level.

## Main results

* `QuantumRep.SUn.mem_moduliKernel_of_isHyperellipticInvolution`: hyperelliptic classes act
  trivially on the moduli space.
* `QuantumRep.SUn.pair_subset_iInter_ker`: `{1, H}` is in the kernels of all levels.
-/

open FlatConnection FurtherNotions.ClosedSurface QuantisationTheory.HyperellipticKernel
open Surface.Hyperelliptic
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S 2)

/-- A hyperelliptic class has a representative that inverts a system at every point. -/
theorem exists_invertsSystemAt_of_isHyperellipticInvolution
    {H : Surface.Mod Sg.orientation (∅ : Set S)} (hH : Surface.IsHyperellipticInvolution Sg H) :
    ∃ τ : Surface.diffeoGroup Sg.orientation (∅ : Set S),
      (QuotientGroup.mk τ : Surface.Mod Sg.orientation (∅ : Set S)) = H ∧
        ∀ x, InvertsSystemAt (τ : S ≃ₜ S) x := by
  obtain ⟨τ, hτ, hne, hinv⟩ := exists_isHyperellipticDiffeo_invertsSystemAt Sg
  refine ⟨τ, ?_, hinv⟩
  obtain ⟨hordH, hgenH⟩ := (Sg.center_mod.2 (Or.inr rfl)).2 H hH
  obtain ⟨-, hgen⟩ := (Sg.center_mod.2 (Or.inr rfl)).2 _ ⟨τ, hτ, rfl⟩
  have hmem : (QuotientGroup.mk τ : Surface.Mod Sg.orientation (∅ : Set S)) ∈
      Subgroup.zpowers H := by
    rw [← hgenH, hgen]
    exact Subgroup.mem_zpowers _
  obtain ⟨k, e⟩ := Subgroup.mem_zpowers_iff.1 hmem
  rw [← zpow_mod_orderOf, hordH] at e
  rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp only [Nat.cast_ofNat, hk] at e
  · exact absurd (e.symm.trans (zpow_zero H)) hne
  · rw [← e, zpow_one]

/-- **Hyperelliptic classes act trivially on the moduli space for `(g, n, d) = (2, 2, 0)`.** -/
theorem mem_moduliKernel_of_isHyperellipticInvolution {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    (hμ : MarkingPreservesOrientation Sg.orientation μ)
    {H : Surface.Mod Sg.orientation (∅ : Set S)} (hH : Surface.IsHyperellipticInvolution Sg H) :
    H ∈ moduliKernel Sg μ 2 (0 : ZMod 2) := by
  have : PathConnectedSpace S := Sg.isOfType.pathConnectedSpace
  obtain ⟨τ, hτ, hinv⟩ := exists_invertsSystemAt_of_isHyperellipticInvolution Sg hH
  obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p H
  obtain ⟨α, hα⟩ := exists_inducesExtensionAut Sg two_pos hμ φ
  obtain ⟨f, f₀, hf, hfφ, hfH⟩ := id hφ
  subst hfφ
  refine ⟨_, hφ, α, hα, smul_moduli_eq_self_of_induces hα ?_⟩
  have hiso := Surface.Mod.mk_eq_mk_iff.1 (hfH.trans hτ.symm)
  rw [hf] at hiso
  obtain ⟨K⟩ := hiso.homotopic
  exact invertsSystemAt_of_homotopy K (PathConnectedSpace.somePath _ _) (hinv _)

/-- **The identity and the hyperelliptic class are in the kernel of every level.** -/
theorem pair_subset_iInter_ker {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    {hμ : MarkingPreservesOrientation Sg.orientation μ}
    {H : Surface.Mod Sg.orientation (∅ : Set S)} (hH : Surface.IsHyperellipticInvolution Sg H)
    (Q : QuantumModuli 2 2 (0 : ZMod 2)) {hg : 2 ≤ 2} {hn : 1 ≤ 2}
    (u : ℕ+ → (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
      (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({x : Q.Total // Q.proj x ∈ irreducibleModuli 2 2 (0 : ZMod 2)} → ℂ) →ₗ[ℂ]
        ({x : Q.Total // Q.proj x ∈ irreducibleModuli 2 2 (0 : ZMod 2)} → ℂ))
    (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k))
    (ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (u k) (hu k)))
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k)) :
    {1, H} ⊆ ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
      ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} :=
  Set.insert_subset (Set.mem_iInter.2 fun _ => ⟨1, one_mem _, 1, 1, rfl, rfl, rfl⟩)
    (Set.singleton_subset_iff.2 (LowDimensionalTopology.SUn.moduliKernel_subset_iInter_of_two_le le_rfl Q u
      hu ρ hρ (mem_moduliKernel_of_isHyperellipticInvolution Sg hμ hH)))

end QuantumRep.SUn

end
