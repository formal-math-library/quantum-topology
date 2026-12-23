/-
The quantum representations of the mapping class group of the closed surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.Detection

/-!
# The quantum representations of the mapping class group of the closed surface

For `d = 0` the pushes of the puncture act trivially on the moduli space and on Teichmüller space.
So the quantum representation of the classes fixing the puncture is one of the mapping class group
of the closed surface.

## Main results

* `FurtherTheory.Faithful.exists_isQuantumRepresentation_closed`: the representation for `d = 0`.
-/

open SharedLemmasB.ForgottenPoint FlatConnection FurtherNotions.ClosedSurface QuantumRep.SUn
  StableMappingClass
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
  {hμ : MarkingPreservesOrientation Sg.orientation μ} {Q : QuantumModuli g n (0 : ZMod n)} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {hu : Q.IsProjectiveHitchinConnection k u}
  {ρ : Surface.Mod Sg.orientation ({p} : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hu)}

/-- **The pushes of the puncture act trivially** in degree zero: a class over the identity of the
closed surface is in the kernel of the quantum representation. -/
theorem ker_forgetMarked_le_ker (hn2 : 2 ≤ n)
    (hρ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ) :
    (forgetMarked Sg.orientation {p}).ker ≤ ρ.ker := by
  intro φ hφ
  obtain ⟨m, hl⟩ := exists_liesOver Sg hg μ
  obtain ⟨α, hα, -⟩ := hρ.2.1 φ
  have hM := Marking.smul_eq_self_of_forgetsTo_one hl
    ((forgetsTo_iff φ 1).2 hφ) hα (n := n)
  exact LowDimensionalTopology.SUn.mem_ker_of_fixes Q hρ hα hM fun h hh =>
    LowDimensionalTopology.SUn.sameMarkedStructure_comp_of_fixes hg hn2 α hM hh

/-- **The quantum representation of the mapping class group of the closed surface**, in degree zero:
that of the classes fixing the puncture factors through it. -/
theorem exists_isQuantumRepresentation_closed (hn2 : 2 ≤ n)
    (hρ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ) :
    ∃ ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hu),
      Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ₀ (Set.empty_subset _) ∧
        ∀ φ φ₀, ForgetsTo φ φ₀ → ρ φ = ρ₀ φ₀ := by
  have hs : Function.Surjective (forgetMarked Sg.orientation {p}) := fun φ₀ =>
    (exists_forgetsTo Sg p φ₀).imp fun φ => (forgetsTo_iff φ φ₀).1
  let ρ₀ := (forgetMarked Sg.orientation {p}).liftOfSurjective hs
    ⟨ρ, ker_forgetMarked_le_ker hn2 hρ⟩
  have e : ρ₀.comp (forgetMarked Sg.orientation {p}) = ρ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨ρ₀, isQuantumRepresentation_empty_iff.2 (e.symm ▸ hρ), fun φ φ₀ h => ?_⟩
  rw [← (forgetsTo_iff φ φ₀).1 h, ← e]
  rfl

end FurtherTheory.Faithful

end
