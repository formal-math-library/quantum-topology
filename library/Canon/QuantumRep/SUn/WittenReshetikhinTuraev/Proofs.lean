/-
The geometric quantisations of the moduli of flat SU(N)-connections give the SU(N) theory of
Witten, Reshetikhin and Turaev: proof.
-/
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.ClosedIso
import Canon.QuantumRep.SUn.Laszlo.Proofs
import Canon.QuantumRep.SUn.Representation.Proofs.ClosedRepresentation
import Canon.QuantumRep.SUn.Representation.Proofs.Markings
import Canon.QuantumRep.SUn.WittenReshetikhinTuraev.Statements

/-!
# Geometric quantisation and the skein theory of `SU(N)`: proof

The identification of theta functions with vacua carries Hitchin's connection to that of the vacua,
whose flat sections over the curves of a surface are the space of the surface in the skein theory.

* `QuantumRep.SUn.exists_projectiveEquiv_skeinTheory_proved`
-/

open BordismB CategoryTheory DGGPR FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection
  LaszloTransport MonoidalCategory QuantisationTheory.SkeinFunctor
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace QuantumRep.SUn

/-- **Geometric quantisation gives the `SU(N)` theory of Witten, Reshetikhin and Turaev.**

Route: the source's, a corollary of two theorems.  The isomorphism of the skein theory with the
modular functor of the vacua (`FarTopology.ConformalBlocks.exists_isomorphism_skein_vacua_proved`)
makes the space of the surface the flat sections of the vacua
(`LaszloTransport.exists_sectionEquiv`).  Laszlo's theorem
(`isWZWHorizontal_thetaIdentification_proved`) carries these to the flat sections of Hitchin's
connection (`LaszloTransport.exists_isEquivariantProjectiveIso_closed`).  Two points that the source
leaves to the reader are proved: the theories exist (`LaszloTransport.nonempty_theory`), and the
mapping classes act alike on both sides, as one reads off a smooth uniformisation of the surface
(`LaszloTransport.exists_markedUniformisation`). -/
theorem exists_projectiveEquiv_skeinTheory_proved (N g : ℕ) (k : ℕ+) (hN : 2 ≤ N) (hg : 2 ≤ g)
    (X : BordismB.ExtendedSurface) (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (p : X.surface.carrier) (q : ({p}ᶜ : Set X.surface.carrier))
    (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + (k : ℕ))))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + (k : ℕ))))) :
    let H := TensorCat.additiveCompletion (Homfly.SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (Homfly.SUNSkeinCategory.twist x s)
    let Sg : Surface.ClosedOriented X.surface.carrier g := ⟨-X.surface.orientation, hX⟩
    let S₀ : DecoratedSurface H := ⟨X, ∅, Set.finite_empty, Set.injOn_empty _⟩
    (∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ) ∧
    TensorCat.IsModular ℂ θ ∧ (∃ Q : QuantumModuli g N 0, Q.IsAmple) ∧
    ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ)
      (Q : QuantumModuli g N 0), Q.IsAmple →
      (∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
      (∃ (u : (SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ) →
            (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
              ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
                ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ))
          (hu : Q.IsProjectiveHitchinConnection k u) (ρ : _),
        Q.IsQuantumRepresentation k u Sg μ hg (le_trans one_le_two hN) hμ hu ρ
          (Set.empty_subset _)) ∧
      ∀ (u : (SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ) →
            (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
              ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
                ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ))
          (hu : Q.IsProjectiveHitchinConnection k u) (ρ : _),
        Q.IsQuantumRepresentation k u Sg μ hg (le_trans one_le_two hN) hμ hu ρ
            (Set.empty_subset _) →
        ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
          (∃ (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
            (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
            (m : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
            (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
            ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η) ∧
          ∀ (obj : DecoratedSurface H → ModuleCat.{0} ℂ)
            (map : ∀ {S T : DecoratedSurface H}, DecoratedCobordism S T → (obj S ⟶ obj T))
            (m : ∀ S T : DecoratedSurface H, obj S ⊗ obj T ≅ obj (S.sum T))
            (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
            ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η →
            FiniteDimensional ℂ (obj S₀) ∧
            ∃ a : Surface.Mod Sg.orientation (∅ : Set X.surface.carrier) →*
                LinearEquiv.ProjGenLinGroup ℂ (obj S₀),
              (∀ (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.surface.carrier)
                (hf : f.toHomeomorph ∈
                  Surface.diffeoGroup Sg.orientation (∅ : Set X.surface.carrier)),
                (∃ M : DecoratedCobordism S₀ S₀, M.IsMappingCylinder f) ∧
                ∀ M : DecoratedCobordism S₀ S₀, M.IsMappingCylinder f →
                  ∃ A : obj S₀ ≃ₗ[ℂ] obj S₀, A.toLinearMap = (map M).hom ∧
                    a (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk A) ∧
              ∃ e : ℙ ℂ (obj S₀) ≃ Q.FlatProjectiveSection k u hu, ∀ h hh,
                IsEquivariantProjectiveIso
                  (fun y (w : Q.verlindeFibre k h hh) => Q.IsValueAt k u hu h y w) a ρ e := by
  have hrow := isWZWHorizontal_thetaIdentification_proved g N hg hN k
  obtain rfl : s = levelParameter N k := Units.ext hs
  obtain rfl : x = levelFraming N k := Units.ext hx
  intro H θ Sg S₀
  have hmod : TensorCat.IsModular ℂ θ := isModular_levelTwist hN k.pos
  refine ⟨exists_markingPreservesOrientation (Sg := Sg) (by omega) p q, hmod, hrow.1,
    fun μ hμ Q hA => ?_⟩
  have hQ := LaszloRoute.hasFlatVerlindeBundles hN Q
  obtain ⟨hid, ⟨u₀, hu₀⟩, hW⟩ := hrow.2 Q hA
  refine ⟨hQ.finiteDimensional k, ?_, fun u hu ρ hρ D hD => ⟨?_, fun obj map m η hT => ?_⟩⟩
  · obtain ⟨ρ, hρ⟩ := hQ.exists_isQuantumRepresentation hu₀ hg (le_trans one_le_two hN) hμ
    obtain ⟨ρ₀, hρ₀, -⟩ := exists_isQuantumRepresentation_closed hN hρ
    exact ⟨u₀, hu₀, ρ₀, hρ₀⟩
  · obtain ⟨Z⟩ := nonempty_theory hmod hD
    exact ⟨Z.obj, Z.map, Z.μ, Z.unit, Z.isGraphTQFT⟩
  · choose e he huniq using hid
    exact exists_isEquivariantProjectiveIso_closed hg hD ⟨obj, map, m, η, hT⟩ (X := S₀) hX rfl hμ hQ
      hu he huniq ((hW u hu).2 e he) hρ

end QuantumRep.SUn

end
