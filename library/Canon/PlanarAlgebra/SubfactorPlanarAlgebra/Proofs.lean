import Canon.PlanarAlgebra.SubfactorPlanarAlgebra.Statements
import Canon.PlanarAlgebra.Trace.Proofs.Extremal
import Canon.Subfactor.Extremal.Proofs.TowerPlanar
import Canon.Lemmas.JonesPlanar.TowerTransport

/-!
# Proof: every subfactor planar algebra comes from an extremal subfactor

The subfactor is the one of the reconstruction theorem, which is extremal, so its tower has a
planar algebra; the identification of the relative commutants with the given planar algebra
carries one structure to the other.
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- **Every subfactor planar algebra comes from an extremal subfactor** (Jones, Planar algebras I,
Theorem 4.3.1).

Route: the source obtains the subfactor from Theorem 3.1 of Popa's axiomatization of the lattices
of higher relative commutants; departure: the subfactor, the maps `Ω` and (i)–(iv) are those of
`PlanarAlgebraB.exists_jonesTower_of_isCStar_proved`, built by the method of Guionnet, Jones and
Shlyakhtenko, in the strengthened form `PlanarAlgebraB.exists_extremal_jonesTower_of_isCStar`
(extremality from the two values of the first Jones projection, adjoints from the representation).
The planar algebra of the tower is Theorem 4.2.1 in the form
`Subfactor.exists_isTowerPlanarAlgebra_of_isExtremal`.  That `Ω` respects all tangles, which the
source reads off the uniqueness clause of 4.2.1, is
`Subfactor.IsTowerPlanarAlgebra.map_toFun_relabel`: products, inclusions, the tangles `E i` and
the two closures generate all tangles (Proposition 1.14,
`PlanarAlgebraB.TangleB.IsClosedFamily.mem`). -/
theorem exists_extremal_subfactor_of_isSubfactorPlanarAlgebra_proved {L : ℕ → Type u}
    {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hΦ : Φ.IsSubfactorPlanarAlgebra) (δ : ℝ) (hδ : 0 < δ)
    (hloop : ∀ s : Bool, Φ.loopParameter s = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (inclT : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) inclT)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃⋆ₐ[ℂ] P i),
      IsExtremal N M ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      IsJonesTower N M T e tr ∧
      -- (i)
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      -- (ii)
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.normalizedTrace i (Ω i x) = tr x) ∧
      -- (iii)
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      -- (iv)
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      -- the planar algebra of the subfactor, isomorphic to the given one through `Ω`
      IsTowerPlanarAlgebra N M δ T e tr Ψ ∧
      Φ.IsPlanarHom Ψ fun i => (Ω i).symm.toAlgEquiv.toLinearMap := by
  obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, Ω, hJ, hext, hstar, hincl, htr, hstraight,
      hjones, hindex, hcap, hclose⟩ :=
    exists_extremal_jonesTower_of_isCStar Φ hΦ.isSpherical hΦ.isCStar δ hδ (hloop false)
  obtain ⟨inclT, Ψ, hΨ, -⟩ := exists_isTowerPlanarAlgebra_of_isExtremal hext hδ hindex hJ
  refine ⟨H, inferInstance, inferInstance, inferInstance, N, M, B, inferInstance, inferInstance,
    inferInstance, inferInstance, T, e, tr, inclT, Ψ,
    fun i => StarAlgEquiv.ofAlgEquiv (Ω i) (hstar i), hext, hindex, hJ, hincl, htr, hstraight,
    hjones, hΨ, fun k x => (hΨ.2.2.1 k x).1, fun k S => ?_⟩
  show (Ω k).symm (Φ.toFun k (MonoidAlgebra.of ℂ _ S)) = _
  rw [← hΨ.map_toFun_relabel hJ.isAlgebraic hδ.ne' hincl hjones (fun i => (hcap i).2)
    (fun i => (hclose i).2) k S, AlgEquiv.symm_apply_apply]
  rfl

end PlanarAlgebraB
