/-
The Thurston norm of the zero surgery on a knot in the 3-sphere: proof.
-/
import Canon.Bridge.Proofs.Knot.GenusZeroUnknot
import Canon.Bridge.Proofs.Knot.SeifertPosition
import Canon.Bridge.Proofs.Surgery.CappedFlat
import Canon.Bridge.Proofs.Surgery.CappedNorm
import Canon.Surgery.ZeroSurgery.Statements

/-!
# The Thurston norm of the zero surgery

The statements about capped-off Seifert surfaces are proved for a surgery in the lowest universe
and carried to any other along a homeomorphism.

## Main results

* `Knot.thurstonNorm_eq_of_isDehnSurgery_proved`
-/

noncomputable section

open Set Topology Metric AlgebraicTopology
open scoped Manifold

namespace Knot

/-- The Thurston norm of zero surgery on a knot is read off a capped-off Seifert surface of least
genus, which generates the second homology.

Route: the second homology is infinite cyclic
(`Canon.IsZeroSurgery.nonempty_singularHomology_two_equiv`), and a Seifert surface of least genus is
capped off (`Manifold3.IsDehnSurgery.exists_isCappedOff`) to a surface that generates it, by its
degree over the meridian disc (`Canon.IsCappedOffSurface.zmultiples_eq_top`). Its norm is least by
the genus bound for non-separating surfaces
(`Canon.exists_seifertGenus_le_of_nonseparating_surface_proved`), which bounds the complexity of
every surface in a non-zero class (`Canon.IsZeroSurgery.le_of_hasThurstonComplexity`). A knot of
genus zero is the unknot (`Knot.isotopicB_unknot_toSphere_of_genus_eq_zero`), and homeomorphisms
carry everything to the universe of `W`.
Departure: the source extends a taut foliation of the complement, with the Seifert surface as a
leaf, over the surgery and applies Thurston's theorem that compact leaves of such foliations have
the least norm. No foliation is used: a knot in thin position (`Canon.ThinPosition.exists_isThin`)
has a taut cap, by tautness pulled back along a sutured hierarchy
(`Canon.Sutured.hasTautCap_of_isThin`), and in place of Thurston's theorem a taut cap bounds the
genus of non-separating surfaces (`Canon.IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap`). -/
theorem thurstonNorm_eq_of_isDehnSurgery_proved.{u}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type u) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] ℤ) ∧
      (∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 ∧
          Manifold3.IsCappedOff T F S) ∧
      ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
        IsSeifertSurface K F → Surface.IsOfType F (genus K) 1 0 →
        Manifold3.IsCappedOff T F S →
          TopManifold.IsProperSubmanifold 3 2 S ∧ Surface.IsOfType S (genus K) 0 0 ∧
            (∃ α, AlgebraicTopology.IsSurfaceClass S α) ∧
              ∀ α, AlgebraicTopology.IsSurfaceClass S α →
                (∀ β, ∃ m : ℤ, β = m • α) ∧
                  (∃ c : ℕ, Surface.HasChiMinus S c ∧ Manifold3.thurstonNorm α = c) ∧
                    Manifold3.thurstonNorm α = ((2 * genus K - 2 : ℕ) : ℕ∞) ∧
                      (¬ K.IsotopicB unknot.toSphere →
                        2 * (genus K : ℕ∞) = Manifold3.thurstonNorm α + 2) := by
  obtain ⟨N, _, ⟨e⟩, hWN, hN⟩ := hW.exists_homeomorph_isZeroSurgery hT
  let h₂ := singularHomologyCongr ℤ e 2
  refine ⟨?_, hW.exists_isCappedOff hT, fun F S _ hg hcap => ?_⟩
  · obtain ⟨f⟩ := hN.nonempty_singularHomology_two_equiv
    exact ⟨h₂.trans ((otherHomologyEquiv 2 N).trans f.toIntLinearEquiv)⟩
  obtain ⟨_⟩ := hWN.nonempty_chartedSpace
  obtain ⟨_, _⟩ := hWN.compactSpace_and_t2Space
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hint : Canon.manifoldInterior 3 N = univ :=
    Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hcapN := hcap.image_of_homeomorph e
  have hSN := hcapN.isProperSubmanifold hint
  have hgN := hcapN.isOfType_closed hint hg
  have hS : TopManifold.IsProperSubmanifold 3 2 S := by
    simpa [image_image] using hSN.image_homeomorph e.symm
  have hgS : Surface.IsOfType S (genus K) 0 0 := hgN.of_homeomorph (e.image S).symm
  refine ⟨hS, hgS, ?_, fun α hα => ?_⟩
  · obtain ⟨a, ha⟩ := exists_isSurfaceClass_of_isOfType hgN
    exact ⟨h₂.symm a, (isSurfaceClass_image_iff e).1 ((h₂.apply_symm_apply a).symm ▸ ha)⟩
  have hαN : IsSurfaceClass (e '' S) (h₂ α) := hα.of_homeomorph e
  obtain ⟨hgen, hnorm⟩ := hcapN.thurstonNorm_eq hN hSN hgN hαN
  replace hnorm := (Manifold3.thurstonNorm_singularHomologyCongr e α).symm.trans hnorm
  refine ⟨fun β => ?_, ⟨_, hgS.hasChiMinus_closed, hnorm⟩, hnorm, fun hK => ?_⟩
  · obtain ⟨m, hm⟩ := hgen (h₂ β)
    exact ⟨m, h₂.injective (hm.trans (map_zsmul h₂ m α).symm)⟩
  · rw [hnorm]
    have := mt (isotopicB_unknot_toSphere_of_genus_eq_zero K) hK
    exact_mod_cast (by omega : 2 * genus K = 2 * genus K - 2 + 2)

end Knot
