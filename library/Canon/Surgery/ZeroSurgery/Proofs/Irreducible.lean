import Canon.Bridge.Proofs.Surgery.ZeroSurgeryIrreducible
import Canon.Surgery.ZeroSurgery.Statements

/-!
# Irreducibility of zero surgery on a knot: proof

## Main results

* `Knot.isIrreducible_of_isDehnSurgery_proved`
-/

noncomputable section

open Metric Set
open scoped Manifold

namespace Knot

/-- Zero surgery on a non-trivial knot is irreducible: every locally flat sphere in it bounds a
ball and separates.

Route: not Gabai's sutured manifolds and taut foliations but thin position and the graphs of
Gordon and Luecke, in `Canon.isIrreducible_zeroSurgery_proved`; a knot is non-trivial as a subset
(`Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere`), a locally flat sphere is two-sided as it
is simply connected (`TopManifold.isTwoSided_of_isProperSubmanifold_sphere`), and a sphere that
bounds a ball separates (`Schoenflies.not_isPreconnected_compl_of_ball`). -/
theorem isIrreducible_of_isDehnSurgery_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB unknot.toSphere) (T : Tube K) (hT : T.IsZeroFramed)
    (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    Manifold3.IsIrreducible W ∧
      ∀ S : Set W, TopManifold.IsProperSubmanifold 3 2 S → Surface.IsOfType S 0 0 0 →
        Manifold3.BoundsBall S ∧ ¬ IsConnected Sᶜ := by
  have hirr := hW.isIrreducible_other hT hK
  refine ⟨hirr.toManifold3, fun S hS hg => ?_⟩
  obtain ⟨_⟩ := hW.nonempty_chartedSpace
  obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
  have := hirr.1.secondCountable
  have hM := Canon.manifoldInterior_eq_univ_of_chartedSpace (M := W) (n := 3)
  obtain ⟨φ⟩ := hg.nonempty_homeomorph_sphere
  exact ⟨hirr.toManifold3.boundsBall_of_isTwoSided
      (TopManifold.isTwoSided_of_isProperSubmanifold_sphere hM hS hg).toManifold3 φ,
    hirr.toManifold3.not_isConnected_compl_sphere hM hS hg⟩

end Knot
