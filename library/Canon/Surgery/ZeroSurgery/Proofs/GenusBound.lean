/-
Gabai's genus bound from a non-separating surface in zero surgery: the proof.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.Surgery.ZeroSurgery
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Manifold.ZeroSurgeryGenus.Proofs
import Canon.Surgery.ZeroSurgery.Statements

/-!
# The genus bound from a surface in zero surgery: proof

A non-separating closed orientable surface of genus `g` in the zero surgery on a knot bounds the
genus of the knot by `g`, carried over from the other part of the library's proof.
-/

noncomputable section

open Metric Set
open scoped Manifold

namespace Knot

/-- A non-separating closed orientable surface of genus `g` in the zero surgery on a knot bounds
the genus of the knot by `g`.

Route: the page cites Gabai, whose argument is carried out in
`Canon.exists_seifertGenus_le_of_nonseparating_surface_proved`: the knot is put in thin position
(`Canon.ThinPosition.exists_isThin`), which lets a sutured manifold hierarchy of its exterior
survive the filling (`Canon.Sutured.hasTautCap_of_isThin`). Departure: Gabai builds a taut foliation
of the surgery and quotes Thurston's theorem on its compact leaves; here no foliations are built,
and tautness of the sutured manifolds bounds the genus
(`Canon.IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap`). The surgery is zero surgery there on
the image of the knot (`Manifold3.IsDehnSurgery.exists_homeomorph_isZeroSurgery`), a locally flat
orientable surface in it is two-sided as it is orientable
(`TopManifold.IsProperSubmanifold.isTwoSided_of_isOrientableManifold`), and its Seifert surfaces
are Seifert surfaces (`genus_le_of_hasGenus`). -/
theorem genus_le_of_isDehnSurgery_of_isConnected_compl_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (g : ℕ) (S : Set W) (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hg : Surface.IsOfType S g 0 0) (hc : IsConnected Sᶜ) :
    genus K ≤ g := by
  obtain ⟨N, _, ⟨e⟩, -, hN⟩ := hW.exists_homeomorph_isZeroSurgery hT
  obtain ⟨k, hKk, hk⟩ := K.exists_knot_areAmbientIsotopic_carrier
  have hN' : Canon.IsZeroSurgery k.toPeriodOneKnot.1.sphereImage N :=
    Canon.IsRationalSurgery.of_areAmbientIsotopic hN hk
  obtain ⟨hM, hMo, -⟩ := hN'.closedOrientable
  have hQ : Canon.IsSurfaceOfType g 0 (e '' S) :=
    ((hg.of_homeomorph (e.image S)).isSurfaceOfType)
  have htwo : Canon.IsTwoSided (e '' S) :=
    (hS.image_homeomorph e).isTwoSided_of_isOrientableManifold hM hMo hQ.orientable
  have hns : IsConnected (e '' S)ᶜ := by
    rw [← Set.image_compl_eq e.bijective]
    exact hc.image e e.continuous.continuousOn
  obtain ⟨-, h⟩ := Canon.exists_seifertGenus_le_of_nonseparating_surface_proved K.carrier
    ⟨_, T.isTube_solidTorus, T.tubeCore_solidTorus⟩ N hN g (e '' S) hQ htwo hns
  obtain ⟨j, hj, hgen⟩ := h k.toPeriodOne rfl (Canon.AreAmbientIsotopic.symm hk)
  obtain ⟨F, hF⟩ := hgen.1
  rw [genus_eq_of_isotopic_sphere hKk, genus_toSphere]
  exact (genus_le_of_hasGenus F hF).trans hj

end Knot
