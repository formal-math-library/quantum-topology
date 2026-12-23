/-
Peripheral systems of oriented knots in Euclidean 3-space: proof.
-/
import Canon.Lemmas.Port.Compare.PeripheralSystem
import Canon.Lemmas.Knot.OrientedAmbientStereographic
import Canon.Lemmas.Knot.PeripheralStereographic
import Canon.Port.PeripheralSystem.Statements

/-!
# The peripheral system classifies oriented knots of `ℝ³`: proof

## Main results

* `Canon.Port.orientedAmbientIsotopic_iff_peripheralSystem_proved`
-/

open Set Metric

namespace Canon.Port

-- keep the instances on `ℂ` of the statement, which has fewer imports
attribute [local instance 2000] NormedField.toNormedCommRing

/-- The peripheral system classifies oriented knots of `ℝ³`; proved.

Route: Waldhausen's theorem, which the published proof applies to the knot exteriors, is used as
`Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral'` for the images of the knots in
the 3-sphere; there it is the rigidity `Port.Chartwise.isPeripherallyRigid_of_discsRetreat` of the
exteriors. Departure: the point at infinity is added and removed; the knot groups and their
peripheral elements are compared by `Knot.IsTube.exists_mulEquiv_stereoInv` and the isotopies by
`Knot.orientedAmbientIsotopic_stereoInv_iff`. -/
theorem orientedAmbientIsotopic_iff_peripheralSystem_proved
    (K K' : Set (EuclideanSpace ℝ (Fin 3)))
    (ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3))
    (hν : Knot.IsTube K ν) (hν' : Knot.IsTube K' ν')
    (hor : Knot.PreservesOrientation (Knot.stereoInv ∘ ν))
    (hor' : Knot.PreservesOrientation (Knot.stereoInv ∘ ν')) (p p' : Circle × Circle) :
    (Knot.OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) ↔
      ∃ (φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'))
        (g : FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p')),
        φ (hν.meridian p) = g * hν'.meridian p' * g⁻¹ ∧
          φ (hν.longitude p) = g * hν'.longitude p' * g⁻¹) ∧
      ∀ φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'),
        φ (hν.meridian p) = hν'.meridian p' → φ (hν.longitude p) = hν'.longitude p' →
          Knot.OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) := by
  have hs := hν.comp_stereoInv
  have hs' := hν'.comp_stereoInv
  obtain ⟨e, hem, hel⟩ := hν.exists_mulEquiv_stereoInv p
  obtain ⟨e', hem', hel'⟩ := hν'.exists_mulEquiv_stereoInv p'
  obtain ⟨hiff, hex⟩ := Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral'
    hs hs' hor hor' p p'
  have hrange : Set.range (Knot.stereoInv ∘ fun z : Circle => ν' (z, 0)) = Knot.stereoInv '' K' := by
    rw [Set.range_comp, ← hν'.2.1]
    congr 1
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩, fun ⟨⟨z, w⟩, hw, hx⟩ => ⟨z, by
      have hw0 : w = 0 := Subtype.ext hw
      rw [← hx, hw0]⟩⟩
  have hiso := Knot.orientedAmbientIsotopic_stereoInv_iff (γ := fun z => ν (z, 0))
    (γ' := fun z => ν' (z, 0)) (hν'.1.continuous.comp (by fun_prop))
    (hrange ▸ hν'.isPathConnected_compl_stereoInv.2.isConnected.isPreconnected)
  refine ⟨hiso.symm.trans (hiff.trans ⟨fun ⟨φ, g, h1, h2⟩ => ?_, fun ⟨φ, g, h1, h2⟩ => ?_⟩),
    fun φ h1 h2 => hiso.1 (hex ((e.symm.trans φ).trans e') ?_ ?_)⟩
  · refine ⟨(e.trans φ).trans e'.symm, e'.symm g, ?_, ?_⟩ <;>
      simp only [MulEquiv.trans_apply, hem, hel, h1, h2, map_mul, map_inv, ← hem', ← hel',
        MulEquiv.symm_apply_apply]
  · refine ⟨(e.symm.trans φ).trans e', e' g, ?_, ?_⟩ <;>
      simp only [MulEquiv.trans_apply, ← hem, ← hel, h1, h2, map_mul, map_inv, hem', hel',
        MulEquiv.symm_apply_apply]
  · simp only [MulEquiv.trans_apply, ← hem, MulEquiv.symm_apply_apply, h1, hem']
  · simp only [MulEquiv.trans_apply, ← hel, MulEquiv.symm_apply_apply, h2, hel']

end Canon.Port
