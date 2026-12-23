/-
Peripheral classes and indices of carried triangulations.
-/
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.ThreeDIndex.Index
import Canon.ThreeDIndex.PeripheralClass

/-!
# Peripheral classes and indices along a homeomorphism

A triangulation carried along a homeomorphism has the same peripheral classes and the same index at
each of them.

## Main results

* `SpineCalculus.isPeripheralIndex_mapHomeo_iff`
-/

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  (T : GluedTetrahedra M) (f : M ≃ₜ N)

/-- **The index of a carried triangulation** at a peripheral class is that of the triangulation. -/
theorem isPeripheralIndex_mapHomeo_iff (x : T.PeripheralHomology) (I : LaurentSeries ℤ) :
    (T.mapHomeo f).IsPeripheralIndex x I ↔ T.IsPeripheralIndex x I := by
  constructor <;> rintro ⟨⟨γ, hγ, hx⟩, h⟩
  · exact ⟨⟨⟨γ.arcs, γ.arcs_self, γ.arcs_ideal, γ.sign_perm, γ.glue⟩, hγ, hx⟩, fun δ hδ hδx =>
      h ⟨δ.arcs, δ.arcs_self, δ.arcs_ideal, δ.sign_perm, δ.glue⟩ hδ hδx⟩
  · exact ⟨⟨⟨γ.arcs, γ.arcs_self, γ.arcs_ideal, γ.sign_perm, γ.glue⟩, hγ, hx⟩, fun δ hδ hδx =>
      h ⟨δ.arcs, δ.arcs_self, δ.arcs_ideal, δ.sign_perm, δ.glue⟩ hδ hδx⟩

end SpineCalculus
