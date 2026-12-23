import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassHom
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepInvariant
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SliceInvariant

/-!
# Isotopy invariance of state sums of classes

The state sum of classes of a compatible cutting is constant along admissible steps at bands with
the cuts as zero lines and takes the same value on the elementary slices at these bands. So it is an
invariant of isotopy.

## Main results

* `Canon.SurfaceGluing.IsCompatible.classSum_eq_of_isIsotopic`: isotopic tangles have equal
  state sums of classes.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SurfaceGluing.IsCompatible

open Skein

variable {S : MarkedSurface} {R : Type*} [CommRing R] {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {u : Rˣ}

/-- **Isotopy invariance**: state sums of classes over a compatible cutting agree on isotopic
tangles. -/
theorem classSum_eq_of_isIsotopic (h : G.IsCompatible T Tp π)
    {α α' : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}
    (hi : α.IsIsotopic α') (hβ : G.IsPreimage α.toTangle β) (hβ' : G.IsPreimage α'.toTangle β') :
    G.classSum u α β = G.classSum u α' β' := by
  obtain ⟨b, hb, hzero, hiff, hstep⟩ := h.exists_bands_isStepInvariant (u := u)
  have hslice : IsSliceInvariant b (G.classValue u) :=
    isSliceInvariant_classValue hb (mem_offCut_of_cutBands hzero)
      (fun c x hx hoff => hoff c ((hzero c).subset hx))
      (fun k x y hs hp hc => h.eq_of_sameBoundaryEdge hs hp hc)
  obtain ⟨ρ, hρ, -⟩ := existsUnique_classHom_of_isZeroLevelInvariant hb
    (fun α hα => (hiff α.toTangle).1 hα) (mem_offCut_of_cutBands hzero)
    (fun α β hβ => (hiff α.toTangle).2 ⟨β, hβ⟩)
    (isZeroLevelInvariant_of_isSliceInvariant hstep hslice)
  rw [← hρ α β hβ, ← hρ α' β' hβ', StatedSkeinAlgebra.mk_eq_of_isIsotopic hi]

end Canon.SurfaceGluing.IsCompatible

end
