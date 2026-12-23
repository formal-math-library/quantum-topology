import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.TangleGeneral.Values.Proofs.Extension.Pair
import Canon.TangleGeneral.Values.Proofs.Mirror.Plane

/-!
# Old data with a unit extend uniquely, read backwards

The configuration of a birth on the other side of a minimum is the reflection of that of a
cancelling pair.  So in a plane maps out of its reflected old data with the long box extend
uniquely over the data which, read backwards, are unit data.

## Main results

* `TangleGeneral.Values.reflectFaces_pairRegion`: the reflection of the configuration is the
  mirrored configuration.
* `TangleGeneral.Values.extendsOver_reflect_pair`: the extension in the reflected configuration.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairOld pairLong pairRegion pairOld_le_long pairLong_le avoiding)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Reflection commutes with intersections. -/
theorem reflectFaces_inf {N : ℕ} (i : Fin N) {K : Fin N → SimplexCategory} (s t : Faces K) :
    reflectFaces i (s ⊓ t) = reflectFaces i s ⊓ reflectFaces i t :=
  rfl

/-- The faces avoiding a box are reflected to those avoiding the reflected box. -/
theorem reflectFaces_avoiding (a : Finset (Fin ((pairIndex 0).len + 1)))
    (b : Finset (Fin ((pairIndex 1).len + 1))) {a' : Finset (Fin ((pairIndex 0).len + 1))}
    (ha : a.image Fin.rev = a') :
    reflectFaces 0 (avoiding (k := pairIndex) a b) = avoiding (k := pairIndex) a' b := by
  subst ha
  refine SetLike.ext fun G ↦ ?_
  refine not_congr (and_congr_right fun _ ↦ and_congr ?_ (Iff.of_eq ?_))
  · change a ⊆ Function.update G.1 0 ((G.1 0).image Fin.rev) 0 ↔ _
    rw [Function.update_self]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦
      Finset.mem_image.2 ⟨x.rev, h (Finset.mem_image_of_mem _ hx), Fin.rev_rev x⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (h hy)
    exact (Fin.rev_rev z).symm ▸ hz
  · exact congrArg (b ⊆ ·) (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)
      ((G.1 0).image Fin.rev) G.1)

/-- **The reflection of the configuration of a pair is the mirrored configuration.** -/
theorem reflectFaces_pairRegion :
    reflectFaces 0 pairRegion = CobordismGeneral.Values.mirrorRegion := by
  have h₁ := reflectFaces_avoiding ({2} : Finset (Fin 4)) (a' := ({1} : Finset (Fin 4)))
  have h₂ := reflectFaces_avoiding ({1} : Finset (Fin 4)) (a' := ({2} : Finset (Fin 4)))
  refine SetLike.ext fun G ↦ and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
  exacts [SetLike.ext_iff.1 (h₁ _ rfl) G, SetLike.ext_iff.1 (h₁ _ rfl) G,
    SetLike.ext_iff.1 (h₂ _ rfl) G, SetLike.ext_iff.1 (h₂ _ rfl) G]

variable {Y : Local.Diagram 2}

/-- **Reflected old data with a unit extend uniquely.**  Over maps out of the reflected old data
which, read backwards, are unit data, maps out of these data with the long box extend uniquely
to the mirrored configuration. -/
theorem extendsOver_reflect_pair (hY : IsPlane Y) :
    Local.ExtendsOver Y
      (Local.classesOver Y (shapeMap (reflectFaces_mono 0 pairOld_le_long))
        (SSet.mapπ₀ (reflectReading 0 Y pairOld) ⁻¹' unitClasses hY.reverse))
      (shapeMap (reflectFaces_mono 0 pairLong_le)) := by
  have hI := fun s : Faces pairIndex ↦ isIso_reflectReading 0 Y s
  refine (extendsOver_preimage_of_weakEquivalence hY.fibrant hY.reverse.fibrant
    (precomp_reflectReading 0 Y pairLong_le).symm (.of_isIso _)
    (.of_isIso _) (extendsOver_pair hY.reverse)).mono fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Local.mk_mem_classesOver, Set.mem_preimage, SSet.mapπ₀_mk] at hc
  rw [Set.mem_preimage, SSet.mapπ₀_mk, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← precomp_reflectReading, NatTrans.comp_app_apply]
  exact hc

end TangleGeneral.Values

end
