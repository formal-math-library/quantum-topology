import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RightUnit

/-!
# Degree cylinders

Over every decorated surface and for every degree on its components the identity cylinder shifted
by the degree is the degree cylinder, and shifts of cobordisms are composites with it.

## Main results

* `Canon.DecoratedSurface.degreeCylinder`;
* `Canon.DecoratedSurface.isDegreeCylinder_degreeCylinder`;
* `Canon.DecoratedCobordism.isComposite_degreeCylinder`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable (S : DecoratedSurface r)
  (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The cylinder over the surface of the degree `ϕ`. -/
def degreeCylinder : DecoratedCobordism S S :=
  S.identityCylinder.degreeShift ϕ

/-- It is the degree cylinder of that degree. -/
theorem isDegreeCylinder_degreeCylinder : (S.degreeCylinder ϕ).IsDegreeCylinder ϕ := by
  obtain ⟨-, -, ⟨h0, h1, h2, -⟩, -⟩ := S.isIdentity_identityCylinder
  refine ⟨Diffeomorph.refl _ _ _, ⟨h0, h1, h2, isOrientationPreserving_id _, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_, ?_⟩, S.tubeProjection, S.mapsTo_tubeProjection,
    S.identityCylinder.topFunction ϕ S.identityCylinder.finite_basePoints, fun _ ↦ rfl,
    fun p i h ↦ (congrArg _ h).trans (S.identityCylinder.topDegree_inFace ϕ _),
    fun p i h ↦ (congrArg _ h).trans ((S.identityCylinder.topDegree_outFace ϕ _).trans
      (S.componentDegree_basePoint ϕ i)), rfl⟩
  · exact Set.ext fun p ↦ ⟨fun ⟨q, hq, e⟩ ↦ e ▸ S.mem_image_verticalGraph.1 hq,
      fun hp ↦ ⟨p, S.mem_image_verticalGraph.2 hp, rfl⟩⟩
  · rintro (e | i) t - p hp
    · exact Fin.elim0 e
    obtain rfl : i = p := S.injective_point hp
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    exact DFunLike.congr_fun mfderiv_id _

end DecoratedSurface

/-- Every decorated cobordism, shifted by a degree, is a composite of itself and the degree
cylinder. -/
theorem DecoratedCobordism.isComposite_degreeCylinder {R S : DecoratedSurface r}
    (W : DecoratedCobordism R S) (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    DecoratedCobordism.IsComposite W (S.degreeCylinder ϕ) (W.degreeShift ϕ) :=
  (DecoratedCobordism.isComposite_identityCylinder W).degreeShift ϕ

end Canon

end
