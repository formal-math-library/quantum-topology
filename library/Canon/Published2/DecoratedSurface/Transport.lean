/-
The image of a decorated surface under a diffeomorphism.
-/
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.Links2.DecoratedSurface.Lagrangian
import Canon.Lemmas.Links2.DecoratedSurface.PositiveLoopImage

/-!
# Transport of decorations

An orientation-preserving diffeomorphism `f` from the surface of a decorated surface `S` onto a
closed oriented surface `M` carries the decoration of `S` to a decoration of `M`.

## Main definition

* `Published2.DecoratedSurface.transport S f hf`: the surface `M` with the decoration carried
  over from `S` along `f`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP

noncomputable section

namespace Published2.DecoratedSurface

variable {r : ℕ} (S : CGP.DecoratedSurface r) {M : ClosedOrientedManifold 2}
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)

private theorem base_mem_connectedComponent_iff (x : M.carrier) (i : Fin S.numComponentsB) :
    f (S.base i) ∈ connectedComponent x ↔ S.base i ∈ connectedComponent (f.symm x) := by
  constructor <;> intro h
  · have := f.symm.continuous.mapsTo_connectedComponent x h
    rwa [f.symm_apply_apply] at this
  · have := f.continuous.mapsTo_connectedComponent (f.symm x) h
    rwa [f.apply_symm_apply] at this

private theorem apply_mem_iff (x : S.surface.carrier) :
    f x ∈ MarkedPoint.pt '' (MarkedPoint.map f '' S.marks) ↔ x ∈ MarkedPoint.pt '' S.marks := by
  rw [MarkedPoint.pt_image_map]
  exact (EquivLike.injective f).mem_set_image

private def imageMap : C(↥(MarkedPoint.pt '' S.marks)ᶜ,
    ↥(MarkedPoint.pt '' (MarkedPoint.map f '' S.marks))ᶜ) where
  toFun z := ⟨f z.1, fun h => z.2 ((apply_mem_iff S f _).1 h)⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

private def complMap : C(↥(MarkedPoint.pt '' (MarkedPoint.map f '' S.marks))ᶜ,
    ↥(MarkedPoint.pt '' S.marks)ᶜ) where
  toFun z := ⟨f.symm z.1, fun h => z.2 (f.apply_symm_apply z.1 ▸ (apply_mem_iff S f _).2 h)⟩
  continuous_toFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem mapsTo_complMap : Set.MapsTo (complMap S f)
    (Subtype.val ⁻¹' Set.range (f ∘ S.base)) (Subtype.val ⁻¹' Set.range S.base) := by
  rintro ⟨_, hz⟩ ⟨i, rfl⟩
  exact ⟨i, (f.symm_apply_apply _).symm⟩

variable (hf : S.surface.orientation.Preserves M.orientation f)

/-- The **transport** of the decorated surface `S` along an orientation-preserving diffeomorphism
`f` from its surface onto the closed oriented surface `M`: the surface `M` with the images of the
base points and of the marked points, the pull-back of the cohomology class along the inverse of
`f`, and the image of the Lagrangian subspace.

See more: standard textbooks -/
def transport : CGP.DecoratedSurface r where
  surface := M
  lagrangian := S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
  isLagrangian := isLagrangianB_comap f hf S.isLagrangian
  numComponentsB := S.numComponentsB
  base := f ∘ S.base
  existsUnique_base x := by
    simpa only [Function.comp_apply, base_mem_connectedComponent_iff] using
      S.existsUnique_base (f.symm x)
  marks := MarkedPoint.map f '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq (EquivLike.injective f h)]
  base_notMem i h := S.base_notMem i ((apply_mem_iff S f _).1 h)
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (complMap S f) (mapsTo_complMap S f) S.cohomologyClass
  exists_loop := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, γ, hγ, hval⟩ := S.exists_loop p hp
    refine ⟨imageMap S f y, γ.map (imageMap S f).continuous,
      hγ.image f hf (MarkedPoint.pt_image_map f _).symm (imageMap S f) fun _ => rfl, ?_⟩
    rw [relativeCohomology.evalLoop_map, relativeCohomology.evalLoop_congr _ _ γ
      (fun t => Subtype.ext (f.symm_apply_apply _)), hval]
    rfl

/-- The class of the transport of `S` along `f` is the pull-back of the class of `S` along the
inverse of `f`. -/
theorem isPullbackOn_symm_transport :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f.symm
      (transport S f hf).cohomologyClass S.cohomologyClass :=
  ⟨complMap S f, mapsTo_complMap S f, fun _ => rfl, rfl⟩

end Published2.DecoratedSurface

end
