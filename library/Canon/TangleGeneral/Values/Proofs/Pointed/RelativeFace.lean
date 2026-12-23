import Canon.TangleGeneral.Values.Proofs.Pointed.Face

/-!
# Based maps out of a shape with a face attached to a larger part

When a shape is a smaller one with one further face attached, maps out of it that are constant at an
object on a base are pairs of such maps out of the smaller shape and out of the face, with the same
restriction to the part of the face in the smaller shape.

## Main definitions

* `TangleGeneral.Values.basedTrace`: based maps out of the part of a face in a shape.
* `TangleGeneral.Values.basedFaceBoundary`, `basedShapeTrace`: the restrictions to it.

## Main results

* `TangleGeneral.Values.fibration_basedFaceBoundary`
* `TangleGeneral.Values.isPullback_basedFaceEval`: **based maps are glued along the trace of the
  face.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Strict fibres over one point of a map and of its composite with a further one: the square of
their inclusions is a pullback. -/
theorem isPullback_fibre_comp {X X' Z P : SSet.{0}} (u : X ⟶ X') {v : X' ⟶ Z} {w : X ⟶ Z}
    (a : P ⟶ Z) (hw : u ≫ v = w) (m : pullback w a ⟶ pullback v a)
    (hm : m ≫ pullback.fst v a = pullback.fst w a ≫ u)
    (hm' : m ≫ pullback.snd v a = pullback.snd w a) :
    IsPullback m (pullback.fst w a) (pullback.fst v a) u := by
  subst hw
  refine IsPullback.of_right ?_ hm (IsPullback.of_hasPullback v a).flip
  rw [hm']
  exact (IsPullback.of_hasPullback _ a).flip

variable {N : ℕ} {K : Fin N → SimplexCategory} {b s t : Faces K}
  {J : (Fin N → SimplexCategory)ᵒᵖ} (Y : Local.Diagram N) (y : NUpleSimplicialSpace.Obj Y)
  (hbs : b ≤ s) (hst : s ≤ t) (f : op K ⟶ J) (h : labelledFace f ∈ t)

include hbs in
/-- The part of a face in the base is in its part in the smaller shape. -/
theorem faceTrace_mono : faceTrace b f h ≤ faceTrace s f h :=
  fun _ _ _ hz ↦ shape_mono hbs _ hz

/-- Maps out of the part of a face in the smaller shape which are constant at an object on its
part in the base. -/
abbrev basedTrace : SSet.{0} :=
  pullback (mapSpace.precomp (Local.Sub.homOfLE (faceTrace_mono hbs f h)) Y)
    (SSet.const (constVertex (faceTrace b f h).toDiagram y) : Δ[0] ⟶ _)

/-- Restriction of based maps out of the face to its part in the smaller shape. -/
abbrev basedFaceBoundary : basedFace Y y b f h ⟶ basedTrace Y y hbs f h :=
  pullback.map _ _ _ _ (mapSpace.precomp (faceTrace s f h).ι Y) (𝟙 _) (𝟙 _)
    (by rw [← Canon.mapSpace.precomp_comp, Category.comp_id]; rfl) (by simp)

/-- Restriction of based maps out of the smaller shape to the part of the face. -/
abbrev basedShapeTrace : basedMaps hbs Y y ⟶ basedTrace Y y hbs f h :=
  pullback.map _ _ _ _ (mapSpace.precomp (faceTraceMap s f h) Y) (𝟙 _)
    (mapSpace.precomp (faceTraceMap b f h) Y)
    (by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      rfl)
    (by rw [SSet.const_comp, precomp_constVertex, Category.id_comp])

/-- Restriction of based maps to a smaller shape. -/
abbrev basedShrink : basedMaps (hbs.trans hst) Y y ⟶ basedMaps hbs Y y :=
  pullback.map _ _ _ _ (mapSpace.precomp (shapeMap hst) Y) (𝟙 _) (𝟙 _)
    (by rw [← Canon.mapSpace.precomp_comp, Category.comp_id]; rfl) (by simp)

/-- The square of based maps out of a face and its part over all maps. -/
theorem isPullback_basedFaceBoundary :
    IsPullback (basedFaceBoundary Y y hbs f h) (pullback.fst _ _) (pullback.fst _ _)
      (mapSpace.precomp (faceTrace s f h).ι Y) :=
  isPullback_fibre_comp _ _ (by rw [← Canon.mapSpace.precomp_comp]; rfl) _ (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

/-- Restriction of based maps out of a face to its part is a fibration into an injectively
fibrant target. -/
theorem fibration_basedFaceBoundary (hY : Canon.IsInjectivelyFibrant Y) :
    Fibration (basedFaceBoundary Y y hbs f h) :=
  have := Canon.mapSpace.fibration_precomp (faceTrace s f h).ι hY
  HigherCat.fibration_of_isPullback (isPullback_basedFaceBoundary Y y hbs f h).flip

/-- **Based maps are glued along the trace of the face**, when the shape is the smaller one with
this face attached. -/
theorem isPullback_basedFaceEval
    (hcover : ∀ {J' : (Fin N → SimplexCategory)ᵒᵖ} (g : op K ⟶ J'), labelledFace g ∈ t →
      labelledFace g ∈ s ∨ ∃ a : J ⟶ J', f ≫ a = g)
    (hinj : ∀ {J' : (Fin N → SimplexCategory)ᵒᵖ} (a a' : J ⟶ J'), f ≫ a = f ≫ a' → a = a') :
    IsPullback (basedShrink Y y hbs hst) (basedFaceEval Y y (hbs.trans hst) f h)
      (basedShapeTrace Y y hbs f h) (basedFaceBoundary Y y hbs f h) := by
  have sq := Local.Sub.isPushout_attach (faceMap f h ≫ (shape t).ι) (shape_mono hst)
    (fun z ↦ t.lower (labelledFace_comp_le f z) h)
    (fun z hz ↦ (hcover z hz).imp id fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
    fun a a' _ _ e ↦ hinj a a' e
  have left : IsPullback (basedShrink Y y hbs hst) (pullback.fst _ _) (pullback.fst _ _)
      (mapSpace.precomp (shapeMap hst) Y) :=
    isPullback_fibre_comp _ _ (by rw [← Canon.mapSpace.precomp_comp]; rfl) _
      (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  have top := left.paste_vert (Canon.mapSpace.isPullback_precomp sq Y)
  have hn : basedFaceEval Y y (hbs.trans hst) f h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (faceMap f h) Y := pullback.lift_fst _ _ _
  have hr : basedShapeTrace Y y hbs f h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (faceTraceMap s f h) Y := pullback.lift_fst _ _ _
  refine IsPullback.of_bot ?_ (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (isPullback_basedFaceBoundary Y y hbs f h)
  · rw [hn, hr]
    exact top
  · rw [Category.assoc, Category.assoc, hr, (isPullback_basedFaceBoundary Y y hbs f h).w,
      ← Category.assoc (basedFaceEval Y y (hbs.trans hst) f h), hn]
    exact top.w

end TangleGeneral.Values
