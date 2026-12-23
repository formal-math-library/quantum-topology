import Canon.CobordismGeneral.Values.Proofs.CapHalves.CapPairs
import Canon.TangleGeneral.Values.Proofs.BaseStep.Sides
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.Caps

/-!
# Pairs with a universal cap in a plane are the lower halves

Let theories on the boundary sphere of an extremum be pairs of theories on its two halves over the
band between them, read in a plane on the left sides, on the right short edge and on its ends.
When universal caps are their left sides, lower halves have such sides and upper halves are the
chosen pairs of a band and a right edge, containing those under universal caps over lower halves,
the pairs of a theory and a universal cap are the lower halves.

## Main definitions

* `TangleGeneral.Values.edgeEndsMap`: the restriction of a right short edge to its ends.
* `TangleGeneral.Values.capRightSide`: the right short edge of a map out of the corner.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capPairs_of_plane`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismGeneral.Values (componentsImage isWeakEquivalence_capPairs_of_halves)
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le cornerLeft
  cornerLeft_le cornerSides_le)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable (Y : Local.Diagram 2)

/-- The restriction of a right short edge to its ends in the left sides. -/
abbrev edgeEndsMap : mapSpace (shape rightEdge).toDiagram Y ⟶
    mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram Y :=
  mapSpace.precomp (shapeMap inf_le_right) Y

/-- The right short edge of a map out of the corner. -/
abbrev capRightSide : mapSpace (shape pairCorner).toDiagram Y ⟶
    mapSpace (shape rightEdge).toDiagram Y :=
  mapSpace.precomp (shapeMap (rightEdge_le.trans (cornerSides_le.trans cornerBoundary_le))) Y

variable {Y} (hY : IsPlane Y) {N M MU MV MW K : SSet.{0}} [SSet.KanComplex N] [SSet.KanComplex M]
  [SSet.KanComplex MV] [SSet.KanComplex MW]

/-- **Pairs with a universal cap are lower halves.**  Through the equivalences `a` and `ψ` theories
on the boundary are pairs of halves over the band, read by `l`, `r` and `w`.  If universal caps are
their left sides, lower halves have such left sides, upper halves are the pairs of a band and a
right edge in the components `U'`, and these contain the right edge of a universal cap over a
lower half with the band of this half, then evaluation is a weak equivalence on the pairs of a
theory and a universal cap as soon as it is one on the lower halves. -/
theorem isWeakEquivalence_capPairs_of_plane
    (hU : Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) (capClasses hY)))
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram Y)
    {a : N ⟶ M} (ha : Canon.IsWeakEquivalence a)
    {c : M ⟶ mapSpace (shape CobordismLow.Local.cornerSides).toDiagram Y}
    (hhom : Canon.IsHomotopic (g ≫ mapSpace.precomp (shapeMap cornerSides_le) Y) (a ≫ c))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW} {ψ : M ⟶ pullback u s}
    (hψ : Canon.IsWeakEquivalence ψ)
    {l : MU ⟶ mapSpace (shape cornerLeft).toDiagram Y}
    {r : MV ⟶ mapSpace (shape rightEdge).toDiagram Y}
    {w : MW ⟶ mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram Y}
    (hl : l ≫ mapSpace.precomp (shapeMap inf_le_left) Y = u ≫ w)
    (hr : r ≫ edgeEndsMap Y = s ≫ w)
    (hcL : c ≫ mapSpace.precomp (shapeMap cornerLeft_le) Y = ψ ≫ pullback.fst u s ≫ l)
    (hcR : c ≫ mapSpace.precomp (shapeMap rightEdge_le) Y = ψ ≫ pullback.snd u s ≫ r)
    (hlA : ∀ z, SSet.π₀.mk (l.app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) '' capClasses hY)
    (U' : Set (SSet.π₀ (pullback w (edgeEndsMap Y) : SSet.{0})))
    (hρ : ∃ h, Canon.IsWeakEquivalence (componentsLift U' (pullback.lift s r hr.symm) h))
    (hgood : ∀ (z : MU _⦋0⦌) (b : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌)
      (y : (pullback w (edgeEndsMap Y) : SSet.{0}) _⦋0⦌), IsUniversalCap hY b →
      (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y).app (op ⦋0⦌) b =
        l.app (op ⦋0⦌) z →
      (pullback.fst w (edgeEndsMap Y)).app (op ⦋0⦌) y = u.app (op ⦋0⦌) z →
      (pullback.snd w (edgeEndsMap Y)).app (op ⦋0⦌) y = (capRightSide Y).app (op ⦋0⦌) b →
      SSet.π₀.mk y ∈ U')
    {evL : MU ⟶ K} (hevL : Canon.IsWeakEquivalence evL) {ev : N ⟶ K}
    (hev : Canon.IsHomotopic ev (a ≫ ψ ≫ pullback.fst u s ≫ evL)) :
    Canon.IsWeakEquivalence
      ((capPairs g (mapSpace.precomp (shapeMap cornerBoundary_le) Y) (capClasses hY)).ι ≫
        pullback.fst _ _ ≫ ev) := by
  have hK : ∀ A : Local.Diagram 2, SSet.KanComplex (mapSpace A Y) := fun A ↦
    Canon.mapSpace.kanComplex hY.fibrant
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerBoundary_le) hY.fibrant
  have := Canon.mapSpace.fibration_precomp
    (shapeMap (inf_le_right : cornerLeft ⊓ rightEdge ≤ rightEdge)) hY.fibrant
  have : Fibration (mapSpace.precomp (shapeMap cornerBoundary_le) Y ≫
      mapSpace.precomp (shapeMap cornerSides_le) Y) := by
    rw [← Canon.mapSpace.precomp_comp]
    exact Canon.mapSpace.fibration_precomp _ hY.fibrant
  have eL : mapSpace.precomp (shapeMap cornerBoundary_le) Y ≫
      mapSpace.precomp (shapeMap cornerSides_le) Y ≫
        mapSpace.precomp (shapeMap cornerLeft_le) Y =
      mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
    rfl
  have eR : mapSpace.precomp (shapeMap cornerBoundary_le) Y ≫
      mapSpace.precomp (shapeMap cornerSides_le) Y ≫
        mapSpace.precomp (shapeMap rightEdge_le) Y = capRightSide Y := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
    rfl
  refine isWeakEquivalence_capPairs_of_halves hY.isWeakEquivalence_precomp_cornerSides_le ha hhom
    hψ (isPullback_cornerSides Y) hl hr hcL hcR (capClasses hY) ?_ hlA
    (cE := 𝟙 _) (bR := 𝟙 _) (q := 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (.of_isIso _) (.of_isIso _)
    (.of_isIso _) U' hρ ?_ ?_ hevL hev
  · refine ⟨fun z ↦ ?_, CobordismLow.Slices.isWeakEquivalence_componentsLift_of_eq eL hU _⟩
    rw [eL]
    exact CobordismGeneral.Values.π₀_mk_mem_image _ _ z
  · refine congrArg (fun f ↦ SSet.π₀.mk (Canon.ihomVertex f)) ?_
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  · intro z b y hb hz h₁ h₂
    refine hgood z b y (mk_mem_capClasses_iff.1 hb) ?_ ?_ ?_
    · rwa [eL] at hz
    · rwa [Category.comp_id] at h₁
    · rwa [Category.comp_id, eR] at h₂

end TangleGeneral.Values

end
