import Canon.TangleGeneral.Values.Proofs.Seam.Caps
import Canon.TangleGeneral.Values.Proofs.Seam.UnitSquares

/-!
# Universal caps along a seam

Universal caps have idle bottom.  So along a seam into a complete plane in which their short edges
are adjointable, the universal caps of the source are the maps with idle bottom whose image is one,
and they are their image in any sides with the bottom as soon as this holds in the target.

## Main definitions

* `TangleGeneral.Values.idleBottomClasses`: the components of maps with idle bottom.

## Main results

* `TangleGeneral.Values.IsSeam.capClasses_eq_preimage_inter`
* `TangleGeneral.Values.IsSeam.isWeakEquivalence_componentsImage_capClasses`
* `TangleGeneral.Values.IsSeam.mem_image_capClasses`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairCorner pairIndex)
open CobordismGeneral.Values (componentsImage)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace TangleGeneral.Values

/-- The bottom of a square carrying a unit is idle, the row being complete. -/
theorem exists_idle_bottom_of_isUnitSquare {W : SimplicialObject (SimplicialObject SSet.{0})}
    {hrows : ∀ a, IsSegalSpace (W.obj a)}
    {hcols : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)}
    (hc : IsCompleteSegalSpace (W _⦋1⦌)) {U : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint W 2}
    (h : IsUnitSquare hrows hcols U z) :
    ∃ x : levelPoint W 0, SSet.π₀.mk (edgeSource (W _⦋1⦌) U) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  obtain ⟨L, P, k, w, a, b, f, g, _, _, φ, adj, -, hk, hw, -, -, hφ, -⟩ := h
  refine ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋_⦌ (0 : Fin _))
    (mapPoint (pinnedι W) (basePoint a)), ?_⟩
  have h₀ : edgeSource (W _⦋1⦌) U = mapPoint (pinnedι W) (edgeOf (pinned W) P 0 1) := by
    have e := congrArg HoArrow.src (congrArg (HoArrow.map ((pinnedι W).app (op ⦋1⦌))) hw)
    rw [HoArrow.map_ofEdge] at e
    refine Eq.trans ?_ e.symm
    exact congrArg (edgeSource (W _⦋1⦌)) hk.symm
  rw [h₀, levelMap_σ_vertex]
  refine (π₀_eq_of_isIso_arrow hc ((HoPoint.arrow φ).map ((pinnedι W).app (op ⦋1⦌)))
    (((HoPoint.isIso_iff φ).1 hφ).map _)).trans ?_
  exact congrArg SSet.π₀.mk (edgeOf_map (pinnedι W) (basePoint a) 0 0).symm

/-- The face of the bottom of the corner. -/
abbrev bottomFace : op pairIndex ⟶ op (cellIndex 1 0) :=
  pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z} {s : Faces pairIndex}

/-- The components of maps out of a shape whose bottom is idle. -/
def idleBottomClasses (Y : Local.Diagram 2) (hb : labelledFace bottomFace ∈ s) :
    Set (SSet.π₀ (mapSpace (shape s).toDiagram Y)) :=
  {c | ∃ x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0,
    SSet.mapπ₀ (faceEval bottomFace hb) c =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)}

/-- A map out of the corner has idle bottom exactly when its sides do. -/
theorem mapπ₀_precomp_mem_idleBottomClasses_iff (hs : s ≤ pairCorner)
    (hb : labelledFace bottomFace ∈ s)
    (y : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    SSet.mapπ₀ (mapSpace.precomp (shapeMap hs) Y) (SSet.π₀.mk y) ∈ idleBottomClasses Y hb ↔
      ∃ x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0,
        SSet.π₀.mk (edgeSource (NUpleSimplicialSpace.cells 1 Y _⦋1⦌) (capBox y)) =
          SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  refine exists_congr fun x ↦ iff_of_eq (congrArg (· = _) ?_)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, faceEval_app_zero, faceValue_precomp]
  refine congrArg SSet.π₀.mk (Eq.symm ((map_snd_pairValue y
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))).trans ?_))
  exact pairValue_congr y rfl (by decide)

/-- **Universal caps have idle bottom.** -/
theorem capClasses_subset_idleBottom (hY : IsPlane Y) (hs : s ≤ pairCorner)
    (hb : labelledFace bottomFace ∈ s) :
    capClasses hY ⊆ SSet.mapπ₀ (mapSpace.precomp (shapeMap hs) Y) ⁻¹' idleBottomClasses Y hb := by
  rintro _ ⟨y, rfl, hy⟩
  exact (mapπ₀_precomp_mem_idleBottomClasses_iff hs hb y).2
    (exists_idle_bottom_of_isUnitSquare (hY.isCompleteSegalSpace_row _) hy)

/-- **Along a seam the universal caps are those maps with idle bottom whose image is one**, the
short edges of the universal caps of the target being adjointable. -/
theorem IsSeam.capClasses_eq_preimage_inter (hc : IsSeam c) (hY : IsPlane Y) (hZ : IsPlane Z)
    (hadj : ∀ y, IsUniversalCap hZ y → IsAdjointable (NUpleSimplicialSpace.cells 1 Z)
      (edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop y) 0 1))
    (hs : s ≤ pairCorner) (hb : labelledFace bottomFace ∈ s) :
    capClasses hY = SSet.mapπ₀ (mapSpace.postcomp (shape pairCorner).toDiagram c) ⁻¹'
        capClasses hZ ∩
      SSet.mapπ₀ (mapSpace.precomp (shapeMap hs) Y) ⁻¹' idleBottomClasses Y hb := by
  refine Set.Subset.antisymm (Set.subset_inter (fun _ h ↦ π₀_mk_postcomp_mem_capClasses c hZ h)
    (capClasses_subset_idleBottom hY hs hb)) ?_
  rintro d ⟨hd, hd'⟩
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective d
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_capClasses_iff] at hd
  obtain ⟨x, hx⟩ := (mapπ₀_precomp_mem_idleBottomClasses_iff hs hb y).1 hd'
  exact mk_mem_capClasses_iff.2 ((hc.isUniversalCap_iff hY hZ hx (hadj _ hd)).1 hd)

/-- **Universal caps are their image in the sides, along a seam.** -/
theorem IsSeam.isWeakEquivalence_componentsImage_capClasses (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : IsPlane Z)
    (hadj : ∀ y, IsUniversalCap hZ y → IsAdjointable (NUpleSimplicialSpace.cells 1 Z)
      (edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop y) 0 1))
    (hs : s ≤ pairCorner) (hv : ∀ G ∈ pairCorner, (G.1 0).card = 1 → G ∈ s)
    (hb : labelledFace bottomFace ∈ s)
    (h : Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap hs) Z) (capClasses hZ))) :
    Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap hs) Y) (capClasses hY)) := by
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hY.fibrant
  have := Canon.mapSpace.fibration_precomp (shapeMap hs) hY.fibrant
  rw [hc.capClasses_eq_preimage_inter hY hZ hadj hs hb]
  exact isWeakEquivalence_componentsImage_inter_preimage _ _ _
    (hc.isWeakEquivalence_componentsImage hY hZ.fibrant hZ.segal hs hv _ h)

/-- **Sides with idle bottom extend to universal caps, along a seam.** -/
theorem IsSeam.mem_image_capClasses (hc : IsSeam c) (hY : IsPlane Y) (hZ : IsPlane Z)
    (hadj : ∀ y, IsUniversalCap hZ y → IsAdjointable (NUpleSimplicialSpace.cells 1 Z)
      (edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop y) 0 1))
    (hs : s ≤ pairCorner) (hv : ∀ G ∈ pairCorner, (G.1 0).card = 1 → G ∈ s)
    (hb : labelledFace bottomFace ∈ s) {o : SSet.π₀ (mapSpace (shape s).toDiagram Y)}
    (ho : o ∈ idleBottomClasses Y hb)
    (h : SSet.mapπ₀ (mapSpace.postcomp (shape s).toDiagram c) o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap hs) Z) '' capClasses hZ) :
    o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap hs) Y) '' capClasses hY := by
  rw [hc.capClasses_eq_preimage_inter hY hZ hadj hs hb, Set.image_inter_preimage]
  exact ⟨hc.mem_image_preimage hY hZ.fibrant hZ.segal hs hv _ h, ho⟩

end TangleGeneral.Values
