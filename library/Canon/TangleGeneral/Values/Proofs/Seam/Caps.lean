import Canon.TangleGeneral.Values.Proofs.Cap.Transport
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange.PairShapes
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange

/-!
# Caps along a seam

For sides which contain every face of one vertex of the corner in the first direction, the
statements that chosen caps are their image in the sides, and that given sides extend to chosen
caps, pass back along a seam.  They also restrict to the components over chosen components of
sides, as those with an idle bottom.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_componentsImage_inter_preimage`
* `TangleGeneral.Values.IsSeam.isWeakEquivalence_componentsImage`,
  `TangleGeneral.Values.IsSeam.mem_image_preimage`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismGeneral.Values (componentsImage)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

/-- Chosen components which are their image along a fibration stay so over chosen components of
the base. -/
theorem isWeakEquivalence_componentsImage_inter_preimage {X Y : SSet.{0}} [SSet.KanComplex Y]
    (P : X ⟶ Y) [Fibration P] (S : Set (SSet.π₀ X)) (R : Set (SSet.π₀ Y))
    (h : Canon.IsWeakEquivalence (componentsImage P S)) :
    Canon.IsWeakEquivalence (componentsImage P (S ∩ SSet.mapπ₀ P ⁻¹' R)) := by
  let S' := S ∩ SSet.mapπ₀ P ⁻¹' R
  have hT : SSet.mapπ₀ P '' S' = (SSet.mapπ₀ P '' S) ∩ R := Set.image_inter_preimage _ _ _
  have : SSet.KanComplex X := isFibrant_of_fibration P
  have : Fibration (componentsSubcomplex X S).ι := Canon.fibration_componentsSubcomplex_ι _ _
  have : Fibration (componentsImage P S) := Canon.fibration_of_comp_mono
    (i := (componentsSubcomplex Y (SSet.mapπ₀ P '' S)).ι)
    (by rw [componentsImage, Canon.componentsLift_ι]; infer_instance)
  have : Fibration (componentsSubcomplex Y (SSet.mapπ₀ P '' S)).ι :=
    Canon.fibration_componentsSubcomplex_ι _ _
  have : SSet.KanComplex (componentsSubcomplex Y (SSet.mapπ₀ P '' S) : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex Y (SSet.mapπ₀ P '' S)).ι
  let iX : (componentsSubcomplex X S' : SSet.{0}) ⟶ componentsSubcomplex X S :=
    componentsLift S (componentsSubcomplex X S').ι fun z ↦
      (Canon.π₀_mk_mem_of_componentsSubcomplex S' z).1
  let iY : (componentsSubcomplex Y (SSet.mapπ₀ P '' S') : SSet.{0}) ⟶
      componentsSubcomplex Y (SSet.mapπ₀ P '' S) :=
    componentsLift _ (componentsSubcomplex Y _).ι fun z ↦
      (hT ▸ Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ P '' S') z :
        _ ∈ (SSet.mapπ₀ P '' S) ∩ R).1
  have w : iX ≫ componentsImage P S = componentsImage P S' ≫ iY :=
    (cancel_mono (componentsSubcomplex Y (SSet.mapπ₀ P '' S)).ι).1 (by
      simp only [Category.assoc, iX, iY, componentsImage, Canon.componentsLift_ι,
        Canon.componentsLift_ι_assoc])
  have hpb : IsPullback iX (componentsImage P S') (componentsImage P S) iY := by
    refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
      ⟨congrArg (fun φ ↦ NatTrans.app φ l) w, ?_, ?_⟩
    · rintro s t ⟨h₁, -⟩
      exact Subtype.ext (congrArg Subtype.val h₁ :)
    · intro x y e
      have e' : P.app l x.1 = y.1 := (congrArg Subtype.val e :)
      have hx : x.1 ∈ (componentsSubcomplex X S').obj l := fun i ↦ by
        refine ⟨x.2 i, ?_⟩
        have hy := (Set.ext_iff.1 hT _).1 (y.2 i)
        rw [Set.mem_preimage, SSet.mapπ₀_mk, NatTrans.naturality_apply, e']
        exact hy.2
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl, Subtype.ext e'⟩
  exact Canon.IsWeakEquivalence.of_rlp (MorphismProperty.of_isPullback hpb h.rlp_of_fibration)

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z} {K : Fin 2 → SimplexCategory} {s t : Faces K}

/-- **Components which are their image, along a seam.** -/
theorem IsSeam.isWeakEquivalence_componentsImage (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : HigherCat.IsNFoldSegal Z) (h : s ≤ t)
    (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s)
    (S' : Set (SSet.π₀ (mapSpace (shape t).toDiagram Z)))
    (hS : Canon.IsWeakEquivalence (componentsImage (mapSpace.precomp (shapeMap h) Z) S')) :
    Canon.IsWeakEquivalence (componentsImage (mapSpace.precomp (shapeMap h) Y)
      (SSet.mapπ₀ (mapSpace.postcomp (shape t).toDiagram c) ⁻¹' S')) := by
  have := mapSpace.kanComplex (X := (shape t).toDiagram) hY.fibrant
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hY.fibrant
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hZ
  have := Canon.mapSpace.fibration_precomp (shapeMap h) hZ
  exact isWeakEquivalence_componentsImage_of_cartesian _
    (hc.isWeakEquivalence_lift_shapeMap hY hZ hZs h hv) S' hS

/-- **Sides that extend to chosen components, along a seam.** -/
theorem IsSeam.mem_image_preimage (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : HigherCat.IsNFoldSegal Z) (h : s ≤ t)
    (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s)
    (S' : Set (SSet.π₀ (mapSpace (shape t).toDiagram Z)))
    {o : SSet.π₀ (mapSpace (shape s).toDiagram Y)}
    (ho : SSet.mapπ₀ (mapSpace.postcomp (shape s).toDiagram c) o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap h) Z) '' S') :
    o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap h) Y) ''
      (SSet.mapπ₀ (mapSpace.postcomp (shape t).toDiagram c) ⁻¹' S') := by
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hZ
  have := Canon.mapSpace.fibration_precomp (shapeMap h) hZ
  exact mem_image_preimage_of_cartesian _
    (hc.isWeakEquivalence_lift_shapeMap hY hZ hZs h hv) S' ho

end TangleGeneral.Values
