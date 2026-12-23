import Canon.TangleGeneral.Values.Proofs.BaseStep.BasedBoundary
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfCornerNorthZero
import Canon.TangleGeneral.Values.Proofs.BaseStep.SphereCapsAll
import Canon.TangleGeneral.Values.Proofs.Hemispheres.ArcValues
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangleZero

/-!
# The caps of the circle

For the circle the triangle of a theory on the band has all vertices at the base, so its boundary,
read backwards, is a based boundary of the reversed truncation.  Its short edges are the values at
the two arcs, so this reading of the band is a weak equivalence, also by the left short edge on the
northern half, when evaluation at the origin is one.  As the corners of the halves are universal
caps, the invariant of the caps holds in dimension zero, and so in every dimension.

## Main definitions

* `TangleGeneral.Values.bandBoundaryZero`: the reading of the band.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_bandBoundaryZero`
* `TangleGeneral.Values.isWeakEquivalence_restrict_bandBoundaryZero`
* `TangleGeneral.Values.sphereCaps_zero`, `sphereCaps`: **the invariant.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CartesianMonoidalCategory (lift)
open CobordismLow.Local (pairIndex pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Restriction followed by reading in one more direction is a weak equivalence when restriction in
the truncation is one. -/
theorem isWeakEquivalence_strictRestrict_strictTranspose {N : ℕ} {A₀ A A' : Local.Diagram N}
    {i : A₀ ⟶ A} {iA : A₀ ⟶ A'} (a : A' ⟶ A) (ha : iA ≫ a = i)
    (ha' : extendHom iA ≫ extendHom a = extendHom i) (Z : Local.Diagram (N + 1))
    (z : NUpleSimplicialSpace.Obj Z) {T : SSet.{0}}
    (g : strictBased iA ((NUpleSimplicialSpace.truncation N 1).obj Z) (truncationBase Z z) ⟶ T)
    (hg : Canon.IsWeakEquivalence (strictRestrict a ha
      ((NUpleSimplicialSpace.truncation N 1).obj Z) (truncationBase Z z) ≫ g)) :
    Canon.IsWeakEquivalence
      (strictRestrict (extendHom a) ha' Z z ≫ strictTranspose iA Z z ≫ g) := by
  rw [← Category.assoc, strictRestrict_strictTranspose a ha ha' Z z, Category.assoc]
  exact (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_strictTranspose _ _ _)).comp hg

variable (c : ℕ) (X : Local.Diagram (c + 1 + 0 + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The outer vertices of the triangle are the base. -/
theorem truncatedBandTriangleZero_base (v : Fin 2) :
    truncatedBandTriangleZero c X x ≫
        (basedPlane c ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
          (truncationBase X x)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint c _ (truncationBase X x)) _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (strictTranspose _ _ _ ≫ ·)
    (basedValue_map_based _ _ _ _ _ _ (triangleVertex (![0, 2] v)) fun a => ?_)).trans
      (SSet.comp_const _ _))
  fin_cases v
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

/-- The triangle in the based plane of the reversed truncation. -/
def reversedTriangleZero : basedBand c 0 X x ⟶
    (basedPlane c (reversedTruncation X) (truncationBase X x)).obj
      (op (DualPart.cellIndex 2 0)) :=
  truncatedBandTriangleZero c X x ≫
    (reverseBasedPlaneIso c ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
      (truncationBase X x)).hom.app (op (DualPart.cellIndex 2 0))

/-- Its outer vertices are the base. -/
theorem reversedTriangleZero_base (v : Fin 2) :
    reversedTriangleZero c X x ≫ (basedPlane c (reversedTruncation X) (truncationBase X x)).map
        (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint c (reversedTruncation X) (truncationBase X x)) _) :=
  reverse_comp_based _ (reverseBasedPlaneIso_point c _ _) (truncatedBandTriangleZero_base c X x v)

/-- Its middle vertex is the base. -/
theorem reversedTriangleZero_middle :
    reversedTriangleZero c X x ≫ (basedPlane c (reversedTruncation X) (truncationBase X x)).map
        (triangleVertex 1) =
      SSet.const (objPoint (basedPoint c (reversedTruncation X) (truncationBase X x)) _) :=
  reverse_comp_based _ (reverseBasedPlaneIso_point c _ _) (truncatedBandTriangleZero_middle c X x)

/-- **The reading of the band** in the based boundaries of the reversed truncation. -/
def bandBoundaryZero : basedBand c 0 X x ⟶ basedMaps cornerBase_le_boundary
    (basedPlane c (reversedTruncation X) (truncationBase X x))
    (basedPoint c (reversedTruncation X) (truncationBase X x)) :=
  triangleBased (reversedTriangleZero_base c X x) (reversedTriangleZero_middle c X x)

/-- **Its boundary is that of the triangle read backwards.** -/
theorem bandBoundaryZero_fst :
    boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid c X x)))
        (bandTriangleZero c X x) (reverse_outer_vertices (bandTriangleZero_base c X x)) ≫
      mapSpace.postcomp _ (bottomPlaneReverseIso c X x).hom =
      bandBoundaryZero c X x ≫ pullback.fst _ _ := by
  have e : bandTriangleZero c X x ≫
      (bottomPlaneReverseIso c X x).hom.app (op (DualPart.cellIndex 2 0)) =
        reversedTriangleZero c X x :=
    (Category.assoc _ _ _).trans (congrArg (truncatedBandTriangleZero c X x ≫ ·)
      (Iso.inv_hom_id_app_assoc (bottomPlaneBasedSolidIso c X x) _ _))
  refine ((boundaryReading_postcomp (bottomPlaneReverseIso c X x).hom
    (bottomPlaneReverseIso_point c X x) _ (reverse_outer_vertices (bandTriangleZero_base c X x))
    fun v => (congrArg (· ≫ _) e).trans (reversedTriangleZero_base c X x v)).trans ?_).trans
      (triangleBased_fst _ _).symm
  congr 1

section Sides

variable (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))

include hS in
/-- The short edges of the triangle are the values at the arcs. -/
theorem truncatedBandTriangleZero_side (b : Bool) :
    truncatedBandTriangleZero c X x ≫
        (basedPlane c ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
          (truncationBase X x)).map (sideEdge b) =
      strictTranspose (emptyBand c (0 + 1)) X x ≫
        bandEdgeReading S hS _ (truncationBase X x) (bandArc c b) ≫ pullback.fst _ _ ≫
          (mapSpace.evalCorep _ _).hom := by
  refine (Category.assoc _ _ _).trans (congrArg (strictTranspose _ _ _ ≫ ·) ?_)
  refine Eq.trans ?_ (bandEdgeReading_value S hS _ _ (bandArc c b)).symm
  exact basedValue_map _ _ _ (triangleZero_sides_to_base c) _ _ (sideEdge b)
    (cube_map_cubeElement c (sideEdge b).unop (triangleElementZero c))

end Sides

variable {X} (hX : IsTangleTarget (c + 1) X) (hf : Canon.IsInjectivelyFibrant X)
  (hev : EvOriginEquivalence (c + 1) 1)

include hX hf in
/-- The truncation is a fibrant target. -/
theorem isTangleTarget_truncation_zero :
    IsTangleTarget (c + 1) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) ∧
      Canon.IsInjectivelyFibrant ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  ⟨IsTangleTarget.truncation (k := c + 1) (m := c + 2) hX,
    hf.of_adjunction ((appendInitAdjunction (c + 2)).whiskerLeft SSet.{0})⟩

include hX hf hev in
/-- **The reading of the band is a weak equivalence.** -/
theorem isWeakEquivalence_bandBoundaryZero :
    Canon.IsWeakEquivalence (bandBoundaryZero c X x) := by
  obtain ⟨hT₁, hf₁⟩ := isTangleTarget_truncation_zero c hX hf
  obtain ⟨hT', hf'⟩ := isTangleTarget_reversedTruncation (j := c) hX hf
  refine isWeakEquivalence_triangleBased_reversed _ (reverseBasedPlaneIso_point c _ _) _ _
    (isPlane_basedPlane c (X := reversedTruncation X) (truncationBase X x) hf' hT'.isNFoldSegal
      (hT'.satisfiesCSS _ le_rfl))
    ((truncatedBandTriangleZero_side c X x
      (faceTrace cornerBase (topEdge 1 2 (by decide)) leftEdge_mem_boundary)
      (fun a => faceTrace_mem_iff_left a) false).trans
      (Category.assoc _ _ _).symm)
    ((truncatedBandTriangleZero_side c X x
      (faceTrace cornerBase (topEdge 2 3 (by decide))
        (CobordismLow.Local.cornerSides_le rightEdge_mem_sides))
      (fun a => faceTrace_mem_iff_right a) true).trans
      (Category.assoc _ _ _).symm) ?_
  refine (congrArg Canon.IsWeakEquivalence (CartesianMonoidalCategory.comp_lift _ _ _)).mp ?_
  exact (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_strictTranspose _ _ _)).comp
    (isWeakEquivalence_lift_bandEdgeReading _ _ (truncationBase X x) _ _ hf₁ hT₁ hev)

include hX hf hev in
/-- **On the northern half its left short edge is a weak equivalence.** -/
theorem isWeakEquivalence_restrict_bandBoundaryZero :
    Canon.IsWeakEquivalence (restrictToBand c 0 X x _ (bandSub_le_north c 1) ≫
      bandBoundaryZero c X x ≫
        basedFaceEval _ _ cornerBase_le_boundary _ leftEdge_mem_boundary) := by
  obtain ⟨hT₁, hf₁⟩ := isTangleTarget_truncation_zero c hX hf
  refine isWeakEquivalence_comp_triangleBased_left _ (reverseBasedPlaneIso_point c _ _) _ _
    ((truncatedBandTriangleZero_side c X x
      (faceTrace cornerBase (topEdge 1 2 (by decide)) leftEdge_mem_boundary)
      (fun a => faceTrace_mem_iff_left a) false).trans
      (Category.assoc _ _ _).symm) _ ?_
  exact isWeakEquivalence_strictRestrict_strictTranspose
    (i := emptyBand c (0 + 1) ≫ Sub.homOfLE (bandSub_le_north c (0 + 1)))
    (iA := emptyBand c (0 + 1))
    (Sub.homOfLE (bandSub_le_north c (0 + 1))) rfl (Functor.whiskerLeft_comp _ _ _).symm X x _
    (isWeakEquivalence_restrict_bandEdgeReading _ _ (truncationBase X x) hf₁ hT₁ hev (northPole 1)
      Set.inter_subset_right false)

/-- **The invariant of the caps in dimension zero**, when evaluation at the origin is an
equivalence. -/
theorem sphereCaps_zero (hev : EvOriginEquivalence (c + 1) 1) : SphereCaps c 0 := by
  intro X hX hf x hY
  exact isWeakEquivalence_sphereCaps_zero hX hf (isTarget_of_isTangleTarget hX hf)
    (isLocal_union_halfSub c 1) x hY (bandTriangleZero_base c X x) (bandTriangleZero_long c X x)
    (mk_mem_capClasses_lowerCornerZero x hX hf) (mk_mem_capClasses_upperCornerZero x hX hf)
    (isWeakEquivalence_bandBoundaryZero c x hX hf hev)
    (Canon.IsHomotopic.of_eq (bandBoundaryZero_fst c X x))
    (isWeakEquivalence_restrict_bandBoundaryZero c x hX hf hev)

/-- **The invariant of the caps in every dimension** below which evaluation at the origin is a
weak equivalence. -/
theorem sphereCaps (m : ℕ) (hev : ∀ j, j ≤ m + 1 → EvOriginEquivalence (c + 1) j) :
    SphereCaps c m :=
  sphereCaps_of_below (sphereCaps_zero c) m hev

end TangleGeneral.Values
