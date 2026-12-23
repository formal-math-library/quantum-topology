import Canon.CobordismLow.DimensionTwo.Proofs.Slices.HomotopicLift
import Canon.TangleGeneral.Values.Proofs.Hemispheres.ArcSlide
import Canon.TangleGeneral.Values.Proofs.Pointed.StrictHomotopy

/-!
# Values at the arcs of the band of the circle

A simplex of the tangles labelled between the poles at the index of an edge gives theories on the
band a based edge of the based plane, and so an endomorphism, which moves by a homotopy along an
edge of such simplices.  The arcs slide to the labelled points, so the values at the two arcs
identify theories on the band of the circle with pairs of based edges, and theories on a half with
based edges.

## Main definitions

* `TangleGeneral.Values.bandEdgeReading`: the based edge at a simplex.
* `TangleGeneral.Values.basedEdgeEnd`: based edges as endomorphisms.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_lift_bandEdgeReading`: **both arcs.**
* `TangleGeneral.Values.isWeakEquivalence_restrict_bandEdgeReading`: **either arc on a half.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section EdgeEnd

variable {j : ℕ} (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))
  (Z : Local.Diagram (j + 2)) (z : NUpleSimplicialSpace.Obj Z)

/-- **Based edges of the based plane of a fibrant diagram, as endomorphisms.** -/
def basedEdgeEnd : basedOn S (basedPlane j Z z) (basedPoint j Z z) ⟶ kEnd (j + 1) Z z :=
  (cubeBasedIso j S Z z).hom ≫ strictPointed (cubeSides j S).ι Z z ≫
    pointedMapSpace.map (boundaryCell j S hS) (cubeCell j).hom rfl Z z

variable {Z}

/-- It is a weak equivalence. -/
theorem isWeakEquivalence_basedEdgeEnd (hZ : Canon.IsInjectivelyFibrant Z) :
    HigherCat.IsWeakEquivalence (basedEdgeEnd S hS Z z) :=
  have := isIso_boundaryCell j S hS
  (isWeakEquivalence_of_isIso (cubeBasedIso j S Z z).hom).comp
    ((isWeakEquivalence_strictPointed (i := (cubeSides j S).ι) hZ z).comp
      (Local.isWeakEquivalence_pointedMap _ _ _ hZ.kanComplex_obj
        (HigherCat.Bridge.isWeakEquivalence_precomp
          (fun d ↦ isWeakEquivalence_of_isIso ((boundaryCell j S hS).app d)) hZ.kanComplex_obj)
        (HigherCat.Bridge.isWeakEquivalence_precomp
          (fun d ↦ isWeakEquivalence_of_isIso ((cubeCell j).hom.app d)) hZ.kanComplex_obj) z))

end EdgeEnd

/-- Restriction followed by a map out of the pointed maps is a weak equivalence when it is one on
the pointed maps. -/
theorem isWeakEquivalence_strictMap_comp {N : ℕ} {A₀ A B₀ B : Local.Diagram N} {i : A₀ ⟶ A}
    {i' : B₀ ⟶ B} [Mono i] {f₀ : B₀ ⟶ A₀} {f : B ⟶ A} (w : i' ≫ f = f₀ ≫ i) {Z : Local.Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z) (z : NUpleSimplicialSpace.Obj Z) {T : SSet}
    (g : pointedMapSpace i' Z z ⟶ T)
    (h : Canon.IsWeakEquivalence (pointedMapSpace.map f₀ f w Z z ≫ g)) :
    Canon.IsWeakEquivalence (strictMap f₀ f w Z z ≫ strictPointed i' Z z ≫ g) := by
  rw [← Category.assoc, strictMap_strictPointed, Category.assoc]
  exact ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_strictPointed hZ z)).comp h

/-- The cell, read as the simplices over the index of the cube. -/
theorem cubeCell_corep_app (j : ℕ) (d : (Fin (j + 2) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (f : ((representable.{0} (HigherCat.cellIndex (j + 2) (j + 1))).obj d).obj l) :
    (((cubeCell j).hom ≫ (cubeCorep j (DualPart.cellIndex 1 0)).hom).app d).app l f =
      Quiver.Hom.op (ULift.down (α := d.unop ⟶ _) f ≫ eqToHom (planeIndex_edge j).symm) := by
  refine congrArg (fun h : _ ⟶ mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 0))) ↦
    (h.app d).app l f) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (cubeCorep j (DualPart.cellIndex 1 0)).inv_hom_id).trans
      (Category.comp_id _)))

variable (c : ℕ)

/-- The tangles labelled between the poles of the circle. -/
abbrev bandTangles : Local.Diagram (c + 2) :=
  (labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram

/-- A face of a simplex of labelled tangles which is constant in a direction of space has no
points. -/
theorem reindex_M_eq_empty_of_space {k k' : Fin (c + 1 + (0 + 1)) → ℕ} {l : ℕ}
    (σ : LabelledSimplex (pathStart (spherePlane c (0 + 1))) k l)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (i : Fin (c + 1 + (0 + 1))) (hi : (i : ℕ) < c + 1)
    (h : ∀ p q, g i p = g i q) : (σ.reindex g).M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨h₁, h₂⟩ := hw.2 i
  dsimp only [IntSimplex.reindex] at h₁ h₂
  rw [← h 0 (Fin.last _)] at h₂
  exact σ.toPBordSimplex.not_mem_interval i (by omega) (g i 0) hw.1 ⟨h₁.le, h₂.le⟩

/-- Families of tangles at the index of an edge are empty on its boundary. -/
theorem boundary_to_base (v : representable.{0} (HigherCat.cellIndex (c + 2) (c + 1)) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ bandTangles c) :
    (Functor.whiskerRight (representableBoundaryι _) _ ≫ v ≫ bandIntervals c (0 + 1)) ≫
      emptyBand c (0 + 1) = Functor.whiskerRight (representableBoundaryι _) _ ≫ v := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
  obtain ⟨⟨f, hf⟩, t⟩ := q
  obtain ⟨i, hi, hf'⟩ := (mem_cubeBoundary_iff f).1 hf
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality (Quiver.Hom.op f.down)) l)
    ((ULift.up (𝟙 _), t) :
      ((representable.{0} (HigherCat.cellIndex (c + 2) (c + 1))).obj _).obj l × _)
  have hz := congrArg (fun σ : ((bandTangles c).obj d).obj l ↦ σ.1.M) e
  refine Eq.trans ?_ ((hz.trans ?_))
  · exact congrArg (fun u ↦ (((v.app d).app l u)).1.M) (Prod.ext
      (congrArg ULift.up (Category.comp_id f.down).symm) rfl)
  · refine reindex_M_eq_empty_of_space c _ _ i hi fun p q ↦ Fin.ext ?_
    have h1 : (HigherCat.cellIndex (c + 2) (c + 1) i).len = 1 := by simp [HigherCat.cellIndex, hi]
    exact (val_eq_of_not_surjective h1 (f.down i) hf' p).trans
      (val_eq_of_not_surjective h1 (f.down i) hf' q).symm

variable {c}

/-- The map out of the cell given by a simplex between the poles at the index of an edge. -/
abbrev bandCellMap (z : bandEdgeLevel c _⦋0⦌) :
    representable.{0} (HigherCat.cellIndex (c + 2) (c + 1)) ⟶ bandTangles c :=
  (cubeCell c).hom ≫ cubeElement c z

/-- It is empty on the boundary. -/
theorem bandCellMap_to_base (z : bandEdgeLevel c _⦋0⦌) :
    (representableBoundaryι _ ≫ bandCellMap z ≫ bandIntervals c (0 + 1)) ≫ emptyBand c (0 + 1) =
      representableBoundaryι _ ≫ bandCellMap z := by
  have h := congrArg (insertAt _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ ·)
    (boundary_to_base c (tensorFst _ Δ[1] ≫ bandCellMap z))
  exact h

variable (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))

include hS in
/-- The sides of the cube over a simplex between the poles go to empty tangles. -/
theorem bandSides_to_base (z : bandEdgeLevel c _⦋0⦌) :
    ((cubeSides c S).ι ≫ cubeElement c z ≫ bandIntervals c (0 + 1)) ≫ emptyBand c (0 + 1) =
      (cubeSides c S).ι ≫ cubeElement c z := by
  have := isIso_boundaryCell c S hS
  rw [← cancel_epi (boundaryCell c S hS)]
  exact bandCellMap_to_base z

variable (Z : Local.Diagram (c + 2)) (x : NUpleSimplicialSpace.Obj Z)

/-- **The based edge at a simplex between the poles.** -/
def bandEdgeReading (z : bandEdgeLevel c _⦋0⦌) :
    strictBased (emptyBand c (0 + 1)) Z x ⟶ basedOn S (basedPlane c Z x) (basedPoint c Z x) :=
  strictMap _ (cubeElement c z) (bandSides_to_base S hS z).symm Z x ≫ (cubeBasedIso c S Z x).inv

/-- **Its value is the value at the simplex.** -/
theorem bandEdgeReading_value (z : bandEdgeLevel c _⦋0⦌) :
    bandEdgeReading S hS Z x z ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ _).hom =
      basedValue S (cubeElement c z) _ (bandSides_to_base S hS z) Z x :=
  rfl

/-- The endomorphism at a simplex between the poles. -/
abbrev bandEnd (z : bandEdgeLevel c _⦋0⦌) :
    strictBased (emptyBand c (0 + 1)) Z x ⟶ kEnd (c + 1) Z x :=
  strictPointed (emptyBand c (0 + 1)) Z x ≫
    pointedMapSpace.map (representableBoundaryι _ ≫ bandCellMap z ≫ bandIntervals c (0 + 1))
      (bandCellMap z) (bandCellMap_to_base z).symm Z x

/-- The based edge is this endomorphism. -/
theorem bandEdgeReading_basedEdgeEnd (z : bandEdgeLevel c _⦋0⦌) :
    bandEdgeReading S hS Z x z ≫ basedEdgeEnd S hS Z x = bandEnd Z x z := by
  rw [bandEdgeReading, basedEdgeEnd, Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% strictMap_strictPointed]
  refine congrArg (strictPointed _ Z x ≫ ·) ?_
  exact (pointedMapSpace.map_comp ..).trans (pointedMapSpace_map_congr Z x rfl rfl)

/-- **It moves by a homotopy along an edge of simplices.** -/
theorem isHomotopic_bandEnd {z z' : bandEdgeLevel c _⦋0⦌} (e : SSet.Edge z z') :
    Canon.IsHomotopic (bandEnd Z x z) (bandEnd Z x z') := by
  let v := Functor.whiskerRight (cubeCell c).hom (tensorRight Δ[1]) ≫ cubeHomotopy e
  have h0 : insertAt _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ v = bandCellMap z := by
    rw [← Category.assoc, whiskerRight_insertAt, Category.assoc]
    exact congrArg ((cubeCell c).hom ≫ ·)
      (NatTrans.ext (funext fun d ↦ (ι_cubeHomotopy e).1 d))
  have h1 : insertAt _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ v = bandCellMap z' := by
    rw [← Category.assoc, whiskerRight_insertAt, Category.assoc]
    exact congrArg ((cubeCell c).hom ≫ ·)
      (NatTrans.ext (funext fun d ↦ (ι_cubeHomotopy e).2 d))
  have key : ∀ (u : Fin 2) (y : bandEdgeLevel c _⦋0⦌),
      insertAt _ (SSet.stdSimplex.obj₀Equiv.symm u) ≫ v = bandCellMap y →
      strictPointed (emptyBand c (0 + 1)) Z x ≫ pointedMapSpace.map
        (insertAt _ (SSet.stdSimplex.obj₀Equiv.symm u) ≫
          Functor.whiskerRight (representableBoundaryι _) _ ≫ v ≫ bandIntervals c (0 + 1))
        (insertAt _ (SSet.stdSimplex.obj₀Equiv.symm u) ≫ v)
        (DimensionOne.insertAt_comm _ v (boundary_to_base c v).symm _) Z x = bandEnd Z x y :=
    fun u y hy ↦ congrArg (strictPointed _ Z x ≫ ·) (pointedMapSpace_map_congr Z x
      (by rw [← Category.assoc, whiskerRight_insertAt, Category.assoc, ← Category.assoc
        (insertAt _ _) v, hy]) hy)
  rw [← key 0 z h0, ← key 1 z' h1]
  exact isHomotopic_strictPointed_map _ v (boundary_to_base c v).symm Z x

/-- The cell at the line through the origin is the labelled point. -/
theorem bandCellMap_pointElement (b : Bool) :
    bandCellMap (pointElement c b) = pieceDesc (spherePlane c 1) bandOpen (arcLabel c b)
      (pathStart_arcLabel c b) (arcLabel_mem_bandOpen c b) := by
  refine (cancel_mono (labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).ι).1
    (representable_hom_ext ?_)
  have key : ∀ (K : Fin (c + 1 + (0 + 1)) → SimplexCategory)
      (h : K = HigherCat.cellIndex (c + 2) (c + 1)),
      ((Labelled (pathStart (spherePlane c (0 + 1)))).map (eqToHom h.symm).op).app (op ⦋0⦌)
          (LabelledSimplex.point _ (arcLabel c b) (pathStart_arcLabel c b)
            (fun i ↦ (K i).len) 0) =
        labelledPoint _ (arcLabel c b) (pathStart_arcLabel c b) := by
    rintro _ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Labelled (pathStart (spherePlane c (0 + 1)))).map_id _) (op ⦋0⦌)) _
  have hd := desc_app_id (X := Labelled (pathStart (spherePlane c (0 + 1))))
    (a := HigherCat.cellIndex (c + 1 + (0 + 1)) (c + 1))
    (labelledPoint (pathStart (spherePlane c (0 + 1))) (arcLabel c b) (pathStart_arcLabel c b))
  refine Eq.trans ?_ hd.symm
  refine Eq.trans ?_ (key _ (planeIndex_edge c))
  have hg := cubeCell_corep_app c (op (HigherCat.cellIndex (c + 2) (c + 1))) (op ⦋0⦌)
    (ULift.up (𝟙 _))
  change (((elementHom (pointElement c b)).app _).app (op ⦋0⦌)
    ((((cubeCell c).hom ≫ (cubeCorep c (DualPart.cellIndex 1 0)).hom).app
      (op (HigherCat.cellIndex (c + 2) (c + 1)))).app (op ⦋0⦌) (ULift.up (𝟙 _)))).1 = _
  rw [hg]
  refine (congrArg Subtype.val (?_ : _ = ((bandTangles c).map
    (eqToHom (planeIndex_edge c).symm).op).app (op ⦋0⦌) (pointElement c b))).trans ?_
  · change ((bandTangles c).obj _).map _ (((bandTangles c).map _).app (op ⦋0⦌) _) = _
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id_apply]
    exact congrArg (fun t ↦ ((bandTangles c).map t).app (op ⦋0⦌) (pointElement c b))
      (congrArg Quiver.Hom.op (Category.id_comp _))
  · exact congrArg (((Labelled (pathStart (spherePlane c (0 + 1)))).map
      (eqToHom (planeIndex_edge c).symm).op).app (op ⦋0⦌)) (val_pointElement c b)

/-- **At the line through the origin it is the value at the labelled point.** -/
theorem bandEnd_pointElement (b : Bool) :
    bandEnd Z x (pointElement c b) =
      strictPointed (emptyBand c (0 + 1)) Z x ≫ evArc c Z x b := by
  refine congrArg (strictPointed _ Z x ≫ ·)
    (pointedMapSpace_map_congr Z x ?_ (bandCellMap_pointElement b))
  refine (cancel_mono (emptyBand c (0 + 1))).1 ((bandCellMap_to_base _).trans ?_)
  rw [bandCellMap_pointElement]
  exact (cancel_mono (openSub (spherePlane c 1) bandOpen).ι).1
    (cellBoundary_labelledPointMap (arcLabel c b) (pathStart_arcLabel c b))

/-- **At an arc it is homotopic to the value at the labelled point.** -/
theorem isHomotopic_bandEnd_arc (b : Bool) :
    Canon.IsHomotopic (bandEnd Z x (bandArc c b))
      (strictPointed (emptyBand c (0 + 1)) Z x ≫ evArc c Z x b) := by
  rw [← bandEnd_pointElement, ← arcStage_one]
  refine (isHomotopic_bandEnd Z x (arcStageEdge c b)).trans ?_
  rw [arcStage_zero]
  exact isHomotopic_bandEnd Z x (slideEdge c b)

variable {Z} (S' : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS' : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S'.Mem a ↔ IsConstant (a.unop 0))
  (hZ : Canon.IsInjectivelyFibrant Z) (hT : IsTangleTarget (c + 1) Z)
  (hev : EvOriginEquivalence (c + 1) 1)

include hZ hT hev in
/-- **The based edges at the two arcs are a weak equivalence.** -/
theorem isWeakEquivalence_lift_bandEdgeReading :
    Canon.IsWeakEquivalence (lift (bandEdgeReading S hS Z x (bandArc c false))
      (bandEdgeReading S' hS' Z x (bandArc c true))) := by
  have : SSet.KanComplex (kEnd (c + 1) Z x) :=
    Local.kanComplex_pointedMapSpace _ hZ.kanComplex_obj x
  refine (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    ((Bridge.isWeakEquivalence_iff _).1 (((Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_basedEdgeEnd S hS x hZ)).tensorHom ((Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_basedEdgeEnd S' hS' x hZ))))
    ((Bridge.isWeakEquivalence_iff _).1 ?_))
  rw [CartesianMonoidalCategory.lift_map, bandEdgeReading_basedEdgeEnd,
    bandEdgeReading_basedEdgeEnd]
  refine Canon.IsWeakEquivalence.congr_isHomotopic ?_
    (CobordismLow.Slices.isHomotopic_lift (isHomotopic_bandEnd_arc Z x false)
      (isHomotopic_bandEnd_arc Z x true)).symm
  rw [← CartesianMonoidalCategory.comp_lift]
  exact ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_strictPointed hZ x)).comp
    (isWeakEquivalence_lift_evArc c x hT hev)

include hZ hT hev in
/-- **On a half the based edge at either arc is a weak equivalence.** -/
theorem isWeakEquivalence_restrict_bandEdgeReading (v : RadiusSphere 1)
    (hv : bandSet 0 ⊆ offPole 1 v) (b : Bool) :
    Canon.IsWeakEquivalence
      (strictMap (i := emptyBand c (0 + 1) ≫ Local.Sub.homOfLE
          (labelSub_mono _ fun _ hz => hv hz)) (i' := emptyBand c (0 + 1)) (𝟙 _)
        (Local.Sub.homOfLE (labelSub_mono _ fun _ hz => hv hz))
        (Category.id_comp _).symm Z x ≫ bandEdgeReading S hS Z x (bandArc c b)) := by
  refine (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_basedEdgeEnd S hS x hZ) ((Bridge.isWeakEquivalence_iff _).1 ?_))
  rw [Category.assoc]
  refine (congrArg (fun g ↦ Canon.IsWeakEquivalence (_ ≫ g))
    (bandEdgeReading_basedEdgeEnd S hS Z x (bandArc c b))).mpr ?_
  refine Canon.IsWeakEquivalence.congr_isHomotopic ?_
    ((isHomotopic_bandEnd_arc Z x b).precomp _).symm
  exact isWeakEquivalence_strictMap_comp _ hZ x _ ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_restrict_evArc c x hT hev v hv b))

end TangleGeneral.Values
