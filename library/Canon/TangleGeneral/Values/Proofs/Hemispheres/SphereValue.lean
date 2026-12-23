import Canon.TangleGeneral.Values.Proofs.BaseStep.Boundary
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Values

/-!
# Theories on the boundary sphere, read in the based plane

A theory on the tangles labelled in the boundary sphere of a cap, constant on empty tangles, has at
the sphere split in its halves the value of a triangle of the based plane with both outer vertices
at the base, whose short edges are the values of its restrictions at the halves.  So it reads as
the boundary of a cap whose sides are those of the two halves.

## Main definitions

* `TangleGeneral.Values.sphereValue`: the triangle.
* `TangleGeneral.Values.sphereBoundary`: the boundary of a cap with this triangle.

## Main results

* `TangleGeneral.Values.sphereValue_south`, `sphereValue_north`: its short edges.
* `TangleGeneral.Values.sphereBoundary_sides`: **its sides are those of the restrictions.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (cornerBoundary cornerSides_le)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A map of cells in the first direction of the plane acts on the cube only there. -/
theorem planeIndex_map_first (j : ℕ) {p q : ℕ}
    (f : DualPart.cellIndex p 0 ⟶ DualPart.cellIndex q 0) (F : ℕ → ℕ)
    (hF : ∀ y : Fin (p + 1), (((f 0).toOrderHom : Fin (p + 1) →o Fin (q + 1)) y : ℕ) = F y)
    (i : Fin (j + 2)) (y : Fin (((planeIndex j).obj (DualPart.cellIndex p 0) i).len + 1)) :
    (((planeIndex j).map f i).toOrderHom y : ℕ) = if (i : ℕ) = j then F y else (y : ℕ) := by
  induction j with
  | zero =>
    fin_cases i
    · exact hF y
    · exact (Nat.lt_one_iff.1 (((f 1).toOrderHom y).is_lt)).trans
        ((Nat.lt_one_iff.1 y.is_lt).symm.trans (if_neg (by decide)).symm)
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      refine (ih i y).trans ?_
      simp

/-- A simplex of the sides over a union of parts is one over one of them. -/
theorem mem_cubeSides_union {W : Local.Diagram 2} (S T : Local.Sub W) (j : ℕ)
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (w : (((cube j).obj W).obj d).obj l) (h : (cubeSides j (S.union T)).Mem w) :
    (cubeSides j S).Mem w ∨ (cubeSides j T).Mem w := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (ih _ h).imp Or.inr Or.inr

variable (c m : ℕ)

/-- The whole sphere. -/
def sphereElement : ((forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1)))).obj
    (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)))) _⦋0⦌ :=
  splitPart c m (a := 2) (b := 0) (by omega)

/-- The empty tangles, as the base of the sphere. -/
def emptySphereSlices : forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  Functor.whiskerLeft _ (emptyLabelled _)

/-- The intervals of the tangles, over the slices. -/
def sphereIntervals : forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) ⟶
    forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) :=
  Functor.whiskerLeft _ (labelledIntervals _)

/-- The outer vertices of the triangle. -/
abbrev outerVertices : Local.Sub (Canon.mapSpace.corep (op (DualPart.cellIndex 2 0))) :=
  (imageSub (triangleVertex 0)).union (imageSub (triangleVertex 2))

/-- A simplex of the sides over the ends has a constant entry before the last two or is at an end
in the first of them. -/
theorem outerVertices_sides (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex j).obj (DualPart.cellIndex 2 0)) ⟶ d) {l : SimplexCategoryᵒᵖ}
    (h : (cubeSides j outerVertices).Mem (((cubeCorep j _).inv.app d).app l f)) :
    (∃ i : Fin (j + 2), (i : ℕ) < j ∧ IsConstant (f.unop i)) ∨
      ∃ v : ℕ, (v = 0 ∨ v = 2) ∧ ∀ y,
        ((f.unop (⟨j, Nat.lt_add_of_pos_right Nat.two_pos⟩ : Fin (j + 2))).toOrderHom y : ℕ) =
          v := by
  have key : ∀ v : Fin 3, ((v : ℕ) = 0 ∨ (v : ℕ) = 2) →
      (cubeSides j (imageSub (triangleVertex v))).Mem (((cubeCorep j _).inv.app d).app l f) →
      (∃ i : Fin (j + 2), (i : ℕ) < j ∧ IsConstant (f.unop i)) ∨
        ∃ v : ℕ, (v = 0 ∨ v = 2) ∧ ∀ y,
          ((f.unop (⟨j, Nat.lt_add_of_pos_right Nat.two_pos⟩ : Fin (j + 2))).toOrderHom y : ℕ) =
            v := fun v hv h => by
    rcases mem_cubeSides_imageSub j (triangleVertex v).unop f h with h | ⟨g, hg⟩
    · exact Or.inl h
    · refine Or.inr ⟨v, hv, fun y => ?_⟩
      subst hg
      exact (planeIndex_map_first j (triangleVertex v).unop (fun _ ↦ v) (fun _ ↦ rfl)
        ⟨j, by omega⟩ _).trans (if_pos rfl)
  rcases mem_cubeSides_union _ _ _ _ h with h | h
  exacts [key 0 (Or.inl rfl) h, key 2 (Or.inr rfl) h]

/-- The sides of the cube over the sphere are empty tangles. -/
theorem sphereElement_sides {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)) ⟶ d) {l : SimplexCategoryᵒᵖ}
    (h : (cubeSides (c + 1 + m) outerVertices).Mem
      (((cubeCorep (c + 1 + m) _).inv.app d).app l f)) :
    ((splitPart c m (a := 2) (b := 0) (by omega)).reindex (sliceMaps c m f)).M = ∅ := by
  rcases outerVertices_sides (c + 1 + m) f h with ⟨i, hi, hc⟩ | ⟨v, hv, e⟩
  · exact splitPart_constant c m _ f hi hc
  · refine splitPart_face_M_eq_empty c m _ _ ⟨c + 1 + m, by omega⟩
      (fun y ↦ Fin.ext ((e y).trans (e 0).symm)) (Or.inr ?_)
    have := e 0
    change ((f.unop (⟨c + 1 + m, by omega⟩ : Fin (c + 1 + m + 2))).toOrderHom 0 : ℕ) + 0 = 0 ∨
      ((f.unop (⟨c + 1 + m, by omega⟩ : Fin (c + 1 + m + 2))).toOrderHom 0 : ℕ) + 0 = 2
    omega

/-- The sides are sent to empty tangles. -/
theorem sphere_sides_to_base :
    ((cubeSides (c + 1 + m) outerVertices).ι ≫ cubeElement (c + 1 + m) (sphereElement c m) ≫
        sphereIntervals c m) ≫ emptySphereSlices c m =
      (cubeSides (c + 1 + m) outerVertices).ι ≫ cubeElement (c + 1 + m) (sphereElement c m) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine emptyLabelled_intervals _ _ ?_
  refine cubeElement_mem (c + 1 + m) (sphereElement c m) outerVertices
    (fun {d' l'} u => (u : LabelledSimplex (pathStart (spherePlane c (m + 1)))
      (fun i => (((forgetTime (c + 1) (m + 1)).obj d').unop i).len) l'.unop.len).M = ∅)
    (fun {d' l'} f hf => ?_) w.1 w.2
  exact Set.eq_empty_of_forall_notMem fun p hp =>
    (Set.eq_empty_iff_forall_notMem.1 (sphereElement_sides c m f hf)) _ hp

variable (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Theories on the sphere**, constant on empty tangles. -/
abbrev basedSphere : SSet.{0} :=
  strictBased (emptySphereSlices c m) X x

/-- In either half the empty tangles are those of the sphere. -/
theorem emptyHalfSlices_ι (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) :
    emptyHalfSlices c m v h ≫ Functor.whiskerLeft _ (halfSub c (m + 1) v).ι =
      emptySphereSlices c m :=
  (Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerLeft _) (emptyBand_ι c (m + 1) h))

/-- Restriction of theories on the sphere to a half. -/
abbrev restrictToHalf (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) : basedSphere c m X x ⟶ basedHalf c m X x v h :=
  strictRestrict (Functor.whiskerLeft _ (halfSub c (m + 1) v).ι) (i' := emptyHalfSlices c m v h)
    (emptyHalfSlices_ι c m v h) X x

/-- **The value at the split sphere.** -/
def sphereValue : basedSphere c m X x ⟶
    (basedPlane (c + 1 + m) X x).obj (op (DualPart.cellIndex 2 0)) :=
  basedValue outerVertices (cubeElement _ (sphereElement c m)) _ (sphere_sides_to_base c m) X x

/-- Its outer vertices are the base. -/
theorem sphereValue_base (i : Fin 2) :
    sphereValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (triangleVertex (![0, 2] i)) =
      SSet.const (objPoint (basedPoint (c + 1 + m) X x) _) := by
  refine basedValue_map_based _ _ _ _ X x (triangleVertex (![0, 2] i)) fun a => ?_
  fin_cases i
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

/-- Selecting a short edge of the triangle gives a half. -/
theorem splitPart_edge (v : Fin 3) (b : ℕ) (hb : 1 + b ≤ 2)
    (hv : ∀ y : Fin 2, ((SimplexCategory.δ v).toOrderHom y : ℕ) = (y : ℕ) + b) :
    (splitPart c m (a := 2) (b := 0) (by omega)).reindex
        (sliceMaps c m ((planeIndex (c + 1 + m)).map (triangleEdge v).unop).op) =
      splitPart c m (a := 1) (b := b) hb := by
  rw [splitPart, LabelledSimplex.reindex_comp]
  refine congrArg (fun g => LabelledSimplex.reindex g (splitSphere c (m + 1) 0))
    (funext fun i => OrderHom.ext _ _ (funext fun y => Fin.ext ?_))
  change (((planeIndex (c + 1 + m)).map (triangleEdge v).unop i.castSucc).toOrderHom y : ℕ) +
    (if (i : ℕ) = c + (m + 1) then 0 else 0) =
      (y : ℕ) + (if (i : ℕ) = c + (m + 1) then b else 0)
  rw [planeIndex_map_first (c + 1 + m) (triangleEdge v).unop (· + b) hv i.castSucc y]
  have := i.is_lt
  simp only [Fin.val_castSucc, ite_self, add_zero]
  split_ifs <;> omega

/-- The value at a cube in a half after restriction is that at its image in the sphere. -/
theorem restrictToHalf_value (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (S : Local.Sub (Canon.mapSpace.corep J))
    (g : (cube (c + 1 + m)).obj (Canon.mapSpace.corep J) ⟶
      forgetTime (c + 1) (m + 1) ⋙ (halfSub c (m + 1) v).toDiagram)
    (g₀ : (cubeSides (c + 1 + m) S).toDiagram ⟶
      forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)))
    (w : g₀ ≫ emptyHalfSlices c m v h = (cubeSides (c + 1 + m) S).ι ≫ g) :
    ∃ w', restrictToHalf c m X x v h ≫ basedValue S g g₀ w X x =
      basedValue S (g ≫ Functor.whiskerLeft _ (halfSub c (m + 1) v).ι) g₀
        (i := emptySphereSlices c m) w' X x :=
  ⟨by rw [← emptyHalfSlices_ι c m v h, ← Category.assoc, w, Category.assoc]; rfl,
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (basedReading_restrict _ _ _ _ X x _ _ rfl))⟩

/-- **The first short edge is the value at the lower half.** -/
theorem sphereValue_south :
    sphereValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (triangleEdge 2) =
      restrictToHalf c m X x _ (bandSub_le_south c (m + 1)) ≫ lowerValue c m X x := by
  obtain ⟨w', e⟩ := restrictToHalf_value c m X x _ (bandSub_le_south c (m + 1))
    (imageSub (edgeEnd 0)) (cubeElement _ (lowerElement c m)) _
    (sides_to_base c m _ _ rfl _ _ fun {_} f {_} h => lowerElement_sides c m f h)
  refine Eq.trans ?_ e.symm
  exact basedValue_map _ _ _ _ X x (triangleEdge 2) ((cube_map_cubeElement _ _ _).trans
    ((congrArg (cubeElement _) (splitPart_edge c m 2 0 (by omega) (by decide))).trans
      (elementHom_cubeElement_comp _ (lowerElement c m) _).symm))

/-- **The last short edge is the value at the upper half.** -/
theorem sphereValue_north :
    sphereValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (triangleEdge 0) =
      restrictToHalf c m X x _ (bandSub_le_north c (m + 1)) ≫ upperValue c m X x := by
  obtain ⟨w', e⟩ := restrictToHalf_value c m X x _ (bandSub_le_north c (m + 1))
    (imageSub (edgeEnd 1)) (cubeElement _ (upperElement c m)) _
    (sides_to_base c m _ _ rfl _ _ fun {_} f {_} h => upperElement_sides c m f h)
  refine Eq.trans ?_ e.symm
  exact basedValue_map _ _ _ _ X x (triangleEdge 0) ((cube_map_cubeElement _ _ _).trans
    ((congrArg (cubeElement _) (splitPart_edge c m 0 1 (by omega) (by decide))).trans
      (elementHom_cubeElement_comp _ (upperElement c m) _).symm))

/-- **The boundary of a cap read from a theory on the sphere.** -/
def sphereBoundary : basedSphere c m X x ⟶
    mapSpace (shape cornerBoundary).toDiagram (basedPlane (c + 1 + m) X x) :=
  boundaryReading (sphereValue c m X x) (sphereValue_base c m X x)

/-- Restrictions along two ways into a diagram agree. -/
theorem strictRestrict_comp_congr {N : ℕ} {A₀ A B₁ B₂ C : Local.Diagram N} {i : A₀ ⟶ A}
    {i₁ : A₀ ⟶ B₁} {i₂ : A₀ ⟶ B₂} {i' : A₀ ⟶ C} {h₁ : B₁ ⟶ A} {h₂ : B₂ ⟶ A} {k₁ : C ⟶ B₁}
    {k₂ : C ⟶ B₂} (w₁ : i₁ ≫ h₁ = i) (w₂ : i₂ ≫ h₂ = i) (v₁ : i' ≫ k₁ = i₁) (v₂ : i' ≫ k₂ = i₂)
    (e : k₁ ≫ h₁ = k₂ ≫ h₂) (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X) :
    strictRestrict h₁ w₁ X x ≫ strictRestrict k₁ v₁ X x =
      strictRestrict h₂ w₂ X x ≫ strictRestrict k₂ v₂ X x := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [strictRestrict, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc]
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, e]

/-- The two restrictions agree on the band. -/
theorem restrictToHalf_band :
    restrictToHalf c m X x _ (bandSub_le_south c (m + 1)) ≫ restrictToBand c m X x _ _ =
      restrictToHalf c m X x _ (bandSub_le_north c (m + 1)) ≫ restrictToBand c m X x _ _ :=
  strictRestrict_comp_congr _ _ _ _ ((Functor.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (Functor.whiskerLeft _) ((Sub.homOfLE_ι _).trans (Sub.homOfLE_ι _).symm)).trans
      (Functor.whiskerLeft_comp _ _ _))) X x

/-- **Its sides are those of the restrictions to the halves.** -/
theorem sphereBoundary_sides :
    sphereBoundary c m X x ≫ mapSpace.precomp (shapeMap cornerSides_le) _ =
      sidesReading (lowerValue_base c m X x) (upperValue_base c m X x) (lowerValue_band c m X x)
        (upperValue_band c m X x) (restrictToHalf_band c m X x) :=
  boundaryReading_sides _ _ _ _ _ _ (sphereValue_south c m X x) (sphereValue_north c m X x)

end TangleGeneral.Values
