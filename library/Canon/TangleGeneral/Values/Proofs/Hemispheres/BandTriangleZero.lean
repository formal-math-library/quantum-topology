import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangle

/-!
# The triangle of a band in dimension zero

For the circle the doubly split middle face is two points at the ends and nothing between.  So the
triangle of a theory on the band has all three vertices at the base, and again its long edge is
the value at the band.

## Main definitions

* `TangleGeneral.Values.bandTriangleZero`: the triangle.

## Main results

* `TangleGeneral.Values.bandTriangleZero_base`, `bandTriangleZero_long`
* `TangleGeneral.Values.truncatedBandTriangleZero_middle`: its middle vertex is the base.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable (c : ℕ)

/-- The numbers of windows less one over the triangle, in dimension zero. -/
theorem isTriangleCount_zero : IsTriangleCount c 0 fun i : Fin (c + 1 + (0 + 1)) =>
    ((planeIndex c).obj (DualPart.cellIndex 2 0) i).len := fun i => by
  refine (len_planeIndex c (DualPart.cellIndex 2 0) i).trans ?_
  change (if (i : ℕ) < c then 1 else if (i : ℕ) = c then 2 else 0) = _
  split_ifs <;> omega

/-- The doubly split middle face, in the band. -/
def triangleElementZero :
    ((labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram.obj
      (op ((planeIndex c).obj (DualPart.cellIndex 2 0)))) _⦋0⦌ :=
  ⟨triangleFace (isTriangleCount_zero c), (isTriangleCount_zero c).label_mem_band⟩

/-- The sides are sent to empty tangles. -/
theorem triangleZero_sides_to_base :
    ((cubeSides c outerVertices).ι ≫ cubeElement c (triangleElementZero c) ≫
        bandIntervals c (0 + 1)) ≫ emptyBand c (0 + 1) =
      (cubeSides c outerVertices).ι ≫ cubeElement c (triangleElementZero c) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
  refine cubeElement_mem c (triangleElementZero c) outerVertices
    (fun {d' l'} u => (u.1 : LabelledSimplex (pathStart (spherePlane c (0 + 1)))
      (fun i => (d'.unop i).len) l'.unop.len).M = ∅)
    (fun {d' l'} f hf => ?_) w.1 w.2
  have hz : (LabelledSimplex.reindex (k' := fun i : Fin (c + 1 + (0 + 1)) => (d'.unop i).len)
      (fun i => (f.unop i).toOrderHom) (triangleFace (isTriangleCount_zero c))).M = ∅ := by
    rcases outerVertices_sides _ f hf with ⟨i, hi, hc⟩ | ⟨v, hv, hf'⟩
    · exact (isTriangleCount_zero c).reindex_M_eq_empty _ i (fun x => hc x 0)
        (Or.inl (by omega))
    · exact (isTriangleCount_zero c).reindex_M_eq_empty _ ⟨c, by omega⟩
        (fun y => Fin.ext ((hf' y).trans (hf' 0).symm))
        (Or.inr ⟨by simp, hv.imp (hf' 0).trans (hf' 0).trans⟩)
  exact Set.eq_empty_of_forall_notMem fun p hp =>
    (Set.eq_empty_iff_forall_notMem.1 hz) _ hp

variable (X : Local.Diagram (c + 1 + 0 + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The value at the doubly split middle face, in the based plane of the truncation. -/
def truncatedBandTriangleZero : basedBand c 0 X x ⟶
    (basedPlane c ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
      (truncationBase X x)).obj (op (DualPart.cellIndex 2 0)) :=
  strictTranspose (emptyBand c (0 + 1)) X x ≫
    basedValue outerVertices (cubeElement _ (triangleElementZero c)) _
      (triangleZero_sides_to_base c) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
      (truncationBase X x)

/-- **The triangle of a theory on the band** in the bottom plane of the based solid. -/
def bandTriangleZero : basedBand c 0 X x ⟶
    (bottomPlane (basedSolid c X x)).obj (op (DualPart.cellIndex 2 0)) :=
  truncatedBandTriangleZero c X x ≫
    (bottomPlaneBasedSolidIso c X x).inv.app (op (DualPart.cellIndex 2 0))

/-- **Its outer vertices are the base.** -/
theorem bandTriangleZero_base (v : Fin 2) :
    bandTriangleZero c X x ≫
        (bottomPlane (basedSolid c X x)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint c X x)) _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (truncatedBandTriangleZero c X x ≫ ·)
    ((bottomPlaneBasedSolidIso _ X x).inv.naturality (triangleVertex (![0, 2] v))).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (strictTranspose _ _ _ ≫ ·)
    (basedValue_map_based _ _ _ _ _ _ (triangleVertex (![0, 2] v)) fun a => ?_)))).trans ?_
  rotate_left
  rw [SSet.comp_const, SSet.const_comp]
  · exact congrArg SSet.const (bottomPlaneBasedSolidIso_inv_objPoint _ X x _)
  · fin_cases v
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

/-- The middle window of the doubly split middle face of the circle is empty. -/
theorem reindex_middle_M_eq_empty {k' : Fin (c + 1 + (0 + 1)) → ℕ}
    (g : ∀ i, Fin (k' i + 1) →o
      Fin (((planeIndex c).obj (DualPart.cellIndex 2 0) i).len + 1))
    (hg : ∀ (i : Fin (c + 1 + (0 + 1))), (i : ℕ) = c → ∀ y, (g i y : ℕ) = 1) :
    ((triangleFace (isTriangleCount_zero c)).reindex g).M = ∅ := by
  rw [triangleFace, reindex_sphereSimplex]
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hq : IsZero _ (sphereEqn c) x.2 := hx
  have hsq : ∀ r : Fin (0 + 1 + 1), x.2.1 (sphereAxis c r) ^ 2 < (1 / 4) ^ 2 := fun r => by
    obtain ⟨h₁, h₂⟩ := hq.2.2 (sphereAxis c r)
    have e := isTriangleCount_zero c (sphereAxis c r)
    have h₀ := (g (sphereAxis c r) 0).is_lt
    have hl := (g (sphereAxis c r) (Fin.last _)).is_lt
    have hr := r.is_lt
    change centredMark _ (g (sphereAxis c r) 0) - 1 / 4 < _ at h₁
    change _ < centredMark _ (g (sphereAxis c r) (Fin.last _)) + 1 / 4 at h₂
    obtain hr' | hr' : (r : ℕ) = 0 ∨ (r : ℕ) = 1 := by omega
    · have hc : ((sphereAxis c r : Fin (c + 1 + (0 + 1))) : ℕ) = c := by simp [sphereAxis, hr']
      rw [if_neg (by omega), if_pos (by omega)] at e
      dsimp only at e
      norm_num [centredMark, hg _ hc, e] at h₁ h₂
      exact sq_lt_sq' (by linarith) (by linarith)
    · have hc : ((sphereAxis c r : Fin (c + 1 + (0 + 1))) : ℕ) = c + 1 := by
        simp [sphereAxis, hr']
      rw [if_neg (by omega), if_neg (by omega)] at e
      dsimp only at e
      have z₀ : (g (sphereAxis c r) 0 : ℕ) = 0 := by omega
      have zl : (g (sphereAxis c r) (Fin.last _) : ℕ) = 0 := by omega
      norm_num [centredMark, z₀, zl, e] at h₁ h₂
      exact sq_lt_sq' (by linarith) (by linarith)
  have h₃ := hq.2.1
  simp only [sphereEqn] at h₃
  have h₄ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hsq r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₄
  push_cast at h₄
  linarith

/-- **Its middle vertex is the base.** -/
theorem truncatedBandTriangleZero_middle :
    truncatedBandTriangleZero c X x ≫
        (basedPlane c ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X)
          (truncationBase X x)).map (triangleVertex 1) =
      SSet.const (objPoint (basedPoint c _ (truncationBase X x)) _) := by
  let y := ((labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram.map
    ((planeIndex c).map (triangleVertex 1).unop).op).app (op ⦋0⦌) (triangleElementZero c)
  let g : (cube c).obj (mapSpace.corep (op (DualPart.cellIndex 0 0))) ⟶ _ := cubeElement c y
  let all : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 0 0))) :=
    imageSub (𝟙 (op (DualPart.cellIndex 0 0)))
  have w : ((cubeSides c all).ι ≫ g ≫ bandIntervals c (0 + 1)) ≫ emptyBand c (0 + 1) =
      (cubeSides c all).ι ≫ g := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
      ConcreteCategory.hom_ext _ _ fun w => ?_)
    refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
    refine cubeElement_mem c y all
      (fun {d' l'} u => (u.1 : LabelledSimplex (pathStart (spherePlane c (0 + 1)))
        (fun i => (d'.unop i).len) l'.unop.len).M = ∅)
      (fun {d' l'} f _ => ?_) w.1 w.2
    have hz : (LabelledSimplex.reindex (k' := fun i : Fin (c + 1 + (0 + 1)) => (d'.unop i).len)
        (fun i => (f.unop i).toOrderHom)
        (LabelledSimplex.reindex
          (k' := fun i : Fin (c + 1 + (0 + 1)) =>
            ((planeIndex c).obj (DualPart.cellIndex 0 0) i).len)
          (fun i => ((planeIndex c).map (triangleVertex 1).unop i).toOrderHom)
          (triangleFace (isTriangleCount_zero c)))).M = ∅ := by
      rw [LabelledSimplex.reindex_comp]
      exact reindex_middle_M_eq_empty c _ fun i hi y =>
        (planeIndex_map_first c (triangleVertex 1).unop (fun _ => 1) (fun _ => rfl) i _).trans
          (if_pos hi)
    exact Set.eq_empty_of_forall_notMem fun p hp =>
      (Set.eq_empty_iff_forall_notMem.1 hz) _ hp
  refine (Category.assoc _ _ _).trans ((congrArg (strictTranspose _ _ _ ≫ ·)
    ((basedValue_map _ _ _ (triangleZero_sides_to_base c) _ _ (triangleVertex 1) (w' := w)
      (cube_map_cubeElement c _ _)).trans ?_)).trans (SSet.comp_const _ _))
  refine Eq.trans ?_ (basedValue_map_based all g _ w _ _
    (𝟙 (op (DualPart.cellIndex 0 0))) fun a => ⟨a, rfl⟩)
  exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

/-- **The long edge is the value at the band.** -/
theorem bandTriangleZero_long :
    bandTriangleZero c X x ≫ (bottomPlane (basedSolid c X x)).map (triangleEdge 1) =
      bandValue c 0 X x ≫ (eqToHom (basedPlane_succ c X x)).app _ ≫
        lowerVertex _ (basedSolidPoint c X x) := by
  let j := c
  have := mono_solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 1 0)))
  refine (cancel_mono (solidVal j X x
    (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 1 0))))).1 ?_
  have hv : bandTriangleZero c X x ≫
      solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 2 0))) ≫
        X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0)))) =
      pullback.fst _ _ ≫ mapSpace.precomp (elementHom
          (A := forgetTime (c + 1) (0 + 1) ⋙
            (labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram)
          (J := op
            ((appendZeroFunctor (j + 2) 1).obj ((planeIndex j).obj (DualPart.cellIndex 2 0))))
          (((labelSub (pathStart (spherePlane c (0 + 1))) (bandLabels c (0 + 1))).toDiagram.map
            ((appendInitAdjunction (c + 1 + (0 + 1))).unit.app _)).app _ (triangleElementZero c)))
          X ≫
        (mapSpace.evalCorep _ X).hom := by
    refine ((congrArg (bandTriangleZero c X x ≫ ·)
      (bottomPlaneBasedSolidIso_planeVal j X x (DualPart.cellIndex 2 0)).symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (truncatedBandTriangleZero c X x ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (Iso.inv_hom_id_app (bottomPlaneBasedSolidIso j X x) _)).trans
          (Category.id_comp _)))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (strictTranspose _ _ _ ≫ ·)
      (basedValue_planeVal outerVertices (cubeElement j (triangleElementZero c)) _
        (triangleZero_sides_to_base c) _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)))
    refine Eq.trans (congrArg (fun t => (mapSpace.adjointIso _ _ _).inv ≫
      mapSpace.precomp t _ ≫ _) (Iso.inv_hom_id_assoc _ _)) ?_
    exact adjointIso_inv_precomp_elementHom X _ (triangleElementZero c)
  have hb : bandValue c 0 X x ≫ planeVal (j + 1) X x (op (DualPart.cellIndex 0 0)) =
      pullback.fst _ _ ≫ mapSpace.precomp (elementHom (bandElement c 0)) X ≫
        (mapSpace.evalCorep _ X).hom := by
    refine (basedValue_planeVal _ _ _ _ X x).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)
    exact congrArg (fun t => mapSpace.precomp t X ≫ _) (Iso.inv_hom_id_assoc _ _)
  refine Eq.trans (?_ : _ = (bandTriangleZero c X x ≫
      solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 2 0))) ≫
        X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0))))) ≫
      X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0))).symm ≫
        (solidIndex j).op.map ((appendZeroFunctor 2 1).op.map (triangleEdge 1))))
    (Eq.trans ?_ (?_ : (bandValue c 0 X x ≫ planeVal (j + 1) X x
      (op (DualPart.cellIndex 0 0))) ≫
      X.map (eqToHom (congrArg
          (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory) ↦
          op (F.obj (DualPart.cellIndex 0 0))) (planeIndex_succ j)) ≫
        (solidIndex j).op.map (eqToHom (congrArg op loopVertexIndex))) = _))
  · refine ((Category.assoc _ _ _).trans ((congrArg (bandTriangleZero c X x ≫ ·)
      (solidVal_naturality j X x ((appendZeroFunctor 2 1).op.map (triangleEdge 1)))).trans
        (Category.assoc _ _ _).symm)).trans ?_
    exact (map_eqToHom_cancel X (bandTriangleZero c X x ≫ solidVal j X x _) _ _).symm.trans
      (congrArg (· ≫ _) (Category.assoc _ _ _))
  · refine (congrArg (· ≫ _) hv).trans (Eq.trans ?_ (congrArg (· ≫ _) hb).symm)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans ((precomp_elementHom_map _ _).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (precomp_elementHom_map _ _)).symm))
    refine congrArg (fun z => mapSpace.precomp (elementHom z) X ≫ _) ?_
    refine Subtype.ext ?_
    refine (LabelledSimplex.reindex_comp _ _ _).trans
      (((isTriangleCount_zero c).reindex_long _ _ ?_ ?_ ?_).trans
        (LabelledSimplex.reindex_comp _ _ _).symm)
    · intro i
      refine (congrArg (fun L : Fin (j + 3) → SimplexCategory => (L i.castSucc).len)
        (solidIndex_appendZero j (DualPart.cellIndex 1 0))).trans ?_
      refine (congrArg SimplexCategory.len (appendZeroFunctor_obj_castSucc _ _ _)).trans
        ((len_planeIndex j (DualPart.cellIndex 1 0) i).trans ?_)
      change (if (i : ℕ) < c then 1 else if (i : ℕ) = c then 1 else 0) = _
      split_ifs <;> omega
    · intro i y
      refine (toOrderHom_unit _ _ i _).trans ?_
      refine (toOrderHom_unop_eqToHom _ i.castSucc _).trans ?_
      refine (solidIndex_map_first j _ (2 * ·) appendZero_longEdge i.castSucc y).trans ?_
      change (if (i : ℕ) = c then 2 * (y : ℕ) else (y : ℕ)) = _
      split_ifs <;> omega
    · intro i y
      change _ + _ = _
      exact congrArg (· + _) ((toOrderHom_unop_eqToHom _ i.castSucc _).trans
        (toOrderHom_map_eqToHom (solidIndex j).op (congrArg op loopVertexIndex) i.castSucc y))
  · refine Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (bandValue c 0 X x ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    refine Eq.trans ((congrArg (planeVal (j + 1) X x _ ≫ ·) (X.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (planeVal_succ j X x (DualPart.cellIndex 0 0)).symm).trans (Category.assoc _ _ _)))) ?_
    refine (congrArg ((basedPlaneToEdgePlane j X x).app _ ≫ ·)
      (solidVal_naturality j X x (eqToHom (congrArg op loopVertexIndex))).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ solidVal j X x _)
      (Category.assoc _ _ _))

end TangleGeneral.Values
