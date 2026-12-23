import Canon.TangleGeneral.Slices.Proofs.Suspension
import Canon.TangleGeneral.Values.Proofs.BaseStep.Halves
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Faces
import Canon.TangleGeneral.Values.Proofs.Hemispheres.GluePointed
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeElements

/-!
# Theories on the halves, read in the based plane

A theory on the tangles labelled in a half of the boundary sphere, constant on empty tangles, has
at the half the value of an edge of the based plane, out of the base for the lower half and into
it for the upper one; on the band its value at the common face is the vertex between them.  These
are the values from which the sides of a cap are read.

## Main definitions

* `TangleGeneral.Values.basedHalf`, `basedBand`: theories constant on empty tangles.
* `TangleGeneral.Values.lowerValue`, `upperValue`, `bandValue`: their values.

## Main results

* `TangleGeneral.Values.lowerValue_base`, `upperValue_base`: the outer ends are the base point.
* `TangleGeneral.Values.lowerValue_band`, `upperValue_band`: the inner ends are the band's value.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

section Empty

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  (a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))

/-- The intervals of labelled tangles. -/
def labelledIntervals : Labelled a ⟶ IntN (e + n) where
  app _ := { app := fun _ => TypeCat.ofHom fun σ => σ.I, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- **A labelled tangle without points is the empty one on its intervals.** -/
theorem emptyLabelled_intervals {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex a (fun i => (K.unop i).len) l.unop.len) (h : σ.M = ∅) :
    ((emptyLabelled a).app K).app l (((labelledIntervals a).app K).app l σ) = σ :=
  (σ.eq_empty h).symm

end Empty

/-- The entry of the cube over an end of an edge takes the value of that end. -/
theorem planeIndex_map_edgeEnd (j : ℕ) (e : Fin 2) (i : Fin (j + 2))
    (y : Fin (((planeIndex j).obj (DualPart.cellIndex 0 0) i).len + 1)) :
    (((planeIndex j).map (edgeEnd e).unop i).toOrderHom y : ℕ) =
      if (i : ℕ) = j then (e : ℕ) else (y : ℕ) := by
  induction j with
  | zero =>
    fin_cases i
    · rfl
    · exact (if_neg (by decide)).symm
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      refine (ih i y).trans ?_
      simp

variable {c m : ℕ}

/-- The selection of windows that starts at `b` in the last direction. -/
def splitSelect (b : ℕ) {k : Fin (c + 1 + m) → ℕ}
    (hk : ∀ i, k i + (if (i : ℕ) = c + m then b else 0) ≤ splitCount c m i)
    (i : Fin (c + 1 + m)) : Fin (k i + 1) →o Fin (splitCount c m i + 1) :=
  ⟨fun x => ⟨(x : ℕ) + (if (i : ℕ) = c + m then b else 0), by
      have := hk i
      have := x.is_lt
      omega⟩,
    fun _ _ h => Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 h) _)⟩

variable {l : ℕ} {k : Fin (c + 1 + m) → ℕ}

/-- The sphere on selected windows. -/
theorem reindex_splitSphere (g : ∀ i, Fin (k i + 1) →o Fin (splitCount c m i + 1)) :
    (splitSphere c m l).reindex g =
      sphereSimplex _ (isPlacedSphere_splitIntervals.reindex g) :=
  reindex_sphereSimplex isPlacedSphere_splitIntervals g

/-- **A face of the split sphere with one outer window in some direction is empty.** -/
theorem reindex_splitSphere_M_eq_empty
    (g : ∀ i, Fin (k i + 1) →o Fin (splitCount c m i + 1)) (i : Fin (c + 1 + m))
    (hc : ∀ x, g i x = g i 0)
    (hm : (g i 0 : ℕ) = 0 ∨ (g i 0 : ℕ) = splitCount c m i) :
    ((splitSphere c m l).reindex g).M = ∅ := by
  rw [reindex_splitSphere]
  refine carrier_sphereEquation_eq_empty _ i fun s => ?_
  have hb : splitCount c m i ≠ 0 := by unfold splitCount; split <;> omega
  rcases hm with h | h
  · refine Or.inl (le_of_eq_of_le ?_ (show (-1 : ℝ) + 1 / 4 ≤ -(1 / 2) by norm_num))
    change splitMark c m i (g i (Fin.last _)) + 1 / 4 = _
    rw [hc, splitMark, h]
    simp
  · refine Or.inr (le_of_le_of_eq (show (1 / 2 : ℝ) ≤ 1 - 1 / 4 by norm_num) ?_)
    change _ = splitMark c m i (g i 0) - 1 / 4
    rw [splitMark, h]
    field_simp
    ring

/-- **A selection without the last window has its labels in the half below.** -/
theorem mem_halfSub_splitSphere_south {K : (Fin (c + 1 + m) → SimplexCategory)ᵒᵖ}
    (g : ∀ i, Fin ((K.unop i).len + 1) →o Fin (splitCount c m i + 1))
    (h : (g (sphereAxis c (Fin.last m)) (Fin.last _) : ℕ) ≤ 1) :
    (halfSub c m (southPole m)).Mem (K := K) (l := op ⦋l⦌) ((splitSphere c m l).reindex g) := by
  rw [reindex_splitSphere]
  refine fun q => mem_offPole_southPole (fun s => ?_) q
  change splitMark c m _ (g _ (Fin.last _)) + 1 / 4 < 1 / 2
  have h' : ((g (sphereAxis c (Fin.last m)) (Fin.last _) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
  have e : ((splitCount c m (sphereAxis c (Fin.last m)) : ℕ) : ℝ) = 2 := by
    rw [splitCount_sphereAxis_last]
    norm_num
  rw [splitMark, e]
  linarith

/-- **A selection without the first window has its labels in the half above.** -/
theorem mem_halfSub_splitSphere_north {K : (Fin (c + 1 + m) → SimplexCategory)ᵒᵖ}
    (g : ∀ i, Fin ((K.unop i).len + 1) →o Fin (splitCount c m i + 1))
    (h : 1 ≤ (g (sphereAxis c (Fin.last m)) 0 : ℕ)) :
    (halfSub c m (northPole m)).Mem (K := K) (l := op ⦋l⦌) ((splitSphere c m l).reindex g) := by
  rw [reindex_splitSphere]
  refine fun q => mem_offPole_northPole (fun s => ?_) q
  change -(1 / 2) < splitMark c m _ (g _ 0) - 1 / 4
  have h' : (1 : ℝ) ≤ ((g (sphereAxis c (Fin.last m)) 0 : ℕ) : ℝ) := by exact_mod_cast h
  have e : ((splitCount c m (sphereAxis c (Fin.last m)) : ℕ) : ℝ) = 2 := by
    rw [splitCount_sphereAxis_last]
    norm_num
  rw [splitMark, e]
  linarith

section Values

variable (c m : ℕ)

/-- The index of the slices under the cube over a cell of length `a`. -/
abbrev sliceCell (a : ℕ) : (Fin (c + 1 + (m + 1)) → SimplexCategory)ᵒᵖ :=
  (forgetTime (c + 1) (m + 1)).obj (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex a 0)))

/-- Its lengths: one before the last direction of the slices, then `a`. -/
theorem sliceCell_len (a : ℕ) (i : Fin (c + 1 + (m + 1))) :
    ((sliceCell c m a).unop i).len = if (i : ℕ) < c + 1 + m then 1 else a := by
  refine (len_planeIndex (c + 1 + m) (DualPart.cellIndex a 0) i.castSucc).trans ?_
  have := i.is_lt
  simp only [Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

/-- The windows of a cell of length `a` fit from `b` on when `a + b ≤ 2`. -/
theorem sliceCell_fits {a b : ℕ} (h : a + b ≤ 2) (i : Fin (c + 1 + (m + 1))) :
    ((sliceCell c m a).unop i).len + (if (i : ℕ) = c + (m + 1) then b else 0) ≤
      splitCount c (m + 1) i := by
  rw [sliceCell_len]
  unfold splitCount
  have := i.is_lt
  split_ifs <;> omega

/-- The face of the split sphere of length `a` from `b` on. -/
def splitPart {a b : ℕ} (h : a + b ≤ 2) :
    LabelledSimplex (pathStart (spherePlane c (m + 1)))
      (fun i => ((sliceCell c m a).unop i).len) 0 :=
  (splitSphere c (m + 1) 0).reindex (splitSelect b (sliceCell_fits c m h))

/-- The lower half. -/
def lowerElement : ((forgetTime (c + 1) (m + 1) ⋙
    (halfSub c (m + 1) (southPole (m + 1))).toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 0)))) _⦋0⦌ :=
  ⟨splitPart c m (a := 1) (b := 0) (by omega), mem_halfSub_splitSphere_south _ (by
    change _ + (if _ then 0 else 0) ≤ 1
    simp only [ite_self, add_zero, Fin.val_last, sliceCell_len]
    omega)⟩

/-- The upper half. -/
def upperElement : ((forgetTime (c + 1) (m + 1) ⋙
    (halfSub c (m + 1) (northPole (m + 1))).toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 0)))) _⦋0⦌ :=
  ⟨splitPart c m (a := 1) (b := 1) (by omega), mem_halfSub_splitSphere_north _ (by
    change 1 ≤ _ + (if _ then 1 else 0)
    simp [sphereAxis])⟩

/-- Their common face. -/
def bandElement : ((forgetTime (c + 1) (m + 1) ⋙
    (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 0 0)))) _⦋0⦌ :=
  ⟨splitPart c m (a := 0) (b := 1) (by omega), fun q =>
    ⟨mem_halfSub_splitSphere_south (l := 0) (K := sliceCell c m 0) _ (by
      change _ + (if _ then 1 else 0) ≤ 1
      simp only [Fin.val_last, sliceCell_len]
      simp [sphereAxis, show ¬(c + (m + 1) < c + 1 + m) by omega]) q,
      mem_halfSub_splitSphere_north (l := 0) (K := sliceCell c m 0) _ (by
      change 1 ≤ _ + (if _ then 1 else 0)
      simp [sphereAxis]) q⟩⟩

/-- A face of a part of the split sphere which is constant in a direction before the last, or at
an outer end of the last, is empty. -/
theorem splitPart_face_M_eq_empty {a b : ℕ} (h : a + b ≤ 2)
    {k : Fin (c + 1 + (m + 1)) → ℕ}
    (g : ∀ i, Fin (k i + 1) →o Fin (((sliceCell c m a).unop i).len + 1))
    (i : Fin (c + 1 + (m + 1))) (hc : ∀ x, g i x = g i 0)
    (hi : (i : ℕ) < c + 1 + m ∨ (g i 0 : ℕ) + b = 0 ∨ (g i 0 : ℕ) + b = 2) :
    ((splitPart c m h).reindex g).M = ∅ := by
  rw [splitPart, LabelledSimplex.reindex_comp]
  refine reindex_splitSphere_M_eq_empty _ i
    (fun x => congrArg (splitSelect b (sliceCell_fits c m h) i) (hc x)) ?_
  change (g i 0 : ℕ) + (if (i : ℕ) = c + (m + 1) then b else 0) = 0 ∨
    (g i 0 : ℕ) + (if (i : ℕ) = c + (m + 1) then b else 0) = splitCount c (m + 1) i
  have := (g i 0).is_lt
  have := sliceCell_len c m a i
  have := i.is_lt
  unfold splitCount
  split_ifs at * <;> omega

variable {c m}

/-- A face of a cube through an end of the edge is constant there. -/
theorem edgeEnd_factor {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} (e : Fin 2)
    {g : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 0)) ⟶ d}
    (c' : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 0 0)) ⟶ d)
    (h : ((planeIndex (c + 1 + m)).map (edgeEnd e).unop).op ≫ c' = g)
    (x : Fin ((d.unop (⟨c + 1 + m, by omega⟩ : Fin (c + 1 + m + 2))).len + 1)) :
    ((g.unop ⟨c + 1 + m, by omega⟩).toOrderHom x : ℕ) = e := by
  subst h
  change (((planeIndex (c + 1 + m)).map (edgeEnd e).unop ⟨c + 1 + m, _⟩).toOrderHom
    ((c'.unop ⟨c + 1 + m, _⟩).toOrderHom x) : ℕ) = e
  exact (planeIndex_map_edgeEnd (c + 1 + m) e ⟨c + 1 + m, by omega⟩ _).trans (if_pos rfl)

variable (c m)

/-- The empty tangles, as the base of the halves. -/
def emptyHalfSlices (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) :
    forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) ⟶
      forgetTime (c + 1) (m + 1) ⋙ (halfSub c (m + 1) v).toDiagram :=
  Functor.whiskerLeft _ (emptyBand c (m + 1) ≫ Sub.homOfLE h)

/-- The empty tangles, as the base of the band. -/
def emptyBandSlices : forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) ⟶
    forgetTime (c + 1) (m + 1) ⋙
      (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram :=
  Functor.whiskerLeft _ (emptyBand c (m + 1))

/-- The intervals of the tangles in a part, over the slices. -/
def partIntervals (T : Sub (Labelled (pathStart (spherePlane c (m + 1))))) :
    forgetTime (c + 1) (m + 1) ⋙ T.toDiagram ⟶
      forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) :=
  Functor.whiskerLeft _ (T.ι ≫ labelledIntervals _)

/-- The components of a face under the slices. -/
abbrev sliceMaps {J : Fin 2 → SimplexCategory} {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj J) ⟶ d) (i : Fin (c + 1 + (m + 1))) :
    Fin ((((forgetTime (c + 1) (m + 1)).obj d).unop i).len + 1) →o
      Fin ((((forgetTime (c + 1) (m + 1)).obj
        (op ((planeIndex (c + 1 + m)).obj J))).unop i).len + 1) :=
  (f.unop i.castSucc).toOrderHom

/-- The cube sends sides to empty tangles when the faces it meets there are empty. -/
theorem sides_to_base {J : Fin 2 → SimplexCategory}
    (T : Sub (Labelled (pathStart (spherePlane c (m + 1)))))
    (base : forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) ⟶
      forgetTime (c + 1) (m + 1) ⋙ T.toDiagram)
    (hbase : base ≫ Functor.whiskerLeft _ T.ι =
      Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (emptyLabelled _))
    (z : ((forgetTime (c + 1) (m + 1) ⋙ T.toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj J))) _⦋0⦌)
    (S : Sub (Canon.mapSpace.corep (op J)))
    (hz : ∀ {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
      (f : op ((planeIndex (c + 1 + m)).obj J) ⟶ d) {l : SimplexCategoryᵒᵖ},
      (cubeSides (c + 1 + m) S).Mem (((cubeCorep (c + 1 + m) J).inv.app d).app l f) →
        (LabelledSimplex.reindex (sliceMaps c m f)
          (z.1 : LabelledSimplex (pathStart (spherePlane c (m + 1))) _ 0)).M = ∅) :
    ((cubeSides (c + 1 + m) S).ι ≫ cubeElement (c + 1 + m) z ≫ partIntervals c m T) ≫ base =
      (cubeSides (c + 1 + m) S).ι ≫ cubeElement (c + 1 + m) z := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hbase d)
    l) _).trans (emptyLabelled_intervals _ _ ?_))
  refine cubeElement_mem (c + 1 + m) z S
    (fun {d' l'} u => (u.1 : LabelledSimplex (pathStart (spherePlane c (m + 1)))
      (fun i => (((forgetTime (c + 1) (m + 1)).obj d').unop i).len) l'.unop.len).M = ∅)
    (fun {d' l'} f hf => ?_) w.1 w.2
  exact Set.eq_empty_of_forall_notMem fun p hp =>
    (Set.eq_empty_iff_forall_notMem.1 (hz f hf)) _ hp

/-- Constant entries before the last two give empty faces. -/
theorem splitPart_constant {a b : ℕ} (h : a + b ≤ 2)
    {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex a 0)) ⟶ d)
    {i : Fin (c + 1 + m + 2)} (hi : (i : ℕ) < c + 1 + m) (hc : IsConstant (f.unop i)) :
    ((splitPart c m h).reindex (sliceMaps c m f)).M = ∅ :=
  splitPart_face_M_eq_empty c m h _ ⟨i, by omega⟩ (fun x => hc x 0) (Or.inl hi)

/-- The sides of the cube over the lower half are empty tangles. -/
theorem lowerElement_sides {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 0)) ⟶ d) {l : SimplexCategoryᵒᵖ}
    (h : (cubeSides (c + 1 + m) (imageSub (edgeEnd 0))).Mem
      (((cubeCorep (c + 1 + m) _).inv.app d).app l f)) :
    ((splitPart c m (a := 1) (b := 0) (by omega)).reindex
      (sliceMaps c m f)).M = ∅ := by
  rcases mem_cubeSides_imageSub (c + 1 + m) (edgeEnd 0).unop f h with ⟨i, hi, hc⟩ | ⟨g, hg⟩
  · exact splitPart_constant c m _ f hi hc
  · refine splitPart_face_M_eq_empty c m _ _ ⟨c + 1 + m, by omega⟩
      (fun x => Fin.ext ((edgeEnd_factor 0 g hg x).trans (edgeEnd_factor 0 g hg 0).symm))
      (Or.inr (Or.inl ?_))
    exact edgeEnd_factor 0 g hg 0

/-- The sides of the cube over the upper half are empty tangles. -/
theorem upperElement_sides {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 0)) ⟶ d) {l : SimplexCategoryᵒᵖ}
    (h : (cubeSides (c + 1 + m) (imageSub (edgeEnd 1))).Mem
      (((cubeCorep (c + 1 + m) _).inv.app d).app l f)) :
    ((splitPart c m (a := 1) (b := 1) (by omega)).reindex
      (sliceMaps c m f)).M = ∅ := by
  rcases mem_cubeSides_imageSub (c + 1 + m) (edgeEnd 1).unop f h with ⟨i, hi, hc⟩ | ⟨g, hg⟩
  · exact splitPart_constant c m _ f hi hc
  · refine splitPart_face_M_eq_empty c m _ _ ⟨c + 1 + m, by omega⟩
      (fun x => Fin.ext ((edgeEnd_factor 1 g hg x).trans (edgeEnd_factor 1 g hg 0).symm))
      (Or.inr (Or.inr ?_))
    exact congrArg (· + 1) (edgeEnd_factor 1 g hg 0)

/-- The sides of the cube over the common face are empty tangles. -/
theorem bandElement_sides {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 0 0)) ⟶ d) {l : SimplexCategoryᵒᵖ}
    (h : (cubeSides (c + 1 + m) (noneSub _)).Mem (((cubeCorep (c + 1 + m) _).inv.app d).app l f)) :
    ((splitPart c m (a := 0) (b := 1) (by omega)).reindex
      (sliceMaps c m f)).M = ∅ := by
  obtain ⟨i, hi, hc⟩ := mem_cubeSides_noneSub (c + 1 + m) f h
  exact splitPart_constant c m _ f hi hc

variable (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Theories on a half**, constant on empty tangles. -/
abbrev basedHalf (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) : SSet.{0} :=
  strictBased (emptyHalfSlices c m v h) X x

/-- **Theories on the band**, constant on empty tangles. -/
abbrev basedBand : SSet.{0} :=
  strictBased (emptyBandSlices c m) X x

/-- **The value at the lower half.** -/
def lowerValue : basedHalf c m X x _ (bandSub_le_south c (m + 1)) ⟶
    (basedPlane (c + 1 + m) X x).obj (op (DualPart.cellIndex 1 0)) :=
  basedValue (imageSub (edgeEnd 0)) (cubeElement _ (lowerElement c m))
    ((cubeSides _ _).ι ≫ cubeElement _ (lowerElement c m) ≫ partIntervals c m _)
    (sides_to_base c m _ _ rfl _ _ fun {_} f {_} h => lowerElement_sides c m f h) X x

/-- **The value at the upper half.** -/
def upperValue : basedHalf c m X x _ (bandSub_le_north c (m + 1)) ⟶
    (basedPlane (c + 1 + m) X x).obj (op (DualPart.cellIndex 1 0)) :=
  basedValue (imageSub (edgeEnd 1)) (cubeElement _ (upperElement c m))
    ((cubeSides _ _).ι ≫ cubeElement _ (upperElement c m) ≫ partIntervals c m _)
    (sides_to_base c m _ _ rfl _ _ fun {_} f {_} h => upperElement_sides c m f h) X x

/-- **The value at the common face.** -/
def bandValue : basedBand c m X x ⟶
    (basedPlane (c + 1 + m) X x).obj (op (DualPart.cellIndex 0 0)) :=
  basedValue (noneSub _) (cubeElement _ (bandElement c m))
    ((cubeSides _ _).ι ≫ cubeElement _ (bandElement c m) ≫ partIntervals c m _)
    (sides_to_base c m _ _ rfl _ _ fun {_} f {_} h => bandElement_sides c m f h) X x

/-- **The lower half starts at the base point.** -/
theorem lowerValue_base :
    lowerValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (edgeEnd 0) =
      SSet.const (objPoint (basedPoint (c + 1 + m) X x) _) :=
  basedValue_map_based _ _ _ _ X x (edgeEnd 0) fun a => mem_imageSub (edgeEnd 0) a

/-- **The upper half ends at the base point.** -/
theorem upperValue_base :
    upperValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (edgeEnd 1) =
      SSet.const (objPoint (basedPoint (c + 1 + m) X x) _) :=
  basedValue_map_based _ _ _ _ X x (edgeEnd 1) fun a => mem_imageSub (edgeEnd 1) a

/-- Restriction of theories on a half to the band. -/
abbrev restrictToBand (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) : basedHalf c m X x v h ⟶ basedBand c m X x :=
  strictRestrict (Functor.whiskerLeft _ (Sub.homOfLE h)) (i' := emptyBandSlices c m) rfl X x

/-- Selecting an end of a half gives the common face. -/
theorem splitPart_end {b : ℕ} (hb : 1 + b ≤ 2) (e : Fin 2) (he : (e : ℕ) + b = 1) :
      (splitPart c m hb).reindex
        (sliceMaps c m ((planeIndex (c + 1 + m)).map (edgeEnd e).unop).op) =
      splitPart c m (a := 0) (b := 1) (by omega) := by
  rw [splitPart, LabelledSimplex.reindex_comp]
  refine congrArg (fun g => LabelledSimplex.reindex g (splitSphere c (m + 1) 0))
    (funext fun i => OrderHom.ext _ _ (funext fun y => Fin.ext ?_))
  change (((planeIndex (c + 1 + m)).map (edgeEnd e).unop i.castSucc).toOrderHom y : ℕ) +
    (if (i : ℕ) = c + (m + 1) then b else 0) =
      (y : ℕ) + (if (i : ℕ) = c + (m + 1) then 1 else 0)
  have := planeIndex_map_edgeEnd (c + 1 + m) e i.castSucc y
  have := i.is_lt
  have hy : (y : ℕ) < (if (i : ℕ) < c + 1 + m then 1 else 0) + 1 :=
    lt_of_lt_of_eq y.is_lt (congrArg (· + 1) (sliceCell_len c m 0 i))
  simp only [Fin.val_castSucc] at *
  split_ifs at * <;> omega

/-- The sides of the cube over the common face, in a half. -/
theorem band_sides_half (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) :
    ((cubeSides (c + 1 + m) (noneSub _)).ι ≫ cubeElement _ (bandElement c m) ≫
        partIntervals c m _) ≫ emptyHalfSlices c m v h =
      (cubeSides (c + 1 + m) (noneSub _)).ι ≫ cubeElement _ (bandElement c m) ≫
        Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (Sub.homOfLE h) :=
  (congrArg (· ≫ Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (Sub.homOfLE h))
    (sides_to_base c m _ (emptyBandSlices c m) rfl (bandElement c m) _
      fun {_} f {_} h' => bandElement_sides c m f h')).trans (Category.assoc _ _ _)

/-- The band's value after restriction from a half is that of the common face in the half. -/
theorem restrictToBand_bandValue (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) :
    restrictToBand c m X x v h ≫ bandValue c m X x =
      basedValue _ _ _ (band_sides_half c m v h) X x :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (basedReading_restrict _ _ _ _ X x _ rfl rfl))

/-- **The lower half ends at the band's value.** -/
theorem lowerValue_band :
    lowerValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (edgeEnd 1) =
      restrictToBand c m X x _ (bandSub_le_south c (m + 1)) ≫ bandValue c m X x := by
  rw [restrictToBand_bandValue]
  exact basedValue_map _ _ _ _ X x (edgeEnd 1) ((cube_map_cubeElement _ _ _).trans
    ((congrArg (cubeElement _) (Subtype.ext (splitPart_end c m (b := 0) (by omega) 1 rfl))).trans
      (elementHom_cubeElement_comp _ _ _).symm))

/-- **The upper half starts at the band's value.** -/
theorem upperValue_band :
    upperValue c m X x ≫ (basedPlane (c + 1 + m) X x).map (edgeEnd 0) =
      restrictToBand c m X x _ (bandSub_le_north c (m + 1)) ≫ bandValue c m X x := by
  rw [restrictToBand_bandValue]
  exact basedValue_map _ _ _ _ X x (edgeEnd 0) ((cube_map_cubeElement _ _ _).trans
    ((congrArg (cubeElement _) (Subtype.ext (splitPart_end c m (b := 1) (by omega) 0 rfl))).trans
      (elementHom_cubeElement_comp _ _ _).symm))

end Values

end TangleGeneral.Values
