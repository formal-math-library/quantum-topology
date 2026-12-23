import Canon.TangleGeneral.Values.Proofs.BaseStep.TriangleCaps
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandStrict
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereValue
import Canon.TangleGeneral.Values.Proofs.Pointed.BottomValue

/-!
# The triangle of a band in the bottom plane

The middle face of the boundary sphere, split once more in the direction before the last, is empty
at its two outer windows.  So a theory on the band, constant on empty tangles, read in the
truncation of the target, has there the value of a triangle of the bottom plane of the based solid
with both outer vertices at the base, whose long edge is its value at the whole middle face.

## Main definitions

* `TangleGeneral.Values.bandTriangle`: the triangle.

## Main results

* `TangleGeneral.Values.bandTriangle_base`: its outer vertices are the base.
* `TangleGeneral.Values.bandTriangle_long`: **its long edge is the value at the band.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The middle of the `j`-th of `n + 1` windows around zero. -/
def centredMark (n j : ℕ) : ℝ := (2 * (j : ℝ) - n) / max (n : ℝ) 1

/-- The middles increase. -/
theorem centredMark_mono (n : ℕ) {j j' : ℕ} (h : j ≤ j') : centredMark n j ≤ centredMark n j' := by
  unfold centredMark
  gcongr

/-- Windows spread evenly around zero. -/
def centredIntervals {N : ℕ} (k : Fin N → ℕ) (l : ℕ) (i : Fin N) : IntSimplex (k i) l where
  a j _ := centredMark (k i) j - 1 / 4
  b j _ := centredMark (k i) j + 1 / 4
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by linarith
  a_mono _ _ h _ := sub_le_sub_right (centredMark_mono _ h) _
  b_mono _ _ h _ := add_le_add_left (centredMark_mono _ h) _

section Face

/-- The numbers of windows less one over the triangle: two in the axis before the last of the
sphere, none in the last and one in the others. -/
def IsTriangleCount (c n : ℕ) (k : Fin (c + 1 + (n + 1)) → ℕ) : Prop :=
  ∀ i, k i = if (i : ℕ) < c + n then 1 else if (i : ℕ) = c + n then 2 else 0

variable {c n : ℕ} {k : Fin (c + 1 + (n + 1)) → ℕ}

/-- **The windows of the triangle place the sphere.** -/
theorem IsTriangleCount.isPlacedSphere (hk : IsTriangleCount c n k) (l : ℕ) :
    IsPlacedSphere (centredIntervals k l) := by
  intro i t s
  simp only [centredIntervals, centredMark]
  have hi := i.is_lt
  have ht := t.is_lt
  have e := hk i
  split_ifs at e with h₁ h₂
  · obtain h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
    all_goals norm_num [e, h']
  · obtain h' | h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 ∨ (t : ℕ) = 2 := by omega
    · norm_num [e, h']
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_, ?_, fun j hj => ?_⟩))
      · norm_num [e, h']
      · norm_num [e, h']
      · have ej := hk j
        rw [if_neg (by omega), if_neg (by omega)] at ej
        norm_num [ej]
    · norm_num [e, h']
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))
    have : (t : ℕ) = 0 := by omega
    norm_num [e, this]

/-- The doubly split middle face of the sphere. -/
def triangleFace (hk : IsTriangleCount c n k) :
    LabelledSimplex (pathStart (spherePlane c (n + 1))) k 0 :=
  sphereSimplex _ (hk.isPlacedSphere 0)

/-- It lies in the band. -/
theorem IsTriangleCount.label_mem_band (hk : IsTriangleCount c n k) (q) :
    (triangleFace hk).label q ∈ bandLabels c (n + 1) := by
  have e : k (sphereAxis c (Fin.last (n + 1))) = 0 := by
    rw [hk, if_neg (by simp [sphereAxis]), if_neg (by simp [sphereAxis])]
  exact ⟨mem_offPole_southPole (hI := hk.isPlacedSphere 0) (fun s => by
      norm_num [centredIntervals, centredMark, e]) q,
    mem_offPole_northPole (hI := hk.isPlacedSphere 0) (fun s => by
      norm_num [centredIntervals, centredMark, e]) q⟩

/-- A face which is constant before the axis before the last, or is at an end there, is empty. -/
theorem IsTriangleCount.reindex_M_eq_empty (hk : IsTriangleCount c n k)
    {k' : Fin (c + 1 + (n + 1)) → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (i : Fin (c + 1 + (n + 1))) (hc : ∀ x, g i x = g i 0)
    (hi : (i : ℕ) < c + n ∨ (i : ℕ) = c + n ∧ ((g i 0 : ℕ) = 0 ∨ (g i 0 : ℕ) = 2)) :
    ((triangleFace hk).reindex g).M = ∅ := by
  rw [triangleFace, reindex_sphereSimplex]
  refine carrier_sphereEquation_eq_empty _ i fun s => ?_
  have hlt := (g i 0).is_lt
  obtain ⟨hn, hm⟩ : 1 ≤ k i ∧ ((g i 0 : ℕ) = 0 ∨ (g i 0 : ℕ) = k i) := by
    rcases hi with hi | ⟨hi, h⟩
    · have e := (hk i).trans (if_pos hi)
      omega
    · have e := (hk i).trans ((if_neg (by omega)).trans (if_pos hi))
      omega
  have hn' : (1 : ℝ) ≤ k i := by exact_mod_cast hn
  rcases hm with h | h
  · refine Or.inl (le_of_eq_of_le ?_ (show (-1 : ℝ) + 1 / 4 ≤ -(1 / 2) by norm_num))
    change centredMark _ (g i (Fin.last _)) + 1 / 4 = _
    rw [hc, centredMark, h, max_eq_left hn']
    field_simp
    ring
  · refine Or.inr (le_of_le_of_eq (show (1 / 2 : ℝ) ≤ 1 - 1 / 4 by norm_num) ?_)
    change _ = centredMark _ (g i 0) - 1 / 4
    rw [centredMark, h, max_eq_left hn']
    field_simp
    ring

/-- **The long edge of the middle face is the whole middle face.** -/
theorem IsTriangleCount.reindex_long (hk : IsTriangleCount c n k)
    {k' : Fin (c + 1 + (n + 1)) → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (g' : ∀ i, Fin (k' i + 1) →o Fin (splitCount c (n + 1) i + 1))
    (hk' : ∀ i, k' i = if (i : ℕ) < c + 1 + n then 1 else 0)
    (hg : ∀ i y, (g i y : ℕ) = if (i : ℕ) = c + n then 2 * (y : ℕ) else (y : ℕ))
    (hg' : ∀ i y, (g' i y : ℕ) = (y : ℕ) + if (i : ℕ) = c + (n + 1) then 1 else 0) :
    (triangleFace hk).reindex g = (splitSphere c (n + 1) 0).reindex g' := by
  rw [triangleFace, reindex_sphereSimplex, reindex_splitSphere]
  congr 1
  funext i
  have hi := i.is_lt
  have hmark : ∀ y, centredMark (k i) (g i y) = splitMark c (n + 1) i (g' i y) := fun y => by
    have hy : (y : ℕ) < (if (i : ℕ) < c + 1 + n then 1 else 0) + 1 :=
      lt_of_lt_of_eq y.is_lt (congrArg (· + 1) (hk' i))
    rw [centredMark, splitMark, hg, hg', hk, splitCount]
    split_ifs at hy ⊢ <;>
      first
      | omega
      | (obtain h' | h' : (y : ℕ) = 0 ∨ (y : ℕ) = 1 := by omega) <;> first | omega | norm_num [h']
  refine IntSimplex.ext (funext fun y => funext fun s => ?_) (funext fun y => funext fun s => ?_)
  · change centredMark _ (g i y) - _ = splitMark _ _ i (g' i y) - _
    rw [hmark]
  · change centredMark _ (g i y) + _ = splitMark _ _ i (g' i y) + _
    rw [hmark]

end Face

variable (c m : ℕ)

/-- The numbers of windows less one over the triangle, in positive dimension. -/
abbrev triangleCount (i : Fin (c + 1 + (m + 1 + 1))) : ℕ :=
  ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0) i).len

/-- They are one, two and none. -/
theorem triangleCount_eq (i : Fin (c + 1 + (m + 1 + 1))) :
    triangleCount c m i =
      if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 2 else 0 :=
  len_planeIndex (c + 1 + m) (DualPart.cellIndex 2 0) i

/-- So they are those of a triangle. -/
theorem isTriangleCount_succ : IsTriangleCount c (m + 1) (triangleCount c m) := fun i => by
  rw [triangleCount_eq]
  split_ifs <;> omega

/-- The doubly split middle face, in the band. -/
def triangleElement :
    ((labelSub (pathStart (spherePlane c (m + 1 + 1))) (bandLabels c (m + 1 + 1))).toDiagram.obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)))) _⦋0⦌ :=
  ⟨triangleFace (isTriangleCount_succ c m), (isTriangleCount_succ c m).label_mem_band⟩

/-- The intervals of the tangles in the band. -/
def bandIntervals (n : ℕ) :
    (labelSub (pathStart (spherePlane c n)) (bandLabels c n)).toDiagram ⟶ IntN ((c + 1) + n) :=
  Sub.ι _ ≫ labelledIntervals _

/-- The sides are sent to empty tangles. -/
theorem triangle_sides_to_base :
    ((cubeSides (c + 1 + m) outerVertices).ι ≫ cubeElement (c + 1 + m) (triangleElement c m) ≫
        bandIntervals c (m + 1 + 1)) ≫ emptyBand c (m + 1 + 1) =
      (cubeSides (c + 1 + m) outerVertices).ι ≫ cubeElement (c + 1 + m) (triangleElement c m) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
  refine cubeElement_mem (c + 1 + m) (triangleElement c m) outerVertices
    (fun {d' l'} u => (u.1 : LabelledSimplex (pathStart (spherePlane c (m + 1 + 1)))
      (fun i => (d'.unop i).len) l'.unop.len).M = ∅)
    (fun {d' l'} f hf => ?_) w.1 w.2
  have hz : (LabelledSimplex.reindex (k' := fun i : Fin (c + 1 + (m + 1 + 1)) => (d'.unop i).len)
      (fun i => (f.unop i).toOrderHom) (triangleFace (isTriangleCount_succ c m))).M = ∅ := by
    rcases outerVertices_sides _ f hf with ⟨i, hi, hc⟩ | ⟨v, hv, hf'⟩
    · exact (isTriangleCount_succ c m).reindex_M_eq_empty _ i (fun x => hc x 0)
        (Or.inl (by omega))
    · exact (isTriangleCount_succ c m).reindex_M_eq_empty _ ⟨c + 1 + m, by omega⟩
        (fun y => Fin.ext ((hf' y).trans (hf' 0).symm))
        (Or.inr ⟨by simp; omega, hv.imp (hf' 0).trans (hf' 0).trans⟩)
  exact Set.eq_empty_of_forall_notMem fun p hp =>
    (Set.eq_empty_iff_forall_notMem.1 hz) _ hp

variable (X : Local.Diagram (c + 1 + (m + 1) + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The value at the doubly split middle face, in the based plane of the truncation. -/
def truncatedBandTriangle : basedBand c (m + 1) X x ⟶
    (basedPlane (c + 1 + m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X)
      (truncationBase X x)).obj (op (DualPart.cellIndex 2 0)) :=
  strictTranspose (emptyBand c (m + 1 + 1)) X x ≫
    basedValue outerVertices (cubeElement _ (triangleElement c m)) _ (triangle_sides_to_base c m)
      ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x)

/-- **The triangle of a theory on the band** in the bottom plane of the based solid. -/
def bandTriangle : basedBand c (m + 1) X x ⟶
    (bottomPlane (basedSolid (c + 1 + m) X x)).obj (op (DualPart.cellIndex 2 0)) :=
  truncatedBandTriangle c m X x ≫
    (bottomPlaneBasedSolidIso (c + 1 + m) X x).inv.app (op (DualPart.cellIndex 2 0))

/-- The base of the truncation corresponds to that of the bottom plane. -/
theorem bottomPlaneBasedSolidIso_inv_objPoint (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) (J : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((bottomPlaneBasedSolidIso j X x).inv.app J).app (op ⦋0⦌)
        (objPoint (basedPoint j _ (truncationBase X x)) J) =
      objPoint (bottomPoint _ (basedSolidPoint j X x)) J := by
  change ((bottomPlaneBasedSolidIso j X x).inv.app J).app (op ⦋0⦌)
    (((basedPlane j _ (truncationBase X x)).map (toZero J.unop).op).app (op ⦋0⦌)
      (basedPoint j _ (truncationBase X x))) = _
  rw [← NatTrans.comp_app_apply, (bottomPlaneBasedSolidIso j X x).inv.naturality,
    ← bottomPlaneBasedSolidIso_point j X x, ← NatTrans.comp_app_apply, ← Category.assoc,
    Iso.hom_inv_id_app, Category.id_comp]
  rfl

/-- **Its outer vertices are the base.** -/
theorem bandTriangle_base (v : Fin 2) :
    bandTriangle c m X x ≫
        (bottomPlane (basedSolid (c + 1 + m) X x)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint (c + 1 + m) X x)) _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (truncatedBandTriangle c m X x ≫ ·)
    ((bottomPlaneBasedSolidIso _ X x).inv.naturality (triangleVertex (![0, 2] v))).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (strictTranspose _ _ _ ≫ ·)
    (basedValue_map_based _ _ _ _ _ _ (triangleVertex (![0, 2] v)) fun a => ?_)))).trans ?_
  rotate_left
  rw [SSet.comp_const, SSet.const_comp]
  · exact congrArg SSet.const (bottomPlaneBasedSolidIso_inv_objPoint _ X x _)
  · fin_cases v
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

/-- Evaluation at a simplex is natural in the multi-index. -/
theorem precomp_elementHom_map {N : ℕ} {A Z : Local.Diagram N}
    {J J' : (Fin N → SimplexCategory)ᵒᵖ} (z : (A.obj J) _⦋0⦌) (a : J ⟶ J') :
    mapSpace.precomp (elementHom z) Z ≫ (mapSpace.evalCorep J Z).hom ≫ Z.map a =
      mapSpace.precomp (elementHom ((A.map a).app (op ⦋0⦌) z)) Z ≫
        (mapSpace.evalCorep J' Z).hom := by
  rw [← mapSpace.precomp_corepMap, ← Category.assoc, ← mapSpace.precomp_comp, corepMap_elementHom]

/-- Evaluation at a simplex in the truncation is evaluation at it with a zero behind. -/
theorem adjointIso_inv_precomp_elementHom {N : ℕ} {A : Local.Diagram N} (Z : Local.Diagram (N + 1))
    (K : Fin N → SimplexCategory) (z : (A.obj (op K)) _⦋0⦌) :
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A Z).inv ≫
        mapSpace.precomp (elementHom z) ((NUpleSimplicialSpace.truncation N 1).obj Z) ≫
          (mapSpace.evalCorep (op K) ((NUpleSimplicialSpace.truncation N 1).obj Z)).hom =
      mapSpace.precomp (elementHom (A := (initFunctor N).op ⋙ A)
          (J := op ((appendZeroFunctor N 1).obj K))
          ((A.map ((appendInitAdjunction N).unit.app (op K))).app (op ⦋0⦌) z)) Z ≫
        (mapSpace.evalCorep (op ((appendZeroFunctor N 1).obj K)) Z).hom := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  change (φ.app (op ((appendZeroFunctor N 1).obj K))).app l
      ((A.map ((appendInitAdjunction N).unit.app (op K))).app l
        ((A.obj (op K)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          ((A.map (𝟙 (op K))).app (op ⦋0⦌) z)), mapSpace.idSimplex l) =
    (φ.app (op ((appendZeroFunctor N 1).obj K))).app l
      ((A.obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        ((A.map ((initFunctor N).op.map (𝟙 _))).app (op ⦋0⦌)
          ((A.map ((appendInitAdjunction N).unit.app (op K))).app (op ⦋0⦌) z)),
        mapSpace.idSimplex l)
  simp [NatTrans.naturality_apply]

/-- Identifications of multi-indices keep the values of their maps. -/
theorem toOrderHom_eqToHom {N : ℕ} {K K' : Fin N → SimplexCategory} (h : K = K') (i : Fin N)
    (y : Fin ((K i).len + 1)) : ((eqToHom h i).toOrderHom y : ℕ) = (y : ℕ) := by
  subst h
  rfl

/-- So do those of opposite multi-indices. -/
theorem toOrderHom_unop_eqToHom {N : ℕ} {K K' : (Fin N → SimplexCategory)ᵒᵖ} (h : K = K')
    (i : Fin N) (y : Fin ((K'.unop i).len + 1)) :
    (((eqToHom h).unop i).toOrderHom y : ℕ) = (y : ℕ) := by
  subst h
  rfl

/-- So do their images under functors. -/
theorem toOrderHom_map_eqToHom {C : Type*} [Category C] {N : ℕ}
    (F : C ⥤ (Fin N → SimplexCategory)ᵒᵖ) {K K' : C} (h : K = K') (i : Fin N)
    (y : Fin (((F.obj K').unop i).len + 1)) :
    (((F.map (eqToHom h)).unop i).toOrderHom y : ℕ) = (y : ℕ) := by
  subst h
  rw [eqToHom_refl, F.map_id]
  rfl

/-- The unit of forgetting the last entry keeps the values. -/
theorem toOrderHom_unit (N : ℕ) (K : Fin N → SimplexCategory) (i : Fin N)
    (y : Fin ((((appendZeroFunctor N 1).op ⋙ (initFunctor N).op).obj (op K)).unop i).len.succ) :
    (((appendInitAdjunction N).unit.app (op K)).unop i).toOrderHom y = (y : ℕ) := by
  change ((((eqToHom (appendZeroFunctor_comp_initFunctor N)).app K) i).toOrderHom
    y : ℕ) = _
  generalize appendZeroFunctor_comp_initFunctor N = h
  rw [eqToHom_app]
  exact toOrderHom_eqToHom (Functor.congr_obj h K) i y

/-- A map in the first direction of the last three acts only there. -/
theorem solidIndex_map_first (j : ℕ) {L L' : Fin 3 → SimplexCategory} (f : L ⟶ L') (F : ℕ → ℕ)
    (hf : ∀ (k : Fin 3) (y : Fin ((L k).len + 1)),
      ((f k).toOrderHom y : ℕ) = if (k : ℕ) = 0 then F y else (y : ℕ))
    (i : Fin (j + 3)) (y : Fin (((solidIndex j).obj L i).len + 1)) :
    (((solidIndex j).map f i).toOrderHom y : ℕ) = if (i : ℕ) = j then F y else (y : ℕ) := by
  induction j with
  | zero => exact hf i y
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      refine (ih i y).trans ?_
      simp

/-- The long edge with a zero behind selects the ends. -/
theorem appendZero_longEdge (k : Fin 3)
    (y : Fin (((appendZeroFunctor 2 1).obj (DualPart.cellIndex 1 0) k).len + 1)) :
    ((((appendZeroFunctor 2 1).map (triangleEdge 1).unop) k).toOrderHom y : ℕ) =
      if (k : ℕ) = 0 then 2 * (y : ℕ) else (y : ℕ) := by
  fin_cases k <;> fin_cases y <;> rfl

/-- An identification followed by its inverse cancels in values. -/
theorem map_eqToHom_cancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B B' : C}
    {M : D} (f : M ⟶ F.obj A) (h : A = B) (b : A ⟶ B') :
    (f ≫ F.map (eqToHom h)) ≫ F.map (eqToHom h.symm ≫ b) = f ≫ F.map b := by
  subst h
  simp

/-- **The long edge is the value at the band.** -/
theorem bandTriangle_long :
    bandTriangle c m X x ≫ (bottomPlane (basedSolid (c + 1 + m) X x)).map (triangleEdge 1) =
      bandValue c (m + 1) X x ≫ (eqToHom (basedPlane_succ (c + 1 + m) X x)).app _ ≫
        lowerVertex _ (basedSolidPoint (c + 1 + m) X x) := by
  let j := c + 1 + m
  have := mono_solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 1 0)))
  refine (cancel_mono (solidVal j X x
    (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 1 0))))).1 ?_
  have hv : bandTriangle c m X x ≫
      solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 2 0))) ≫
        X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0)))) =
      pullback.fst _ _ ≫ mapSpace.precomp (elementHom
          (A := forgetTime (c + 1) (m + 1 + 1) ⋙
            (labelSub (pathStart (spherePlane c (m + 1 + 1))) (bandLabels c (m + 1 + 1))).toDiagram)
          (J := op
            ((appendZeroFunctor (j + 2) 1).obj ((planeIndex j).obj (DualPart.cellIndex 2 0))))
          (((labelSub (pathStart (spherePlane c (m + 1 + 1)))
            (bandLabels c (m + 1 + 1))).toDiagram.map
            ((appendInitAdjunction (c + 1 + (m + 1 + 1))).unit.app _)).app _ (triangleElement c m)))
          X ≫
        (mapSpace.evalCorep _ X).hom := by
    refine ((congrArg (bandTriangle c m X x ≫ ·)
      (bottomPlaneBasedSolidIso_planeVal j X x (DualPart.cellIndex 2 0)).symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (truncatedBandTriangle c m X x ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (Iso.inv_hom_id_app (bottomPlaneBasedSolidIso j X x) _)).trans
          (Category.id_comp _)))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (strictTranspose _ _ _ ≫ ·)
      (basedValue_planeVal outerVertices (cubeElement j (triangleElement c m)) _
        (triangle_sides_to_base c m) _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)))
    refine Eq.trans (congrArg (fun t => (mapSpace.adjointIso _ _ _).inv ≫
      mapSpace.precomp t _ ≫ _) (Iso.inv_hom_id_assoc _ _)) ?_
    exact adjointIso_inv_precomp_elementHom X _ (triangleElement c m)
  have hb : bandValue c (m + 1) X x ≫ planeVal (j + 1) X x (op (DualPart.cellIndex 0 0)) =
      pullback.fst _ _ ≫ mapSpace.precomp (elementHom (bandElement c (m + 1))) X ≫
        (mapSpace.evalCorep _ X).hom := by
    refine (basedValue_planeVal _ _ _ _ X x).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)
    exact congrArg (fun t => mapSpace.precomp t X ≫ _) (Iso.inv_hom_id_assoc _ _)
  refine Eq.trans (?_ : _ = (bandTriangle c m X x ≫
      solidVal j X x (op ((appendZeroFunctor 2 1).obj (DualPart.cellIndex 2 0))) ≫
        X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0))))) ≫
      X.map (eqToHom (congrArg op (solidIndex_appendZero j (DualPart.cellIndex 2 0))).symm ≫
        (solidIndex j).op.map ((appendZeroFunctor 2 1).op.map (triangleEdge 1))))
    (Eq.trans ?_ (?_ : (bandValue c (m + 1) X x ≫ planeVal (j + 1) X x
      (op (DualPart.cellIndex 0 0))) ≫
      X.map (eqToHom (congrArg
          (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory) ↦
          op (F.obj (DualPart.cellIndex 0 0))) (planeIndex_succ j)) ≫
        (solidIndex j).op.map (eqToHom (congrArg op loopVertexIndex))) = _))
  · refine ((Category.assoc _ _ _).trans ((congrArg (bandTriangle c m X x ≫ ·)
      (solidVal_naturality j X x ((appendZeroFunctor 2 1).op.map (triangleEdge 1)))).trans
        (Category.assoc _ _ _).symm)).trans ?_
    exact (map_eqToHom_cancel X (bandTriangle c m X x ≫ solidVal j X x _) _ _).symm.trans
      (congrArg (· ≫ _) (Category.assoc _ _ _))
  · refine (congrArg (· ≫ _) hv).trans (Eq.trans ?_ (congrArg (· ≫ _) hb).symm)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans ((precomp_elementHom_map _ _).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (precomp_elementHom_map _ _)).symm))
    refine congrArg (fun z => mapSpace.precomp (elementHom z) X ≫ _) ?_
    refine Subtype.ext ?_
    refine (LabelledSimplex.reindex_comp _ _ _).trans
      (((isTriangleCount_succ c m).reindex_long _ _ ?_ ?_ ?_).trans
        (LabelledSimplex.reindex_comp _ _ _).symm)
    · intro i
      refine (congrArg (fun L : Fin (j + 3) → SimplexCategory => (L i.castSucc).len)
        (solidIndex_appendZero j (DualPart.cellIndex 1 0))).trans ?_
      refine (congrArg SimplexCategory.len (appendZeroFunctor_obj_castSucc _ _ _)).trans
        ((len_planeIndex j (DualPart.cellIndex 1 0) i).trans ?_)
      change (if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 1 else 0) = _
      split_ifs <;> omega
    · intro i y
      refine (toOrderHom_unit _ _ i _).trans ?_
      refine (toOrderHom_unop_eqToHom _ i.castSucc _).trans ?_
      refine (solidIndex_map_first j _ (2 * ·) appendZero_longEdge i.castSucc y).trans ?_
      change (if (i : ℕ) = c + 1 + m then 2 * (y : ℕ) else (y : ℕ)) = _
      split_ifs <;> omega
    · intro i y
      change _ + _ = _
      exact congrArg (· + _) ((toOrderHom_unop_eqToHom _ i.castSucc _).trans
        (toOrderHom_map_eqToHom (solidIndex j).op (congrArg op loopVertexIndex) i.castSucc y))
  · refine Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (bandValue c (m + 1) X x ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    refine Eq.trans ((congrArg (planeVal (j + 1) X x _ ≫ ·) (X.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (planeVal_succ j X x (DualPart.cellIndex 0 0)).symm).trans (Category.assoc _ _ _)))) ?_
    refine (congrArg ((basedPlaneToEdgePlane j X x).app _ ≫ ·)
      (solidVal_naturality j X x (eqToHom (congrArg op loopVertexIndex))).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ solidVal j X x _)
      (Category.assoc _ _ _))

end TangleGeneral.Values
