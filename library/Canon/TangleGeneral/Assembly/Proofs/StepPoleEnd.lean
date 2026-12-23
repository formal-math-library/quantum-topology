import Canon.TangleGeneral.Assembly.Proofs.StepPoleCell
import Canon.TangleGeneral.Assembly.Proofs.StepPoleHomotopy

/-!
# The end of the homotopy of members at a pole

At its end the homotopy of members at a pole is the member on the boundary of the cell from which
the boundary of a cap is read: the whole sphere over the long edge on the top, and empty tangles
elsewhere.

## Main definitions

* `TangleGeneral.Values.longWindow`: the windows of the long edge in a direction of the slices.

## Main results

* `TangleGeneral.Values.poleMove_one`: **the homotopy ends at the member of the sphere.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (cornerBoundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Equal indices are carried to one another keeping the numbers of the vertices. -/
theorem eqToHom_toOrderHom_val {A B : SimplexCategory} (h : A = B) (y : Fin (A.len + 1)) :
    ((eqToHom h).toOrderHom y : ℕ) = y := by
  subst h
  rfl

/-- The long edge doubles the vertices of the square in the direction before the last. -/
theorem planeIndex_map_squareLongEdge (j : ℕ) (i : Fin (j + 2)) (hi : (i : ℕ) ≤ j)
    (y : Fin (((planeIndex j).obj (DualPart.cellIndex 1 1) i).len + 1)) :
    (((planeIndex j).map squareLongEdge.unop i).toOrderHom y : ℕ) =
      if (i : ℕ) = j then 2 * (y : ℕ) else (y : ℕ) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.le_zero.1 hi)
    exact (by decide : ∀ y : Fin 2,
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom y : ℕ) = 2 * (y : ℕ)) y
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      refine (ih i (Nat.le_of_succ_le_succ hi) y).trans ?_
      simp

/-- A face of the square in the base which reaches the top has a constant first entry. -/
theorem isConstant_of_mem_cornerBaseTrace {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 1))).obj J).obj l)
    (ha : (faceTrace cornerBase squareFace squareFace_mem).Mem a) :
    IsConstant (a.unop 0) ∨ ∀ q, ((a.unop 1).toOrderHom q : Fin 2) = 0 := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨q, hq⟩ := h
  refine (not_ends_iff_isConstant (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1))
    (by decide) 1 3 rfl rfl (a.unop 0)).1 fun e => ?_
  refine ha.1.1.2 ⟨zero_mem_labelledFace _, e, Finset.singleton_subset_iff.2 ?_⟩
  refine (mem_labelledFace_iff (squareFace ≫ a) 1 1).2 ⟨q, ?_⟩
  change (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((a.unop 1).toOrderHom q) = (1 : Fin 3)
  rw [show ((a.unop 1).toOrderHom q : Fin 2) = 1 from
    ((by decide : ∀ u : Fin 2, u ≠ 0 → u = 1) _ hq)]
  rfl

/-- A simplex of the sides over the base which reaches the top has a constant entry before the
last. -/
theorem cubeSides_base_cases (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : ((mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 1)))).obj d).obj l)
    (h : (cubeSides j (faceTrace cornerBase squareFace squareFace_mem)).Mem
      (((cubeCorep j _).inv.app d).app l g)) :
    (∃ i : Fin (j + 2), (i : ℕ) ≤ j ∧ IsConstant (g.unop i)) ∨
      ∀ q, ((g.unop (Fin.last (j + 1))).toOrderHom q : ℕ) = 0 := by
  induction j with
  | zero =>
    rcases isConstant_of_mem_cornerBaseTrace g h with h | h
    · exact Or.inl ⟨0, le_rfl, h⟩
    · exact Or.inr fun q => congrArg Fin.val (h q)
  | succ j ih =>
    rcases h with h | h
    · exact Or.inl ⟨0, Nat.zero_le _, h⟩
    rcases ih (d := (tailPart (j + 2)).obj d) (Quiver.Hom.op fun i ↦ g.unop i.succ) h with
      ⟨i, hi, hc⟩ | hq
    · exact Or.inl ⟨i.succ, Nat.succ_le_succ hi, hc⟩
    · exact Or.inr hq

variable {c m : ℕ}

/-- The sphere pulled back to a constant point of the parameters. -/
theorem spatial_sphereSimplex {l l' : ℕ} {K : Fin (c + 1 + m) → ℕ}
    {I : ∀ i, IntSimplex (K i) l} (hI : IsPlacedSphere I) (f : Fin (l' + 1) → Fin (l + 1))
    (hI' : IsPlacedSphere fun i => (I i).spatial f) :
    LabelledSimplex.spatial (e := c + 1) (n := m) f (sphereSimplex I hI) = sphereSimplex _ hI' :=
  LabelledSimplex.ext_label (σ := LabelledSimplex.spatial (e := c + 1) (n := m) f
      (sphereSimplex I hI))
    (τ := sphereSimplex _ hI') (PBordSimplex.ext rfl (Set.ext fun _ => Iff.rfl))
    (by intro q hq hq'; rfl)

variable (c m) in
/-- **The windows of the long edge** in a direction of the slices. -/
abbrev longWindow (i : Fin (c + 1 + (m + 1))) :
    Fin ((poleCell c m i.castSucc).len + 1) →o Fin (splitCount c (m + 1) i + 1) :=
  (splitSelect 0 (sliceCell_fits c m (a := 2) (b := 0) (by omega)) i).comp
    ((((planeIndex (c + 1 + m)).map squareLongEdge.unop i.castSucc).toOrderHom).comp
      (((eqToHom (planeIndex_square (c + 1 + m)).symm :
        HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2) ⟶ _) i.castSucc).toOrderHom))

/-- The middles of these windows are minus one and one. -/
theorem splitMark_longWindow (i : Fin (c + 1 + (m + 1)))
    (j : Fin ((poleCell c m i.castSucc).len + 1)) :
    splitMark c (m + 1) i (longWindow c m i j) = 2 * ((j : ℕ) : ℝ) - 1 := by
  have hi := i.isLt
  have hv : (longWindow c m i j : ℕ) =
      if (i : ℕ) = c + 1 + m then 2 * (j : ℕ) else (j : ℕ) := by
    change _ + (if (i : ℕ) = c + (m + 1) then 0 else 0) = _
    rw [ite_self, Nat.add_zero]
    refine (planeIndex_map_squareLongEdge (c + 1 + m) i.castSucc
      (by simp only [Fin.val_castSucc]; omega) _).trans ?_
    rw [Functor.eqToHom_proj, eqToHom_toOrderHom_val]
    rfl
  rw [splitMark, hv]
  by_cases h : (i : ℕ) = c + 1 + m
  · rw [if_pos h, splitCount, if_pos (show (i : ℕ) = c + (m + 1) by omega)]
    push_cast
    ring
  · rw [if_neg h, splitCount, if_neg (show ¬(i : ℕ) = c + (m + 1) by omega)]
    push_cast
    ring

/-- The whole sphere over a face of the cell, at a simplex of the parameters. -/
theorem sphereSquare_squareCell {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (f : ((HigherCat.representable.{0} (poleCell c m)).obj d).obj L) :
    ((sphereSquare c m).app d).app L (((squareCell (c + 1 + m)).hom.app d).app L f) =
      ((sphereSimplex _ (isPlacedSphere_splitIntervals.reindex (longWindow c m))).reindex
        (poleSelect (ULift.down (α := d.unop ⟶ poleCell c m) f)) :
          LabelledSimplex (pathStart (spherePlane c (m + 1)))
            (fun i : Fin (c + 1 + (m + 1)) => (d.unop i.castSucc).len) L.unop.len) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cube_map_cubeElement (c + 1 + m) squareLongEdge.unop (sphereElement c m)) d) L) _).trans ?_
  let g : d.unop ⟶ HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2) :=
    ULift.down (α := d.unop ⟶ _) f
  let z := ((forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1)))).map
    ((planeIndex (c + 1 + m)).map squareLongEdge.unop).op).app (op ⦋0⦌) (sphereElement c m)
  let φ : d.unop ⟶ (planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1) :=
    g ≫ eqToHom (planeIndex_square (c + 1 + m)).symm
  have hcell : ((cubeCorep (c + 1 + m) (DualPart.cellIndex 1 1)).hom.app d).app L
      (((squareCell (c + 1 + m)).hom.app d).app L f) =
        ((φ.op : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)) ⟶ d) :
          ((mapSpace.corep (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))).obj d).obj
            L) := by
    have h := NatTrans.congr_app (NatTrans.congr_app
      (cubeCorep (c + 1 + m) (DualPart.cellIndex 1 1)).inv_hom_id d) L
    exact ConcreteCategory.congr_hom h φ.op
  refine (congrArg (fun u => ((elementHom z).app d).app L u) hcell).trans ?_
  change LabelledSimplex.spatial (e := c + 1) (n := m + 1) _
    (((splitPart c m (a := 2) (b := 0) _).reindex _).reindex _) = _
  rw [splitPart, LabelledSimplex.reindex_comp, LabelledSimplex.reindex_comp,
    reindex_splitSphere]
  refine (spatial_sphereSimplex _ _ (isPlacedSphere_splitIntervals.reindex _)).trans ?_
  exact (reindex_sphereSimplex (isPlacedSphere_splitIntervals.reindex (longWindow c m))
    (poleSelect (ULift.down (α := d.unop ⟶ poleCell c m) f))).symm

/-- A face at the bottom of the last time is in the sides over the base. -/
theorem cubeSides_base_of_bottom (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (g : ((mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 1)))).obj d).obj l)
    (h : ∀ q, ((g.unop (Fin.last (j + 1))).toOrderHom q : ℕ) = 0) :
    (cubeSides j (faceTrace cornerBase squareFace squareFace_mem)).Mem
      (((cubeCorep j _).inv.app d).app l g) := by
  induction j with
  | zero =>
    have h1 : ∀ t : Finset (Fin 3), 1 ∈ t →
        ¬ t ⊆ (labelledFace (squareFace ≫ g)).1 1 := fun t ht e => by
      obtain ⟨q, hq⟩ := (mem_labelledFace_iff (squareFace ≫ g) 1 1).1 (e ht)
      change
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((g.unop 1).toOrderHom q) = (1 : Fin 3) at hq
      rw [show ((g.unop 1).toOrderHom q : Fin 2) = 0 from Fin.ext (h q)] at hq
      exact absurd hq (by decide)
    have hs : labelledFace (squareFace ≫ g) ∈ CobordismLow.Local.cornerSides :=
      ⟨⟨CobordismLow.Local.pairCorner.lower (labelledFace_comp_le squareFace g) squareFace_mem,
        fun e => h1 _ (by decide) e.2.2⟩, fun e => h1 _ (by decide) e.2.2⟩
    exact ⟨⟨hs, fun e => h1 _ (by decide) e.2.2⟩, hs, fun e => h1 _ (by decide) e.2.2⟩
  | succ j ih =>
    exact Or.inr (ih (d := (tailPart (j + 2)).obj d) (Quiver.Hom.op fun i ↦ g.unop i.succ) h)

/-- A sphere over windows around minus one and one is empty over a single one of them. -/
theorem reindex_sphereSimplex_M_eq_empty {l : ℕ} {K K' : Fin (c + 1 + m) → ℕ}
    {I : ∀ i, IntSimplex (K i) l} (hI : IsPlacedSphere I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (i : Fin (c + 1 + m))
    (ha : ∀ j s, (I i).a j s = 2 * ((j : ℕ) : ℝ) - 1 - 1 / 4)
    (hb : ∀ j s, (I i).b j s = 2 * ((j : ℕ) : ℝ) - 1 + 1 / 4)
    (hi : g i 0 = g i (Fin.last _)) : ((sphereSimplex I hI).reindex g).M = ∅ := by
  rw [reindex_sphereSimplex]
  refine carrier_sphereEquation_eq_empty _ i fun s => ?_
  simp only [IntSimplex.reindex_a, IntSimplex.reindex_b, ha, hb, ← hi]
  rcases Nat.eq_zero_or_pos (g i 0 : ℕ) with h | h
  · left
    rw [h]
    norm_num
  · right
    have h' : (1 : ℝ) ≤ ((g i 0 : ℕ) : ℝ) := by exact_mod_cast h
    linarith

/-- The windows of the member of the sphere, in the long selection, are centred at the odd
integers. -/
theorem splitIntervals_longWindow_ends {l : ℕ} (i : Fin (c + 1 + (m + 1)))
    (j : Fin ((poleCell c m i.castSucc).len + 1)) (s : ExtSimplex l) :
    ((splitIntervals c (m + 1) l i).reindex (longWindow c m i)).a j s =
        2 * ((j : ℕ) : ℝ) - 1 - 1 / 4 ∧
      ((splitIntervals c (m + 1) l i).reindex (longWindow c m i)).b j s =
        2 * ((j : ℕ) : ℝ) - 1 + 1 / 4 :=
  ⟨congrArg (· - 1 / 4) (splitMark_longWindow i j), congrArg (· + 1 / 4) (splitMark_longWindow i j)⟩

/-- At stage one the windows of the cell are those of the member of the sphere. -/
theorem poleWindows_one_eq_splitIntervals {l : ℕ} (i : Fin (c + 1 + (m + 1))) :
    poleWindows (poleCell c m i.castSucc).len (fun _ : Fin (l + 1) => 1) =
      (splitIntervals c (m + 1) l i).reindex (longWindow c m i) :=
  IntSimplex.ext
    (funext₂ fun j s => by
      refine Eq.trans ?_ (splitIntervals_longWindow_ends i j s).1.symm
      simp [poleWindows, poleStage, s.2, Real.smoothTransition.one]; ring)
    (funext₂ fun j s => by
      refine Eq.trans ?_ (splitIntervals_longWindow_ends i j s).2.symm
      simp [poleWindows, poleStage, s.2, Real.smoothTransition.one]; ring)

/-- An entry of a face of the cell, read in the cube. -/
theorem squareEntry_val {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (g : d.unop ⟶ poleCell c m) (i : Fin (c + 1 + m + 2)) (q : Fin ((d.unop i).len + 1)) :
    (((g ≫ eqToHom (planeIndex_square (c + 1 + m)).symm) i).toOrderHom q : ℕ) =
      (g i).toOrderHom q := by
  change ((_ ≫ (eqToHom (planeIndex_square (c + 1 + m)).symm :
    HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2) ⟶ _) _).toOrderHom q : ℕ) = _
  rw [Functor.eqToHom_proj]
  exact eqToHom_toOrderHom_val _ _

/-- **The member of the sphere is the end of the homotopy.** -/
theorem poleFace_one_eq_sphereMember {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representableBoundary.{0} (poleCell c m)).obj d).obj L) :
    poleFace (d := d) z.1.down (fun _ : Fin (L.unop.len + 1) => 1) =
      ((sphereMember c m).app d).app L z := by
  obtain ⟨⟨g⟩, hg⟩ := z
  let w := ((squareCell (c + 1 + m)).hom.app d).app L (ULift.up g)
  have hw : (cubeSides (c + 1 + m) (faceTrace cornerBoundary squareFace squareFace_mem)).Mem w :=
    (mem_cubeSides_squareCell_iff (c + 1 + m) _).2 hg
  have hlast : ∀ q, ((g (Fin.last (c + 1 + (m + 1)))).toOrderHom q : ℕ) ≤
      (g (Fin.last (c + 1 + (m + 1)))).toOrderHom (Fin.last _) :=
    fun q => (g (Fin.last (c + 1 + (m + 1)))).toOrderHom.monotone (Fin.le_last q)
  by_cases h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0
  · have hbase : (cubeSides (c + 1 + m)
        (faceTrace cornerBase squareFace squareFace_mem)).Mem w :=
      cubeSides_base_of_bottom (c + 1 + m)
        (Quiver.Hom.op (g ≫ eqToHom (planeIndex_square (c + 1 + m)).symm))
        fun q => (squareEntry_val g _ q).trans (Nat.le_zero.1 ((hlast q).trans h.le))
    have e : ((sphereMember c m).app d).app L ⟨ULift.up g, hg⟩ =
        ((emptiedSphere c m).app d).app L (((sphereSquare c m).app d).app L w) := if_pos hbase
    refine Eq.trans ?_ (e.trans (congrArg (((emptiedSphere c m).app d).app L)
      (sphereSquare_squareCell (ULift.up g)))).symm
    exact (poleFace_of_eq_zero g _ h).trans (congrArg (LabelledSimplex.empty _) (funext fun i =>
      congrArg (fun I : IntSimplex (poleCell c m i.castSucc).len L.unop.len =>
        I.reindex (poleSelect g i)) (poleWindows_one_eq_splitIntervals i)))
  · rw [poleFace_one g h (J := fun i =>
        (splitIntervals c (m + 1) L.unop.len i).reindex (longWindow c m i))
      (isPlacedSphere_splitIntervals.reindex _)
      (fun i j s => (splitIntervals_longWindow_ends i j s).1)
      (fun i j s => (splitIntervals_longWindow_ends i j s).2),
      ← sphereSquare_squareCell (ULift.up g)]
    by_cases hbase : (cubeSides (c + 1 + m)
        (faceTrace cornerBase squareFace squareFace_mem)).Mem w
    · refine Eq.trans (Eq.symm ?_) (if_pos hbase).symm
      refine emptyLabelled_intervals _ _ ?_
      refine (congrArg (fun u : LabelledSimplex (pathStart (spherePlane c (m + 1)))
        (fun i : Fin (c + 1 + (m + 1)) => (d.unop i.castSucc).len) L.unop.len => u.M)
          (sphereSquare_squareCell (ULift.up g))).trans ?_
      rcases cubeSides_base_cases (c + 1 + m)
          (Quiver.Hom.op (g ≫ eqToHom (planeIndex_square (c + 1 + m)).symm)) hbase with
        ⟨i, hi, hc⟩ | hq
      · have hi' : (i : ℕ) < c + 1 + (m + 1) := by omega
        refine reindex_sphereSimplex_M_eq_empty _ _ ⟨i, hi'⟩
          (fun j s => (splitIntervals_longWindow_ends _ j s).1)
          (fun j s => (splitIntervals_longWindow_ends _ j s).2) (Fin.ext ?_)
        refine (Eq.trans (Eq.symm ?_) (congrArg Fin.val (hc 0 (Fin.last _)))).trans ?_
        all_goals exact squareEntry_val g _ _
      · exact absurd ((squareEntry_val g _ _).symm.trans (hq (Fin.last _))) h
    · exact (if_neg hbase).symm

/-- **The homotopy ends at the member of the sphere.** -/
theorem poleMove_one (d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ (poleMove c m).app d = (sphereMember c m).app d := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Eq.trans ?_ (poleFace_one_eq_sphereMember z)
  exact congrArg (poleFace (d := d) z.1.down) (funext fun _ => Nat.cast_one)

end TangleGeneral.Values
