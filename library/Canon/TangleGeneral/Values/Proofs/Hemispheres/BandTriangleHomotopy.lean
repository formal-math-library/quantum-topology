import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandEquation
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandSphere
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangle
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BasedPath
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereReverse

/-!
# The triangle of a band is the sphere one dimension down

Moving the window of the last direction and straightening the sphere over it joins the doubly split
middle face to the product of the split sphere of one dimension less with the interval of the framed
point, without points on the faces at the two outer windows.  So the triangle of a theory on the
band is homotopic, with both outer vertices at the base, to the triangle of the theory read on the
sphere one dimension down, and their boundaries read backwards are homotopic.

## Main definitions

* `TangleGeneral.Values.bandStage`: the bands between the product and the middle face.

## Main results

* `TangleGeneral.Values.exists_bandTriangle_homotopy`: **the homotopy of the triangles.**
* `TangleGeneral.Values.isHomotopic_bandTriangle_boundary`: **their boundaries read backwards are
  homotopic.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ}

/-- The window of the last direction on the way from that of the framed point to the middle one. -/
def windowShift (k : ℕ) {l : ℕ} (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    IntSimplex k l where
  a _ s := -3 + Real.smoothTransition (2 * τ s.1) * (11 / 4)
  b _ s := -1 + Real.smoothTransition (2 * τ s.1) * (5 / 4)
  smooth_a _ := ⟨fun v => -3 + Real.smoothTransition (2 * τ v) * (11 / 4),
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul hτ)).mul contDiff_const), fun _ => rfl⟩
  smooth_b _ := ⟨fun v => -1 + Real.smoothTransition (2 * τ v) * (5 / 4),
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul hτ)).mul contDiff_const), fun _ => rfl⟩
  lt _ s := by
    have := Real.smoothTransition.le_one (2 * τ s.1)
    linarith
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The weight of the last coordinate: it stays zero until the window has moved. -/
def stageBend {l : ℕ} (τ : (Fin (l + 1) → ℝ) → ℝ) (v : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (2 * τ v - 1)

/-- At the end it is one. -/
theorem stageBend_one {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (h : ∀ v, τ v = 1) :
    stageBend τ = fun _ => 1 := by
  funext v
  rw [stageBend, h]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- At the beginning it is zero. -/
theorem stageBend_zero {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} {v : Fin (l + 1) → ℝ} (h : τ v = 0) :
    stageBend τ v = 0 := by
  rw [stageBend, h]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- At the beginning the window is that of the framed point. -/
theorem windowShift_zero (k : ℕ) {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h : ∀ v, τ v = 0) : windowShift k τ hτ = pointTime k l := by
  refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
    simp [windowShift, pointTime, IntSimplex.constFamily, h]

/-- The windows before the last direction: those of the triangle. -/
abbrev stageWindows (c m l : ℕ) (i : Fin (c + 1 + (m + 1))) :
    IntSimplex (triangleCount c m i.castSucc) l :=
  centredIntervals (triangleCount c m) l i.castSucc

/-- The windows of the bands are placed. -/
theorem isPlacedBand_stage {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    IsPlacedBand (K := triangleCount c m) (stageBend τ) (stageWindows c m l)
      (windowShift _ τ hτ) := by
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul hτ).sub contDiff_const),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun i t s => ?_, fun t s => ?_⟩
  · have e := triangleCount_eq c m i.castSucc
    have hi := i.is_lt
    have ht := t.is_lt
    simp only [stageWindows, centredIntervals, centredMark]
    simp only [Fin.val_castSucc] at e
    split_ifs at e with h₁ h₂
    · obtain h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
      all_goals norm_num [e, h']
    · obtain h' | h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 ∨ (t : ℕ) = 2 := by omega
      all_goals norm_num [e, h']
      omega
    · omega
  · rcases le_or_gt (2 * τ s.1 - 1) 0 with h | h
    · have e : stageBend τ s.1 = 0 := Real.smoothTransition.zero_of_nonpos h
      simp [e]
    · have e : Real.smoothTransition (2 * τ s.1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have := Real.smoothTransition.le_one (2 * τ s.1 - 1)
      constructor <;> simp only [windowShift, e, stageBend] <;> linarith

/-- Bands over equal last windows are equal. -/
theorem bandSimplex_congr {l : ℕ} {φ : (Fin (l + 1) → ℝ) → ℝ}
    {K : Fin (c + 1 + (m + 1)) → ℕ} {I : ∀ i : Fin (c + 1 + m), IntSimplex (K i.castSucc) l}
    {J J' : IntSimplex (K (Fin.last (c + 1 + m))) l} (e : J = J') (h : IsPlacedBand φ I J)
    (h' : IsPlacedBand φ I J') : bandSimplex φ I J h = bandSimplex φ I J' h' := by
  subst e
  rfl

/-- Spheres over equal windows are equal. -/
theorem sphereSimplex_congr {l : ℕ} {K : Fin (c + 1 + m) → ℕ} {I I' : ∀ i, IntSimplex (K i) l}
    (e : I = I') (h : IsPlacedSphere I) (h' : IsPlacedSphere I') :
    sphereSimplex I h = sphereSimplex I' h' := by
  subst e
  rfl

variable (c m)

/-- The bands over a parameter, as labelled tangles. -/
def stageSimplex (l : ℕ) (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    LabelledSimplex (pathStart (spherePlane c (m + 1 + 1))) (triangleCount c m) l :=
  bandSimplex _ _ _ (isPlacedBand_stage hτ)

/-- **The bands** between the product and the middle face. -/
def bandStage (l : ℕ) (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    (((labelSub (pathStart (spherePlane c (m + 1 + 1))) (bandLabels c (m + 1 + 1))).toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)))) _⦋l⦌ :=
  ⟨stageSimplex c m l τ hτ, label_bandSimplex_mem (isPlacedBand_stage hτ)⟩

/-- Pulled back along a map of vertices they are the bands of the pulled back stage. -/
theorem bandStage_map {l l' : ℕ} (f : ⦋l'⦌ ⟶ (⦋l⦌ : SimplexCategory))
    {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) {τ' : (Fin (l' + 1) → ℝ) → ℝ}
    (hτ' : ContDiff ℝ ∞ τ')
    (h : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map f.toOrderHom s).1) :
    (((labelSub (pathStart (spherePlane c (m + 1 + 1))) (bandLabels c (m + 1 + 1))).toDiagram).obj
      (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)))).map f.op
        (bandStage c m l τ hτ) = bandStage c m l' τ' hτ' := by
  have hJ : (windowShift (triangleCount c m (Fin.last (c + 1 + (m + 1)))) τ hτ).spatial
      f.toOrderHom = windowShift _ τ' hτ' := by
    refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
      simp [windowShift, IntSimplex.spatial, h]
  have h' : IsPlacedBand (K := triangleCount c m) (stageBend τ')
      (fun i => (stageWindows c m l i).spatial f.toOrderHom)
      ((windowShift _ τ hτ).spatial f.toOrderHom) :=
    hJ.symm ▸ (isPlacedBand_stage hτ' :)
  refine Subtype.ext ((spatial_bandSimplex (isPlacedBand_stage hτ) f.toOrderHom
    (fun s => congrArg (fun a => Real.smoothTransition (2 * a - 1)) (h s)) h').trans ?_)
  exact bandSimplex_congr hJ h' (isPlacedBand_stage hτ')

/-- **The edge from the middle face to the product.** -/
def bandStageEdge :
    SSet.Edge (bandStage c m 0 (fun _ => 1) contDiff_const)
      (bandStage c m 0 (fun _ => 0) contDiff_const) :=
  SSet.Edge.mk (bandStage c m 1 (fun v => v 0) (contDiff_apply ℝ ℝ 0))
    (bandStage_map c m (SimplexCategory.δ 1) _ _ fun s => by
      have := s.2
      simp [ExtSimplex.map, ExtSimplex.pushforward, SimplexCategory.δ, Finset.sum_filter] at this ⊢
      linarith)
    (bandStage_map c m (SimplexCategory.δ 0) _ _ fun s => by
      simp [ExtSimplex.map, ExtSimplex.pushforward, SimplexCategory.δ, Finset.sum_filter])

/-- A face with one outer window before the last direction is empty. -/
theorem reindex_stageSimplex_M_eq_empty {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {k : Fin (c + 1 + (m + 1 + 1)) → ℕ}
    (g : ∀ i, Fin (k i + 1) →o Fin (triangleCount c m i + 1))
    (i : Fin (c + 1 + (m + 1))) (hc : ∀ y, g i.castSucc y = g i.castSucc 0)
    (hn : 0 < triangleCount c m i.castSucc)
    (hi : (g i.castSucc 0 : ℕ) = 0 ∨ (g i.castSucc 0 : ℕ) = triangleCount c m i.castSucc) :
    ((stageSimplex c m l τ hτ).reindex g).M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have hM : p ∈ (bandSimplex _ _ _ ((isPlacedBand_stage hτ).reindex g)).M :=
    (congrArg (fun σ : LabelledSimplex _ _ _ => σ.M) (reindex_bandSimplex _ g)) ▸ hp
  have hq : IsZero _ (bandEqn c (stageBend τ)) p.2 := hM
  obtain ⟨h₁, h₂⟩ := ((mem_boxFamily_snocFamily _ _ _).1 hq.2.2).1 i
  obtain ⟨h₃, h₄⟩ := abs_le_of_sq_le_sq' (a := p.2.1 i.castSucc) (b := 1 / 2)
    ((((isPlacedBand_stage hτ).reindex g).sq_le hq i).trans_eq (by norm_num)) (by norm_num)
  simp only [stageWindows, IntSimplex.reindex, centredIntervals, centredMark] at h₁ h₂
  rw [hc (Fin.last _)] at h₂
  have hn' : (1 : ℝ) ≤ triangleCount c m i.castSucc := by exact_mod_cast hn
  rw [max_eq_left hn'] at h₁ h₂
  rcases hi with h | h
  · rw [h, Nat.cast_zero, mul_zero, zero_sub, neg_div, div_self (by linarith)] at h₂
    linarith
  · rw [h, two_mul, add_sub_cancel_right, div_self (by linarith)] at h₁
    linarith

/-- The cube over the bands sends the sides over the outer vertices to empty tangles. -/
theorem bandStage_sides {l : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)) ⟶ d) {l' : SimplexCategoryᵒᵖ}
    (h : (cubeSides (c + 1 + m) outerVertices).Mem
      (((cubeCorep (c + 1 + m) _).inv.app d).app l' f)) :
    ((stageSimplex c m l τ hτ).reindex
      fun i : Fin (c + 1 + (m + 1 + 1)) => (f.unop i).toOrderHom).M = ∅ := by
  rcases outerVertices_sides _ f h with ⟨i, hi, hc⟩ | ⟨v, hv, hf'⟩
  · have e := (triangleCount_eq c m i).trans (if_pos hi)
    refine reindex_stageSimplex_M_eq_empty c m hτ _ ⟨i, by omega⟩ (fun y => hc y 0)
      (lt_of_lt_of_eq Nat.one_pos e.symm) ?_
    exact (Nat.le_one_iff_eq_zero_or_eq_one.1
      ((Nat.le_of_lt_succ ((f.unop i).toOrderHom 0).is_lt).trans e.le)).imp id (·.trans e.symm)
  · have e := (triangleCount_eq c m ⟨c + 1 + m, by omega⟩).trans
      ((if_neg (lt_irrefl _)).trans (if_pos rfl))
    refine reindex_stageSimplex_M_eq_empty c m hτ _ ⟨c + 1 + m, by omega⟩
      (fun y => Fin.ext ((hf' y).trans (hf' 0).symm)) (lt_of_lt_of_eq Nat.two_pos e.symm) ?_
    exact hv.imp (hf' 0).trans fun h => (hf' 0).trans (h.trans e.symm)

/-- The cube at a band sends the sides to empty tangles. -/
theorem bandStage_sides_to_base (τ : (Fin (0 + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    ((cubeSides (c + 1 + m) outerVertices).ι ≫
        cubeElement (c + 1 + m) (bandStage c m 0 τ hτ) ≫ bandIntervals c (m + 1 + 1)) ≫
      emptyBand c (m + 1 + 1) =
      (cubeSides (c + 1 + m) outerVertices).ι ≫ cubeElement (c + 1 + m) (bandStage c m 0 τ hτ) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
  refine cubeElement_mem (c + 1 + m) (bandStage c m 0 τ hτ) outerVertices
    (fun {_ _} u => u.1.M = ∅) (fun {d' l'} f hf => ?_) w.1 w.2
  exact Set.eq_empty_of_forall_notMem fun p hp =>
    (Set.eq_empty_iff_forall_notMem.1 (bandStage_sides c m hτ f hf)) _ hp

/-- The homotopy of cubes sends them there. -/
theorem bandStageEdge_sides_to_base :
    (Functor.whiskerRight (cubeSides (c + 1 + m) outerVertices).ι _ ≫
        cubeHomotopy (bandStageEdge c m) ≫ bandIntervals c (m + 1 + 1)) ≫ emptyBand c (m + 1 + 1) =
      Functor.whiskerRight (cubeSides (c + 1 + m) outerVertices).ι _ ≫
        cubeHomotopy (bandStageEdge c m) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun q => ?_)
  refine Subtype.ext (emptyLabelled_intervals _ _ ?_)
  obtain ⟨⟨w, hw⟩, t⟩ := q
  let g := SSet.stdSimplex.objEquiv t
  let f := ((cubeCorep (c + 1 + m) _).hom.app d).app l w
  have hτ : ContDiff ℝ ∞ fun v : Fin (l.unop.len + 1) → ℝ =>
      ExtSimplex.pushforward g.toOrderHom v 0 :=
    (contDiff_apply ℝ ℝ 0).comp (ExtSimplex.pushforward g.toOrderHom).contDiff
  have hf := bandStage_sides c m hτ f (l' := l)
    (by rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, Iso.hom_inv_id])
  refine Eq.trans ?_ hf
  exact congrArg (fun σ : LabelledSimplex (pathStart (spherePlane c (m + 1 + 1)))
      (triangleCount c m) l.unop.len =>
        (σ.reindex fun i : Fin (c + 1 + (m + 1 + 1)) => (f.unop i).toOrderHom).M)
    (congrArg Subtype.val (bandStage_map c m (l := 1) g _ hτ fun _ => rfl))

/-- **At the end it is the middle face.** -/
theorem bandStage_one :
    bandStage c m 0 (fun _ => 1) contDiff_const = triangleElement c m := by
  have e : bandWindows (K := triangleCount c m) (stageWindows c m 0)
      (windowShift _ (fun _ => (1 : ℝ)) contDiff_const) =
      centredIntervals (triangleCount c m) 0 := by
    funext i
    refine Fin.lastCases (n := c + 1 + (m + 1)) ?_ (fun i => ?_) i
    · refine (IntSimplex.snocFamily_last _ _).trans ?_
      have h := triangleCount_eq c m (Fin.last (c + 1 + (m + 1)))
      rw [if_neg (by simp), if_neg (by simp)] at h
      have h1 : Real.smoothTransition ((2 : ℝ) * 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      refine IntSimplex.ext ?_ ?_ <;> funext y s <;>
        have hy : (y : ℕ) = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq y.is_lt (congrArg (· + 1) h))
      all_goals
        simp only [windowShift, h1, centredIntervals, centredMark, h, hy]
        norm_num
    · exact IntSimplex.snocFamily_castSucc _ _ i
  refine Subtype.ext ((bandSimplex_eq_sphereSimplex _ (stageBend_one fun _ => rfl)
    (e ▸ (isTriangleCount_succ c m).isPlacedSphere 0)).trans (sphereSimplex_congr e _ _))

/-- **At the beginning it is the product of the split sphere one dimension down.** -/
theorem bandStage_zero :
    bandStage c m 0 (fun _ => 0) contDiff_const =
      ((bandProduct c (m + 1)).app _).app (op ⦋0⦌) (sphereElement c m) := by
  have e : stageWindows c m 0 = fun i => (splitIntervals c (m + 1) 0 i).reindex
      (splitSelect 0 (sliceCell_fits c m (a := 2) (b := 0) (by omega)) i) := by
    funext i
    have hi := i.is_lt
    have h := triangleCount_eq c m i.castSucc
    simp only [Fin.val_castSucc] at h
    have hmark : ∀ y : Fin (triangleCount c m i.castSucc + 1),
      centredMark (triangleCount c m i.castSucc) (y : ℕ) =
        splitMark c (m + 1) i
          (splitSelect 0 (sliceCell_fits c m (a := 2) (b := 0) (by omega)) i y) := fun y => by
      have hy := y.is_lt
      simp only [splitMark, splitSelect, splitCount, centredMark, h]
      split_ifs at h ⊢ <;>
        first
        | omega
        | (obtain h' | h' | h' : (y : ℕ) = 0 ∨ (y : ℕ) = 1 ∨ (y : ℕ) = 2 := by omega) <;>
            first | omega | norm_num [h', DFunLike.coe]
    refine IntSimplex.ext (funext fun y => funext fun s => ?_) (funext fun y => funext fun s => ?_)
    · change centredMark _ (y : ℕ) - _ = splitMark _ _ _ _ - _
      rw [hmark]
    · change centredMark _ (y : ℕ) + _ = splitMark _ _ _ _ + _
      rw [hmark]
  have hI : IsPlacedSphere (stageWindows c m 0) := e ▸ isPlacedSphere_splitIntervals.reindex _
  refine Subtype.ext ((bandSimplex_eq_productLabelledSimplex _
    (fun _ => stageBend_zero rfl) hI).trans ?_)
  refine (congrArg (productLabelledSimplex (equatorPathLabel c (m + 1))
    (pathStart_equatorPathLabel c (m + 1)) (sphereSimplex _ hI))
      (windowShift_zero _ _ fun _ => rfl)).trans ?_
  refine congrArg (fun σ => productLabelledSimplex (K := triangleCount c m)
    (equatorPathLabel c (m + 1)) (pathStart_equatorPathLabel c (m + 1)) σ (pointTime _ _)) ?_
  exact (sphereSimplex_congr e hI (isPlacedSphere_splitIntervals.reindex _)).trans
    (reindex_sphereSimplex isPlacedSphere_splitIntervals _).symm

section Congr

variable {j : ℕ} {J : (Fin 2 → SimplexCategory)ᵒᵖ} (S : Local.Sub (mapSpace.corep J))
  {A₀ A B₀ B : Local.Diagram (j + 2)} {i : A₀ ⟶ A} {i' : B₀ ⟶ B}

/-- Values depend on the map out of the cube alone. -/
theorem basedValue_congr {g g' : (cube j).obj (mapSpace.corep J) ⟶ A}
    {g₀ g₀' : (cubeSides j S).toDiagram ⟶ A₀} {w : g₀ ≫ i = (cubeSides j S).ι ≫ g}
    {w' : g₀' ≫ i = (cubeSides j S).ι ≫ g'} (e : g = g') (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    basedValue S g g₀ w X x = basedValue S g' g₀' w' X x := by
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono (basedEmb j X x _), basedReading_basedEmb, basedReading_basedEmb, e]

/-- Values after a map of strict theories are values at the images. -/
theorem strictMap_basedValue (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (hf : i' ≫ f = f₀ ≫ i)
    (g : (cube j).obj (mapSpace.corep J) ⟶ B) (g₀ : (cubeSides j S).toDiagram ⟶ B₀)
    (w : g₀ ≫ i' = (cubeSides j S).ι ≫ g) (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    strictMap f₀ f hf X x ≫ basedValue S g g₀ w X x =
      basedValue S (g ≫ f) (g₀ ≫ f₀)
        (by rw [Category.assoc, ← hf, ← Category.assoc, w, Category.assoc]) X x := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (basedEmb j X x _), Category.assoc, basedReading_basedEmb,
    basedReading_basedEmb, strictMap, pullback.lift_fst_assoc, Category.assoc,
    ← mapSpace.precomp_comp]

end Congr

variable (X : Local.Diagram (c + 1 + (m + 1) + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The theory read one dimension down has the value at the product. -/
theorem bandSphere_sphereValue :
    bandSphere c m X x ≫ sphereValue c m
        ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X) (truncationBase X x) =
      strictTranspose (emptyBand c (m + 1 + 1)) X x ≫
        basedValue outerVertices
          (cubeElement (c + 1 + m) (bandStage c m 0 (fun _ => 0) contDiff_const)) _
          (bandStage_sides_to_base c m _ _)
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x) := by
  refine (Category.assoc _ _ _).trans (congrArg (strictTranspose _ X x ≫ ·) ?_)
  refine (strictMap_basedValue _ (timeIntervals (c + 1) (m + 1)) (bandProduct c (m + 1))
    (emptyLabelled_bandProduct c (m + 1)) _ _ (sphere_sides_to_base c m) _ _).trans ?_
  exact basedValue_congr _ ((elementHom_cubeElement_comp _ _ _).trans
    (congrArg (cubeElement _) (bandStage_zero c m).symm)) _ _

/-- **The homotopy of the triangles**: to that of the theory read one dimension down, with both
outer vertices at the base. -/
theorem exists_bandTriangle_homotopy :
    ∃ H : basedBand c (m + 1) X x ⊗ Δ[1] ⟶
        (basedPlane (c + 1 + m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X)
          (truncationBase X x)).obj (op (DualPart.cellIndex 2 0)),
      SSet.ι₀ ≫ H = truncatedBandTriangle c m X x ∧
      SSet.ι₁ ≫ H = bandSphere c m X x ≫ sphereValue c m
          ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X) (truncationBase X x) ∧
      ∀ v : Fin 2, H ≫ (basedPlane (c + 1 + m)
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x)).map
            (triangleVertex (![0, 2] v)) =
        SSet.const (objPoint (basedPoint (c + 1 + m) _ (truncationBase X x)) _) := by
  let P := basedPath outerVertices (cubeHomotopy (bandStageEdge c m))
    (Functor.whiskerRight (cubeSides (c + 1 + m) outerVertices).ι _ ≫
      cubeHomotopy (bandStageEdge c m) ≫ bandIntervals c (m + 1 + 1))
    (bandStageEdge_sides_to_base c m)
    ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x)
  refine ⟨strictTranspose (emptyBand c (m + 1 + 1)) X x ▷ Δ[1] ≫ P, ?_, ?_, fun v => ?_⟩
  · refine (SSet.ι₀_comp_assoc _ _).trans (congrArg (strictTranspose _ X x ≫ ·) ?_)
    refine (ι₀_basedPath _ _ _ _ _ _ (ι_cubeHomotopy (bandStageEdge c m)).1 _
      (bandStage_sides_to_base c m _ _)).trans ?_
    exact basedValue_congr _ (congrArg (cubeElement _) (bandStage_one c m)) _ _
  · refine (SSet.ι₁_comp_assoc _ _).trans (Eq.trans ?_ (bandSphere_sphereValue c m X x).symm)
    exact congrArg (strictTranspose _ X x ≫ ·) (ι₁_basedPath _ _ _ _ _ _
      (ι_cubeHomotopy (bandStageEdge c m)).2 _ (bandStage_sides_to_base c m _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (basedPath_map_based _ _ _ _ _ _ (triangleVertex (![0, 2] v)) fun a => ?_)).trans
        (SSet.comp_const _ _))
    fin_cases v
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

/-- **The boundary of the band read backwards is that of the theory one dimension down**, up to
homotopy. -/
theorem isHomotopic_bandTriangle_boundary :
    Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)) ≫
        mapSpace.postcomp _ (bottomPlaneReverseIso (c + 1 + m) X x).hom)
      ((bandSphere c m X x ≫ sphereReverse c m
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x)) ≫
        sphereBoundary c m (reversedTruncation X) (truncationBase X x)) := by
  obtain ⟨H, h₀, h₁, hv⟩ := exists_bandTriangle_homotopy c m X x
  refine isHomotopic_boundaryReading_reversed c m (Z := X) x (bandTriangle_base c m X x)
    (bandSphere c m X x) H hv (h₀.trans ?_) h₁
  exact ((Category.assoc _ _ _).trans ((congrArg (truncatedBandTriangle c m X x ≫ ·)
    (Iso.inv_hom_id_app (bottomPlaneBasedSolidIso (c + 1 + m) X x) _)).trans
      (Category.comp_id _))).symm

end TangleGeneral.Values

end
