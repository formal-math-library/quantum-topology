import Canon.TangleGeneral.Assembly.Proofs.StepPoleCornerHomotopy
import Canon.TangleGeneral.Assembly.Proofs.StepPoleEnd
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBoundary

/-!
# The boundary of the corner at a pole moved to the split sphere

Over windows with one more cut in the middle of the last direction of the slices, a round sphere
is cut between its poles.  So the move of the round sphere at a pole extends to the cube over the
boundary of the corner, while the middle cut widens to the middle window of the split sphere.

## Main definitions

* `TangleGeneral.Values.cutWindows`: the windows with the middle cut at a stage.
* `TangleGeneral.Values.cutFace`: the sphere at a stage over a face of the boundary of the corner.
* `TangleGeneral.Values.cutMove`: the homotopy of members.

## Main results

* `TangleGeneral.Values.cutWindows_zero`: at the start the windows are those with the middle cut.
* `TangleGeneral.Values.cutMove_sides`: **on the sides of the square it is the move at a pole.**
* `TangleGeneral.Values.cutMove_one`: **it ends at the member of the split sphere.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open TangleGeneral.Local TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Higher (cutIntervals cutLo cutHi cutLo_lt_cutHi
  cut_values cut_middle cut_avoid cut_mem_corner)
open CobordismGeneral.Generation (cubePairIndex cubeFaces lastFace)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (pairIndex pairCorner cornerBoundary)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-! ### The windows -/

variable {l l' j : ℕ}

/-- The middles of the windows along the axis at the end: the middle cut is around zero. -/
def cutMark (y : ℕ) : ℝ :=
  match y with
  | 0 => -3
  | 1 => -1
  | 2 => 0
  | x + 3 => 2 * x + 1

/-- The middles increase. -/
theorem monotone_cutMark : Monotone cutMark := monotone_nat_of_le_succ fun x ↦ by
  rcases x with _ | _ | _ | x
  all_goals norm_num [cutMark]

/-- The middle of a window at the end. -/
def windowMiddle (j : ℕ) (i : Fin (j + 2)) (x : ℕ) : ℝ :=
  if (i : ℕ) = j then cutMark x else 2 * (x : ℝ) - 1

/-- They increase. -/
theorem monotone_windowMiddle (i : Fin (j + 2)) : Monotone (windowMiddle j i) := fun x y h ↦ by
  unfold windowMiddle
  split_ifs
  exacts [monotone_cutMark h, by gcongr]

/-- A stage lies between zero and one. -/
theorem poleStage_mem (θ : Fin (l + 1) → ℝ) (w : Fin (l + 1) → ℝ) :
    0 ≤ poleStage θ w ∧ poleStage θ w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **The windows at a stage**: from the cell with the middle cut to the split sphere. -/
def cutWindows (j : ℕ) (θ : Fin (l + 1) → ℝ) (i : Fin (j + 2)) :
    IntSimplex (cubePairIndex j i).len l where
  a x s := (1 - poleStage θ s.1) * (if (i : ℕ) = j then cutLo x else 4 * (x : ℕ) - 3) +
    poleStage θ s.1 * (windowMiddle j i x - 1 / 4)
  b x s := (1 - poleStage θ s.1) * (if (i : ℕ) = j then cutHi x else 4 * (x : ℕ) - 1) +
    poleStage θ s.1 * (windowMiddle j i x + 1 / 4)
  smooth_a x := ⟨fun w ↦ (1 - poleStage θ w) * (if (i : ℕ) = j then cutLo x else 4 * (x : ℕ) - 3) +
    poleStage θ w * (windowMiddle j i x - 1 / 4),
    by have := contDiff_poleStage θ; fun_prop, fun _ ↦ rfl⟩
  smooth_b x := ⟨fun w ↦ (1 - poleStage θ w) * (if (i : ℕ) = j then cutHi x else 4 * (x : ℕ) - 1) +
    poleStage θ w * (windowMiddle j i x + 1 / 4),
    by have := contDiff_poleStage θ; fun_prop, fun _ ↦ rfl⟩
  lt x s := by
    obtain ⟨h₀, h₁⟩ := poleStage_mem θ s.1
    have h : (if (i : ℕ) = j then cutLo x else 4 * ((x : ℕ) : ℝ) - 3) <
        if (i : ℕ) = j then cutHi x else 4 * ((x : ℕ) : ℝ) - 1 := by
      split_ifs
      exacts [cutLo_lt_cutHi _, by linarith]
    rcases h₁.lt_or_eq with h' | h'
    · nlinarith
    · rw [h']
      linarith
  a_mono x y h s := by
    obtain ⟨h₀, h₁⟩ := poleStage_mem θ s.1
    have h₂ := monotone_windowMiddle i (show (x : ℕ) ≤ y from h)
    have h₃ : (cutIntervals j l i).a x s ≤ (cutIntervals j l i).a y s :=
      (cutIntervals j l i).a_mono x y h s
    exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) h₀)
  b_mono x y h s := by
    obtain ⟨h₀, h₁⟩ := poleStage_mem θ s.1
    have h₂ := monotone_windowMiddle i (show (x : ℕ) ≤ y from h)
    have h₃ : (cutIntervals j l i).b x s ≤ (cutIntervals j l i).b y s :=
      (cutIntervals j l i).b_mono x y h s
    exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) h₀)

/-- The windows pulled back are those of the stages pulled back. -/
theorem spatial_cutWindows (f : Fin (l' + 1) → Fin (l + 1)) (θ : Fin (l + 1) → ℝ)
    (i : Fin (j + 2)) : (cutWindows j θ i).spatial f = cutWindows j (θ ∘ f) i :=
  IntSimplex.ext (funext₂ fun x s ↦ by simp [cutWindows, poleStage_map])
    (funext₂ fun x s ↦ by simp [cutWindows, poleStage_map])

/-- At the stage zero they are those of the cell with the middle cut. -/
theorem cutWindows_zero (i : Fin (j + 2)) :
    cutWindows j (fun _ : Fin (l + 1) ↦ 0) i = cutIntervals j l i :=
  IntSimplex.ext
    (funext₂ fun x s ↦ by
      simp [cutWindows, cutIntervals, poleStage, Real.smoothTransition.zero])
    (funext₂ fun x s ↦ by
      simp [cutWindows, cutIntervals, poleStage, Real.smoothTransition.zero])

/-- A window which is not the middle cut misses the spheres. -/
theorem cutWindows_miss (θ : Fin (l + 1) → ℝ) (i : Fin (j + 2))
    (x : Fin ((cubePairIndex j i).len + 1)) (hx : ¬((i : ℕ) = j ∧ (x : ℕ) = 2))
    (s : ExtSimplex l) (y : ℝ) (ha : (cutWindows j θ i).a x s ≤ y)
    (hb : y ≤ (cutWindows j θ i).b x s) : poleDiameter θ s.1 < 4 * y ^ 2 := by
  obtain ⟨h₀, h₁⟩ := poleStage_mem θ s.1
  unfold poleDiameter
  suffices h : 3 / 4 ≤ y ∨ y ≤ -(3 / 4) by rcases h with h | h <;> nlinarith
  change (1 - poleStage θ s.1) * _ + poleStage θ s.1 * (windowMiddle j i x - 1 / 4) ≤ y at ha
  change y ≤ (1 - poleStage θ s.1) * _ + poleStage θ s.1 * (windowMiddle j i x + 1 / 4) at hb
  by_cases hi : (i : ℕ) = j
  · simp only [windowMiddle, if_pos hi] at ha hb
    generalize hn : (x : ℕ) = n at ha hb
    rcases n with _ | _ | _ | n
    · norm_num [cutMark, cutLo, cutHi] at ha hb
      exact Or.inr (by nlinarith)
    · norm_num [cutMark, cutLo, cutHi] at ha hb
      exact Or.inr (by nlinarith)
    · exact absurd ⟨hi, hn⟩ hx
    · norm_num [cutMark, cutLo, cutHi] at ha hb
      have : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
      exact Or.inl (by nlinarith)
  · simp only [windowMiddle, if_neg hi] at ha hb
    rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
    · rw [h] at hb
      norm_num at hb
      exact Or.inr (by nlinarith)
    · have : (1 : ℝ) ≤ ((x : ℕ) : ℝ) := by exact_mod_cast h
      exact Or.inl (by nlinarith)

/-- The middle cut lies strictly between the poles. -/
theorem cutWindows_inside (θ : Fin (l + 1) → ℝ) (i : Fin (j + 2))
    (x : Fin ((cubePairIndex j i).len + 1)) (hi : (i : ℕ) = j) (hx : (x : ℕ) = 2)
    (s : ExtSimplex l) (y : ℝ) (ha : (cutWindows j θ i).a x s ≤ y)
    (hb : y ≤ (cutWindows j θ i).b x s) : 4 * y ^ 2 < poleDiameter θ s.1 := by
  obtain ⟨h₀, h₁⟩ := poleStage_mem θ s.1
  unfold poleDiameter
  change (1 - poleStage θ s.1) * _ + poleStage θ s.1 * (windowMiddle j i x - 1 / 4) ≤ y at ha
  change y ≤ (1 - poleStage θ s.1) * _ + poleStage θ s.1 * (windowMiddle j i x + 1 / 4) at hb
  simp only [windowMiddle, if_pos hi, hx] at ha hb
  norm_num [cutMark, cutLo, cutHi] at ha hb
  have h : y ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
  linarith

variable (c m : ℕ)

/-- **They miss the spheres or cut them between the poles.** -/
theorem isCutRound_cutWindows (θ : Fin (l + 1) → ℝ) :
    IsCutRound (c := c) (m := m + 1) (poleDiameter θ)
      fun i : Fin (c + 1 + (m + 1)) ↦ cutWindows (c + 1 + m) θ i.castSucc where
  smooth := contDiff_const.sub (contDiff_poleStage θ)
  pos s := by
    have := (poleStage_mem θ s.1).2
    simp only [poleDiameter]
    linarith
  cut i x s y ha hb := by
    by_cases h : (i : ℕ) = c + 1 + m ∧ (x : ℕ) = 2
    · exact Or.inr ⟨by omega, cutWindows_inside θ _ x h.1 h.2 s y ha hb⟩
    · exact Or.inl (cutWindows_miss θ _ x h s y ha hb)

/-! ### The faces -/

variable {c m} {d d' : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}

/-- The selections of a face in the directions of the slices. -/
abbrev cutSelect (g : d.unop ⟶ cubePairIndex (c + 1 + m)) (i : Fin (c + 1 + (m + 1))) :
    Fin ((d.unop i.castSucc).len + 1) →o
      Fin ((cubePairIndex (c + 1 + m) i.castSucc).len + 1) :=
  (g i.castSucc).toOrderHom

/-- **The sphere at a stage over a face**: empty at the bottom of the last time. -/
def cutFace (g : d.unop ⟶ cubePairIndex (c + 1 + m)) (θ : Fin (l + 1) → ℝ) :
    LabelledSimplex (pathStart (spherePlane c (m + 1)))
      (fun i : Fin (c + 1 + (m + 1)) ↦ (d.unop i.castSucc).len) l :=
  if ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0 then
    LabelledSimplex.empty (pathStart (spherePlane c (m + 1))) fun i ↦
      (cutWindows (c + 1 + m) θ i.castSucc).reindex (cutSelect g i)
  else (cutRoundSimplex (isCutRound_cutWindows c m θ)).reindex (cutSelect g)

/-- Where the last time is constantly at the bottom it is empty. -/
theorem cutFace_of_eq_zero (g : d.unop ⟶ cubePairIndex (c + 1 + m)) (θ : Fin (l + 1) → ℝ)
    (h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0) :
    cutFace g θ =
      LabelledSimplex.empty (pathStart (spherePlane c (m + 1))) fun i ↦
      (cutWindows (c + 1 + m) θ i.castSucc).reindex (cutSelect g i) :=
  if_pos h

/-- Elsewhere it is the sphere over the selected windows. -/
theorem cutFace_of_ne_zero (g : d.unop ⟶ cubePairIndex (c + 1 + m)) (θ : Fin (l + 1) → ℝ)
    (h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) ≠ 0) :
    cutFace g θ = (cutRoundSimplex (isCutRound_cutWindows c m θ)).reindex (cutSelect g) :=
  if_neg h

/-- **It commutes with maps of vertices.** -/
theorem spatial_cutFace (f : Fin (l' + 1) → Fin (l + 1))
    (g : d.unop ⟶ cubePairIndex (c + 1 + m)) (θ : Fin (l + 1) → ℝ) :
    LabelledSimplex.spatial (e := c + 1) (n := m + 1) f (cutFace g θ) = cutFace g (θ ∘ f) := by
  by_cases h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [cutFace_of_eq_zero g θ h, cutFace_of_eq_zero g _ h]
    refine ((LabelledSimplex.empty _ _).spatial f).eq_empty rfl |>.trans
      (congrArg (LabelledSimplex.empty _) (funext fun i ↦ ?_))
    exact congrArg (·.reindex (cutSelect g i)) (spatial_cutWindows f θ _)
  · rw [cutFace_of_ne_zero g θ h, cutFace_of_ne_zero g _ h, LabelledSimplex.spatial_reindex,
      spatial_cutRoundSimplex]
    exact congrArg (LabelledSimplex.reindex (cutSelect g)) (cutRoundSimplex_congr _ _
      (funext fun _ ↦ spatial_cutWindows f θ _) fun s ↦ congrArg (2 - ·) (poleStage_map f θ s))

/-- A face over both intervals of the time keeps to one end of the axis. -/
theorem cut_single {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
    (hg : labelledFace g.op ∈ cubeFaces j cornerBoundary) {i i' : Fin (j + 2)} (hi : (i : ℕ) = j)
    (hi' : (i' : ℕ) = j + 1) {y y' : Fin ((K i').len + 1)}
    (hy : ((g i').toOrderHom y : ℕ) = 0) (hy' : ((g i').toOrderHom y' : ℕ) ≠ 0) :
    (g i).toOrderHom 0 = (g i).toOrderHom (Fin.last _) ∧ ((g i).toOrderHom 0 : ℕ) ≠ 2 := by
  have hc := cut_mem_corner hg
  have hne : ∀ x, ((g i).toOrderHom x : ℕ) ≠ 2 := fun x e ↦ by
    have := cut_middle hc hi hi' e y
    omega
  refine ⟨Fin.ext ?_, hne 0⟩
  have h₁ := (cut_values hc i' y').1 (by omega)
  obtain ⟨a₀, b₀⟩ := (cut_values hc i 0).2 hi
  obtain ⟨a₁, b₁⟩ := (cut_values hc i (Fin.last _)).2 hi
  have h₂ : ((g i).toOrderHom 0 : ℕ) ≤ (g i).toOrderHom (Fin.last _) :=
    (g i).toOrderHom.monotone (Fin.zero_le _)
  have h₃ := hne 0
  have h₄ := hne (Fin.last _)
  by_contra hne'
  exact cut_avoid hg hi hi' (x := 0) (x' := Fin.last _) (by omega) (by omega) hy
    (y' := y') (by omega)

/-- **It commutes with selecting intervals on the boundary of the corner.** -/
theorem reindex_cutFace (a : d ⟶ d') (g : d.unop ⟶ cubePairIndex (c + 1 + m))
    (hg : labelledFace g.op ∈ cubeFaces (c + 1 + m) cornerBoundary) (θ : Fin (l + 1) → ℝ) :
    (cutFace g θ).reindex (fun i ↦ (a.unop i.castSucc).toOrderHom) = cutFace (a.unop ≫ g) θ := by
  let t : Fin (c + 1 + m + 2) := Fin.last (c + 1 + m + 1)
  have hle : (((a.unop ≫ g) t).toOrderHom (Fin.last _) : ℕ) ≤
      (g t).toOrderHom (Fin.last _) :=
    (g t).toOrderHom.monotone (Fin.le_last _)
  by_cases h : ((g t).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [cutFace_of_eq_zero g θ h, cutFace_of_eq_zero _ θ (Nat.le_zero.1 (hle.trans h.le))]
    exact ((LabelledSimplex.empty _ _).reindex _).eq_empty (Set.empty_inter _)
  rw [cutFace_of_ne_zero g θ h, LabelledSimplex.reindex_comp]
  by_cases h' : (((a.unop ≫ g) t).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [cutFace_of_eq_zero _ θ h']
    let ax : Fin (c + 1 + (m + 1)) := ⟨c + 1 + m, by omega⟩
    obtain ⟨e, hne⟩ := cut_single hg (i := ax.castSucc) (i' := t) rfl rfl
      (y := (a.unop t).toOrderHom (Fin.last _)) h' (y' := Fin.last _) h
    have hc : ∀ x, cutSelect g ax x = cutSelect g ax 0 := fun x ↦
      le_antisymm (((g ax.castSucc).toOrderHom.monotone (Fin.le_last x)).trans e.ge)
        ((g ax.castSucc).toOrderHom.monotone (Fin.zero_le x))
    refine ((cutRoundSimplex _).reindex _).eq_empty
      (reindex_cutRoundSimplex_M_eq_empty _ _ ax ((hc _).trans (hc _).symm) ?_)
    intro s y ha hb
    exact cutWindows_miss θ _ _ (fun hh ↦ hne ((congrArg Fin.val (hc _)).symm.trans hh.2)) s y
      ha hb
  · rw [cutFace_of_ne_zero _ θ h']
    rfl

variable (c m) in
/-- The cube over the boundary of the corner, as faces of the cube over the corner. -/
abbrev cornerFace {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj l) :
    ((shape (cubeFaces (c + 1 + m) cornerBoundary)).toDiagram.obj d).obj l :=
  ((cubeShapeIso (c + 1 + m) cornerBoundary).hom.app d).app l z

variable (c m) in
/-- **The homotopy of members on the cube over the boundary of the corner.** -/
def cutMove :
    (cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) where
  app d :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦ cutFace (d := d) (cornerFace c m z.1).1.unop
        fun x ↦ (((SSet.stdSimplex.objEquiv z.2).toOrderHom x : ℕ) : ℝ)
      naturality := fun L L' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        let θ : Fin (L.unop.len + 1) → ℝ :=
          fun x ↦ (((SSet.stdSimplex.objEquiv z.2).toOrderHom x : ℕ) : ℝ)
        have e : cornerFace c m
              (((((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).map f) z.1) =
            ((shape (cubeFaces (c + 1 + m) cornerBoundary)).toDiagram.obj d).map f
              (cornerFace c m z.1) :=
          NatTrans.naturality_apply ((cubeShapeIso (c + 1 + m) cornerBoundary).hom.app d) f z.1
        refine ((spatial_cutFace (d := d) f.unop.toOrderHom (cornerFace c m z.1).1.unop θ).trans
          ?_).symm
        exact congrArg (cutFace (d := d) · (θ ∘ f.unop.toOrderHom))
          (congrArg (fun y ↦ y.1.unop) e).symm }
  naturality d d' a := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    have e : cornerFace c m
          ((((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).map a).app L z.1) =
        ((shape (cubeFaces (c + 1 + m) cornerBoundary)).toDiagram.map a).app L
          (cornerFace c m z.1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        ((cubeShapeIso (c + 1 + m) cornerBoundary).hom.naturality a) L) z.1
    refine Eq.trans ?_ (reindex_cutFace a (cornerFace c m z.1).1.unop (cornerFace c m z.1).2 _).symm
    exact congrArg (cutFace (d := d') · _) (congrArg (fun y ↦ y.1.unop) e))

/-! ### The sides of the square -/

/-- The vertices over the sides of the square: along the axis the outer ones. -/
theorem cornerFace_squareTrace (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj (faceTrace cornerBoundary squareFace squareFace_mem).toDiagram).obj
      d).obj l) (i : Fin (j + 2)) (y : Fin ((d.unop i).len + 1)) :
    ((((((cubeShapeIso j cornerBoundary).hom.app d).app l
        ((((cube j).map (faceTraceMap cornerBoundary squareFace squareFace_mem)).app d).app l
          z)).1).unop i).toOrderHom y : ℕ) =
      if (i : ℕ) = j then
        2 * (((((cubeCorep j (DualPart.cellIndex 1 1)).hom.app d).app l ((((cube j).map
          (faceTrace cornerBoundary squareFace squareFace_mem).ι).app d).app l z)).unop
            i).toOrderHom y : ℕ) + 1
      else (((((cubeCorep j (DualPart.cellIndex 1 1)).hom.app d).app l ((((cube j).map
          (faceTrace cornerBoundary squareFace squareFace_mem).ι).app d).app l z)).unop
            i).toOrderHom y : ℕ) := by
  induction j with
  | zero =>
    fin_cases i
    · exact (by decide : ∀ v : Fin 2,
        ((SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom v : ℕ) =
          2 * (v : ℕ) + 1) _
    · exact (by decide : ∀ v : Fin 2,
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom v : ℕ) = (v : ℕ)) _
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      exact (ih (d := (tailPart (j + 2)).obj d) z.2 i y).trans (if_congr (by simp) rfl rfl)

variable (c m) in
/-- **On the sides of the square it is the move at a pole.** -/
theorem cutMove_sides :
    Functor.whiskerRight ((cube (c + 1 + m)).map
        (faceTraceMap cornerBoundary squareFace squareFace_mem)) (tensorRight Δ[1]) ≫ cutMove c m =
      Functor.whiskerRight (sidesInBoundary (c + 1 + m)) (tensorRight Δ[1]) ≫ poleMove c m := by
  have := isIso_squareBoundary (c + 1 + m)
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let θ : Fin (L.unop.len + 1) → ℝ :=
    fun x ↦ (((SSet.stdSimplex.objEquiv z.2).toOrderHom x : ℕ) : ℝ)
  let w := cornerFace c m ((((cube (c + 1 + m)).map
    (faceTraceMap cornerBoundary squareFace squareFace_mem)).app d).app L z.1)
  let z₁ : (((cube (c + 1 + m)).obj
    (faceTrace cornerBoundary squareFace squareFace_mem).toDiagram).obj d).obj L := z.1
  let b := ((sidesInBoundary (c + 1 + m)).app d).app L z₁
  let g : d.unop ⟶ poleCell c m := b.1.down
  change cutFace (d := d) w.1.unop θ = poleFace (d := d) g θ
  let f := ((cubeCorep (c + 1 + m) (DualPart.cellIndex 1 1)).hom.app d).app L ((((cube
    (c + 1 + m)).map (faceTrace cornerBoundary squareFace squareFace_mem).ι).app d).app L z.1)
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (sidesInBoundary_ι (c + 1 + m)) d) L) z₁
  have hg : g = f.unop ≫ eqToHom (planeIndex_square (c + 1 + m)) := congrArg ULift.down hb
  have hv : ∀ (i : Fin (c + 1 + m + 2)) (y : Fin ((d.unop i).len + 1)),
      ((g i).toOrderHom y : ℕ) = (f.unop i).toOrderHom y := fun i y ↦ by
    rw [hg]
    change ((f.unop i ≫ (eqToHom (planeIndex_square (c + 1 + m)) :
      _ ⟶ HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2)) i).toOrderHom y : ℕ) = _
    rw [Functor.eqToHom_proj]
    exact eqToHom_toOrderHom_val _ _
  have hval : ∀ (i : Fin (c + 1 + m + 2)) (y : Fin ((d.unop i).len + 1)),
      ((w.1.unop i).toOrderHom y : ℕ) = if (i : ℕ) = c + 1 + m then
        2 * ((g i).toOrderHom y : ℕ) + 1 else ((g i).toOrderHom y : ℕ) := fun i y ↦ by
    rw [hv]
    exact cornerFace_squareTrace _ z.1 i y
  have hI : (fun i : Fin (c + 1 + (m + 1)) ↦
      (cutWindows (c + 1 + m) θ i.castSucc).reindex (cutSelect w.1.unop i)) =
        fun i ↦ (poleWindows _ θ).reindex (poleSelect g i) := funext fun i ↦ by
    have hv₁ : ∀ y, ((poleSelect g i y : Fin _) : ℕ) ≤ 1 := fun y ↦
      (Nat.le_of_lt_succ (poleSelect g i y).isLt).trans
        (CubeBoundary.cellIndex_len_of_lt i.castSucc.isLt).le
    refine IntSimplex.ext (funext₂ fun y s ↦ ?_) (funext₂ fun y s ↦ ?_)
    all_goals
      simp only [IntSimplex.reindex_a, IntSimplex.reindex_b, cutWindows, poleWindows,
        windowMiddle, cutSelect, hval]
      by_cases hi : (i : ℕ) = c + 1 + m
      · simp only [Fin.val_castSucc, if_pos hi]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hv₁ y) with e | e <;> simp only [e] <;>
          norm_num [cutLo, cutHi, cutMark] <;> ring
      · simp only [Fin.val_castSucc, if_neg hi]
        ring
  have ht : ((w.1.unop (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) =
      (g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) :=
    (hval _ _).trans (if_neg (by simp))
  by_cases h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0
  · exact (cutFace_of_eq_zero _ θ (ht.trans h)).trans
      ((congrArg (LabelledSimplex.empty (pathStart (spherePlane c (m + 1)))) hI).trans
        (poleFace_of_eq_zero g θ h).symm)
  · refine (cutFace_of_ne_zero _ θ (ht.trans_ne h)).trans
      (((reindex_cutRoundSimplex _ _).trans ?_).trans (poleFace_of_ne_zero g θ h).symm)
    exact (cutRoundSimplex_congr _ _ hI fun _ ↦ rfl).trans (reindex_cutRoundSimplex _ _).symm

/-! ### The end -/

/-- The vertices after flattening: along the axis one less. -/
theorem cornerFace_flat (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj (shape cornerBoundary).toDiagram).obj d).obj l) (i : Fin (j + 2))
    (hi : (i : ℕ) ≤ j) (y : Fin ((d.unop i).len + 1)) :
    (((((cubeCorep j (DualPart.cellIndex 2 0)).hom.app d).app l ((((cube j).map
      ((shape cornerBoundary).ι ≫ mapSpace.corepMap cornerFlat)).app d).app l z)).unop
        i).toOrderHom y : ℕ) =
      if (i : ℕ) = j then
        ((((((cubeShapeIso j cornerBoundary).hom.app d).app l z).1).unop i).toOrderHom y : ℕ) - 1
      else ((((((cubeShapeIso j cornerBoundary).hom.app d).app l z).1).unop
        i).toOrderHom y : ℕ) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.le_zero.1 hi)
    exact (by decide : ∀ v : Fin 4,
      ((SimplexCategory.σ (0 : Fin 3)).toOrderHom v : ℕ) = (v : ℕ) - 1) _
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_neg (Nat.succ_ne_zero j).symm).symm
    | succ i =>
      exact (ih (d := (tailPart (j + 2)).obj d) z.2 i (Nat.le_of_succ_le_succ hi) y).trans
        (if_congr (by simp) rfl rfl)

/-- The sides over the outer part: a constant entry or a face in the outer part. -/
theorem outer_of_mem_cubeSides (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (z : (((cube j).obj (shape cornerBoundary).toDiagram).obj d).obj l)
    (h : (cubeSides j outerPart).Mem z) :
    (∃ i : Fin (j + 2), (i : ℕ) < j ∧
        IsConstant ((((cubeShapeIso j cornerBoundary).hom.app d).app l z).1.unop i)) ∨
      lastFace j (labelledFace (((cubeShapeIso j cornerBoundary).hom.app d).app l z).1) ∈
        outerBase := by
  induction j with
  | zero => exact Or.inr h
  | succ j ih =>
    rcases h with h | h
    · exact Or.inl ⟨0, Nat.succ_pos _, h⟩
    · rcases ih (d := (tailPart (j + 2)).obj d) z.2 h with ⟨i, hi, hc⟩ | hq
      · exact Or.inl ⟨i.succ, Nat.succ_lt_succ hi, hc⟩
      · exact Or.inr hq

/-- A face in the outer part is on the sides over it. -/
theorem mem_cubeSides_of_outer (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (z : (((cube j).obj (shape cornerBoundary).toDiagram).obj d).obj l)
    (h : lastFace j (labelledFace (((cubeShapeIso j cornerBoundary).hom.app d).app l z).1) ∈
      outerBase) : (cubeSides j outerPart).Mem z := by
  induction j with
  | zero => exact h
  | succ j ih => exact Or.inr (ih (d := (tailPart (j + 2)).obj d) z.2 h)

/-- In the last two directions the vertices are those of a face. -/
theorem mem_lastFace_of_eq {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
    (r : Fin 2) {i : Fin (j + 2)} (hi : (i : ℕ) = j + r) (x : Fin ((K i).len + 1))
    (v : Fin ((pairIndex r).len + 1)) (hx : ((g i).toOrderHom x : ℕ) = v) :
    v ∈ (lastFace j (labelledFace g.op)).1 r := by
  obtain ⟨y, hy, e⟩ := DimensionOne.exists_mem_lastFace j _ i r hi _
    ((mem_labelledFace_iff g.op i _).2 ⟨x, rfl⟩)
  exact (Fin.ext (e.trans hx) : y = v) ▸ hy

/-- The vertices of a face in the last two directions are its own there. -/
theorem exists_mem_of_mem_lastFace {p : Fin 2 → SimplexCategory} : ∀ (j : ℕ) (i : Fin (j + 2))
    (r : Fin 2), (i : ℕ) = j + r →
      ∀ (G : CobordismLow.Local.Face 1 (CobordismGeneral.Generation.prefixIndex j p))
        (v : Fin ((p r).len + 1)), v ∈ (lastFace j G).1 r →
          ∃ x ∈ G.1 i, (x : ℕ) = v := by
  intro j
  induction j with
  | zero =>
    intro i r h G v hv
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨v, hv, rfl⟩
  | succ j ih =>
    intro i r h G v hv
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) (fun i' ↦ G.1 i'.succ, G.2) v hv

/-- A face of the boundary in the outer part which reaches the top keeps to one end of the
axis. -/
theorem outer_single {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
    (hg : labelledFace g.op ∈ cubeFaces j cornerBoundary)
    (ho : lastFace j (labelledFace g.op) ∈ outerBase) {i i' : Fin (j + 2)} (hi : (i : ℕ) = j)
    (hi' : (i' : ℕ) = j + 1) {y : Fin ((K i').len + 1)} (hy : ((g i').toOrderHom y : ℕ) ≠ 0) :
    (g i).toOrderHom 0 = (g i).toOrderHom (Fin.last _) ∧ ((g i).toOrderHom 0 : ℕ) ≠ 2 := by
  have hc := cut_mem_corner hg
  have h₁ := (cut_values hc i' y).1 (by omega)
  have ht : (1 : Fin 3) ∈ (lastFace j (labelledFace g.op)).1 1 :=
    mem_lastFace_of_eq 1 (by simpa using hi') y (1 : Fin 3) (by simp; omega)
  have h0 : (0 : Fin 1) ∈ (lastFace j (labelledFace g.op)).2 := by
    rw [CobordismGeneral.Generation.lastFace_snd]
    exact zero_mem_labelledFace g.op
  have ha : ∀ x (v : Fin 4), ((g i).toOrderHom x : ℕ) = v →
      v ∈ (lastFace j (labelledFace g.op)).1 0 :=
    fun x v hx ↦ mem_lastFace_of_eq 0 (by simpa using hi) x v hx
  have hne : ∀ x, ((g i).toOrderHom x : ℕ) ≠ 2 := fun x e ↦ ho.2 ⟨h0,
    Finset.singleton_subset_iff.2 (ha x 2 e), Finset.singleton_subset_iff.2 ht⟩
  refine ⟨Fin.ext ?_, hne 0⟩
  obtain ⟨a₀, b₀⟩ := (cut_values hc i 0).2 hi
  obtain ⟨a₁, b₁⟩ := (cut_values hc i (Fin.last _)).2 hi
  have h₂ : ((g i).toOrderHom 0 : ℕ) ≤ (g i).toOrderHom (Fin.last _) :=
    (g i).toOrderHom.monotone (Fin.zero_le _)
  have h₃ := hne 0
  have h₄ := hne (Fin.last _)
  by_contra hne'
  refine ho.1.1.1.2 ⟨h0, Finset.insert_subset (ha 0 1 ?_) (Finset.singleton_subset_iff.2
    (ha (Fin.last _) 3 ?_)), Finset.singleton_subset_iff.2 ht⟩
  · change ((g i).toOrderHom 0 : ℕ) = 1
    omega
  · change ((g i).toOrderHom (Fin.last _) : ℕ) = 3
    omega

/-- A face at the bottom of the last time is in the outer part. -/
theorem outer_of_bottom {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
    (hg : labelledFace g.op ∈ cubeFaces j cornerBoundary) {i' : Fin (j + 2)}
    (hi' : (i' : ℕ) = j + 1) (h : ∀ y, ((g i').toOrderHom y : ℕ) = 0) :
    lastFace j (labelledFace g.op) ∈ outerBase := by
  have key : ∀ t : Finset (Fin 3), 1 ∈ t → ¬ t ⊆ (lastFace j (labelledFace g.op)).1 1 :=
    fun t ht e ↦ by
      obtain ⟨x, hx, hx'⟩ := exists_mem_of_mem_lastFace j i' 1 (by simpa using hi') _ 1 (e ht)
      obtain ⟨y, rfl⟩ := (mem_labelledFace_iff g.op i' x).1 hx
      exact absurd ((h y).symm.trans hx') (by decide)
  have hs : lastFace j (labelledFace g.op) ∈ CobordismLow.Local.cornerSides :=
    ⟨hg, fun e ↦ key _ (by decide) e.2.2⟩
  exact ⟨⟨⟨hs, fun e ↦ key _ (by decide) e.2.2⟩, hs, fun e ↦ key _ (by decide) e.2.2⟩,
    fun e ↦ key _ (by decide) e.2.2⟩

variable (c m) in
/-- The windows of the split sphere selected by a face of the triangle. -/
abbrev flatSelect {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    (f : op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)) ⟶ d)
    (i : Fin (c + 1 + (m + 1))) :
    Fin ((d.unop i.castSucc).len + 1) →o Fin (splitCount c (m + 1) i + 1) :=
  (splitSelect 0 (sliceCell_fits c m (a := 2) (b := 0) (by omega)) i).comp (sliceMaps c m f i)

variable (c m) in
/-- The vertices of a face after flattening. -/
abbrev flatFace {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj L) :
    op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0)) ⟶ d :=
  ((cubeCorep (c + 1 + m) (DualPart.cellIndex 2 0)).hom.app d).app L ((((cube (c + 1 + m)).map
    ((shape cornerBoundary).ι ≫ mapSpace.corepMap cornerFlat)).app d).app L z)

/-- The whole sphere over a face. -/
theorem sphereFlat_app {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj L) :
    (((sphereFlat c m).app d).app L z :
        LabelledSimplex (pathStart (spherePlane c (m + 1)))
          (fun i : Fin (c + 1 + (m + 1)) ↦ (d.unop i.castSucc).len) L.unop.len) =
      sphereSimplex (fun i ↦ (splitIntervals c (m + 1) L.unop.len i).reindex
          (flatSelect c m (flatFace c m z) i))
        (isPlacedSphere_splitIntervals.reindex _) := by
  change LabelledSimplex.spatial (e := c + 1) (n := m + 1) _
    ((splitPart c m (a := 2) (b := 0) _).reindex _) = _
  rw [splitPart, LabelledSimplex.reindex_comp, reindex_splitSphere]
  exact spatial_sphereSimplex _ _ (isPlacedSphere_splitIntervals.reindex _)

/-- At the end the windows over a face are those of the split sphere. -/
theorem cutWindows_one {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj L) :
    (fun i : Fin (c + 1 + (m + 1)) ↦ (cutWindows (c + 1 + m)
        (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) i.castSucc).reindex
          (cutSelect (cornerFace c m z).1.unop i)) =
      fun i ↦ (splitIntervals c (m + 1) L.unop.len i).reindex
        (flatSelect c m (flatFace c m z) i) := by
  have hc := cut_mem_corner (g := (cornerFace c m z).1.unop) (cornerFace c m z).2
  refine funext fun i ↦ ?_
  have hs : ∀ s : ExtSimplex L.unop.len, poleStage (fun _ ↦ 1) s.1 = 1 := fun s ↦ by
    simp [poleStage, s.2, Real.smoothTransition.one]
  have hmid : ∀ y, windowMiddle (c + 1 + m) i.castSucc (cutSelect (cornerFace c m z).1.unop i y) =
      splitMark c (m + 1) i (flatSelect c m (flatFace c m z) i y) := fun y ↦ by
    have hv : (flatSelect c m (flatFace c m z) i y : ℕ) = if (i : ℕ) = c + 1 + m then
        ((cutSelect (cornerFace c m z).1.unop i y : Fin _) : ℕ) - 1
        else ((cutSelect (cornerFace c m z).1.unop i y : Fin _) : ℕ) := by
      change _ + (if (i : ℕ) = c + (m + 1) then 0 else 0) = _
      rw [ite_self, Nat.add_zero]
      exact cornerFace_flat _ z i.castSucc (by simp only [Fin.val_castSucc]; omega) y
    rw [windowMiddle, splitMark, hv]
    by_cases h : (i : ℕ) = c + 1 + m
    · rw [if_pos (show (i.castSucc : ℕ) = c + 1 + m from h), if_pos h, splitCount,
        if_pos (show (i : ℕ) = c + (m + 1) by omega)]
      obtain ⟨h₁, h₃⟩ := (cut_values hc i.castSucc y).2 h
      change 1 ≤ (cutSelect (cornerFace c m z).1.unop i y : ℕ) at h₁
      change (cutSelect (cornerFace c m z).1.unop i y : ℕ) ≤ 3 at h₃
      rcases (show (cutSelect (cornerFace c m z).1.unop i y : ℕ) = 1 ∨
        (cutSelect (cornerFace c m z).1.unop i y : ℕ) = 2 ∨
        (cutSelect (cornerFace c m z).1.unop i y : ℕ) = 3 by omega) with e | e | e <;>
        simp only [e] <;> norm_num [cutMark]
    · rw [if_neg (show ¬(i.castSucc : ℕ) = c + 1 + m from h), if_neg h, splitCount,
        if_neg (show ¬(i : ℕ) = c + (m + 1) by omega)]
      simp
  refine IntSimplex.ext (funext₂ fun y s ↦ ?_) (funext₂ fun y s ↦ ?_)
  all_goals
    simp only [IntSimplex.reindex_a, IntSimplex.reindex_b, cutWindows, splitIntervals, hs, hmid,
      sub_self, zero_mul, zero_add, one_mul]

/-- At the end the sphere over a face is that of the member. -/
theorem cutFace_one {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj L) :
    cutFace (d := d) (cornerFace c m z).1.unop (fun _ : Fin (L.unop.len + 1) ↦ 1) =
      ((sphereCornerMember c m).app d).app L z := by
  let g := (cornerFace c m z).1.unop
  have hg : labelledFace g.op ∈ cubeFaces (c + 1 + m) cornerBoundary := (cornerFace c m z).2
  let θ : Fin (L.unop.len + 1) → ℝ := fun _ ↦ 1
  let ax : Fin (c + 1 + (m + 1)) := ⟨c + 1 + m, by omega⟩
  have hI := cutWindows_one z
  change cutFace g θ = replaceValue (cubeSides (c + 1 + m) outerPart) (sphereFlat c m)
    (emptiedSphere c m) z
  unfold replaceValue
  split_ifs with ho
  · refine Eq.trans ?_ (congrArg (((emptiedSphere c m).app d).app L) (sphereFlat_app z)).symm
    refine Eq.trans ?_ (congrArg (LabelledSimplex.empty (pathStart (spherePlane c (m + 1)))) hI)
    by_cases h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0
    · exact cutFace_of_eq_zero g θ h
    rw [cutFace_of_ne_zero g θ h]
    refine ((cutRoundSimplex _).reindex _).eq_empty ?_
    rcases outer_of_mem_cubeSides _ z ho with ⟨i, hi, hc⟩ | hq
    · let i₀ : Fin (c + 1 + (m + 1)) := ⟨i, by omega⟩
      refine reindex_cutRoundSimplex_M_eq_empty _ _ i₀ (hc _ _) ?_
      exact cutWindows_miss θ _ _ fun hh ↦ hi.ne hh.1
    · obtain ⟨e, hne⟩ := outer_single hg hq (i := ax.castSucc)
        (i' := Fin.last (c + 1 + m + 1)) rfl rfl h
      refine reindex_cutRoundSimplex_M_eq_empty _ _ ax e ?_
      exact cutWindows_miss θ _ _ fun hh ↦ hne hh.2
  · have h : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) ≠ 0 := fun h ↦
      ho (mem_cubeSides_of_outer _ z (outer_of_bottom hg (i' := Fin.last (c + 1 + m + 1)) rfl
        fun y ↦ Nat.le_zero.1 ((Fin.le_def.1
          ((g _).toOrderHom.monotone (Fin.le_last y))).trans h.le)))
    have hJ := (isCutRound_cutWindows c m θ).reindex (cutSelect g)
    refine ((cutFace_of_ne_zero g θ h).trans (reindex_cutRoundSimplex _ _)).trans ?_
    refine ((cutRoundSimplex_congr hJ (hI ▸ hJ) hI fun _ ↦ rfl).trans
      (cutRoundSimplex_eq_sphereSimplex _ (isPlacedSphere_splitIntervals.reindex _)
        fun s ↦ ?_)).trans (sphereFlat_app z).symm
    simp [poleDiameter, θ, poleStage, s.2, Real.smoothTransition.one]
    norm_num

/-- **It ends at the member of the split sphere.** -/
theorem cutMove_one (d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ (cutMove c m).app d = (sphereCornerMember c m).app d := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine Eq.trans ?_ (cutFace_one z)
  exact congrArg (cutFace (d := d) (cornerFace c m z).1.unop) (funext fun _ ↦ Nat.cast_one)

end TangleGeneral.Values

end
