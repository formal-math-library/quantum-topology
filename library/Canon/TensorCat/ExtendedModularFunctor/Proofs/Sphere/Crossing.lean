/-
The crossing of two neighbours of a word as a motion of the face.
-/
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.CrossMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.PairSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordTwist

/-!
# A crossing in a word

With two neighbours of a word bracketed together, the expression of their crossing exchanges
their points along the motion of a crossing, in coordinates stretched as the block of the pair,
and rests at the other points.

## Main definitions

* `BordismPresentation.ModularFunctor.crossExpr`: the expression.
* `BordismPresentation.ModularFunctor.crossMotion`: the motion.

## Main results

* `BordismPresentation.ModularFunctor.rowMap_eval_crossExpr`.
* `BordismPresentation.ModularFunctor.figure_crossExpr`.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory TensorCat RibbonGraphB

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- The scale of a pair at the place `k`. -/
def pairScale (k : ℕ) : ℝ :=
  (1 / 2) ^ k / 8

theorem pairScale_pos (k : ℕ) : 0 < pairScale k := by
  unfold pairScale
  positivity

/-- The paths of the crossing at `k`: changing places about the place of `k`, resting
elsewhere. -/
def IsCrossPath (k : ℕ) (z : (ℝ → Block) × C × Bool) : Prop :=
  (∃ i, i ≠ k ∧ RestsAt z.1 (wordPos i)) ∨ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
    (z.1 t).app (1 / 2, 1 / 2) = (1 / 2 - ε * (crossPoint t).im,
        wordPos k + ε * pairScale k * (crossPoint t).re + 1 / 2) ∧
      ∃ c > (0 : ℝ), (z.1 t).lin (1, 0) = (c, 0)

theorem IsCrossPath.rHalf_comp {k : ℕ} {z : (ℝ → Block) × C × Bool} (h : IsCrossPath k z) :
    IsCrossPath (k + 1) ((fun t => Block.rHalf.comp (z.1 t)), z.2) := by
  rcases h with ⟨i, hne, h⟩ | ⟨ε, hε, h⟩
  · exact Or.inl ⟨i + 1, by omega, h.rHalf_comp⟩
  · refine Or.inr ⟨ε, hε, fun t => ?_⟩
    obtain ⟨hc, c, hc0, hl⟩ := h t
    refine ⟨?_, c, hc0, ?_⟩
    · show (Block.rHalf.comp (z.1 t)).app _ = _
      rw [Block.app_comp, hc, Block.rHalf, Block.app_rect, wordPos_succ, pairScale, pairScale,
        pow_succ]
      exact Prod.ext (by ring) (by ring)
    · show (Block.rHalf.comp (z.1 t)).lin _ = _
      rw [Block.lin_comp, hl, Block.rHalf, Block.lin_rect]
      exact Prod.ext (by ring) (by ring)

/-- The path through the front. -/
theorem isCrossPath_front (V : C) :
    IsCrossPath 0 ((fun t => Block.lHalf.comp
      (Block.cross Block.front Block.lHalf Block.rHalf t)), V, true) := by
  refine Or.inr ⟨-1, Or.inr rfl, fun t => ?_⟩
  refine ⟨?_, 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, ?_, ?_⟩
  · simp [Block.cross, Block.slide3, Block.front, Block.lHalf, Block.rHalf, Block.comp, Block.rect,
      Block.app, Block.lin, crossPoint, wordPos, pairScale]
    constructor <;> ring
  · have := smoothStep_le_one (1 / 9 : ℝ) (2 / 9) t
    have := smoothStep_nonneg (7 / 9 : ℝ) (8 / 9) t
    linarith
  · norm_num [Block.cross, Block.slide3, Block.front, Block.lHalf, Block.rHalf, Block.comp,
      Block.rect, Block.app, Block.lin]
    ring

/-- The path through the back. -/
theorem isCrossPath_back (V : C) :
    IsCrossPath 0 ((fun t => Block.lHalf.comp
      (Block.cross Block.back Block.rHalf Block.lHalf t)), V, true) := by
  refine Or.inr ⟨1, Or.inl rfl, fun t => ?_⟩
  refine ⟨?_, 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, ?_, ?_⟩
  · simp [Block.cross, Block.slide3, Block.back, Block.lHalf, Block.rHalf, Block.comp, Block.rect,
      Block.app, Block.lin, crossPoint, wordPos, pairScale]
    constructor <;> ring
  · have := smoothStep_le_one (1 / 9 : ℝ) (2 / 9) t
    have := smoothStep_nonneg (7 / 9 : ℝ) (8 / 9) t
    linarith
  · norm_num [Block.cross, Block.slide3, Block.back, Block.lHalf, Block.rHalf, Block.comp,
      Block.rect, Block.app, Block.lin]
    ring

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The expression of the crossing of the neighbours `V`, `W` in the word `A V W B`. -/
def crossExpr : ∀ (A : List C) (V W : C) (B : List C),
    RibbonDiagramB C (pairRow A V W B) (pairRow A W V B)
  | [], V, W, B => (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (W, true))).tensor (RibbonDiagramB.id (wordRow B))
  | U :: A, V, W, B => (RibbonDiagramB.id (FreeMonoidalCategory.of (U, true))).tensor
      (crossExpr A V W B)

/-- It evaluates to the braiding there. -/
theorem rowMap_eval_crossExpr [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    ∀ (A : List C) (V W : C) (B : List C),
      RibbonDiagramB.rowMap (toPairRow A V W B) ≫
        RibbonDiagramB.eval θ (crossExpr A V W B) ≫ RibbonDiagramB.rowMap (ofPairRow A W V B) =
      eqToHom (obj_wordRow _) ≫ braidAt A V W B ≫ eqToHom (obj_wordRow _).symm
  | [], V, W, B => by
    show (α_ V W (RibbonDiagramB.obj (wordRow B))).inv ≫
      ((β_ V W).hom ⊗ₘ 𝟙 (RibbonDiagramB.obj (wordRow B))) ≫
        (α_ W V (RibbonDiagramB.obj (wordRow B))).hom = _
    show _ = eqToHom (congrArg (fun X => V ⊗ W ⊗ X) (obj_wordRow B)) ≫
      ((α_ V W (tensorWord B)).inv ≫ (β_ V W).hom ▷ tensorWord B ≫
        (α_ W V (tensorWord B)).hom) ≫
      eqToHom (congrArg (fun X => W ⊗ V ⊗ X) (obj_wordRow B).symm)
    have key : ∀ {X Y : C} (h : X = Y) (e : V ⊗ W ⊗ X = V ⊗ W ⊗ Y)
        (e' : W ⊗ V ⊗ Y = W ⊗ V ⊗ X),
        (α_ V W X).inv ≫ (β_ V W).hom ▷ X ≫ (α_ W V X).hom = eqToHom e ≫
          ((α_ V W Y).inv ≫ (β_ V W).hom ▷ Y ≫ (α_ W V Y).hom) ≫ eqToHom e' := by
      rintro X _ rfl e e'
      simp
    rw [tensorHom_id]
    exact key (obj_wordRow B) _ _
  | U :: A, V, W, B => by
    show RibbonDiagramB.rowMap (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ toPairRow A V W B) ≫
      (𝟙 U ⊗ₘ RibbonDiagramB.eval θ (crossExpr A V W B)) ≫
        RibbonDiagramB.rowMap (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ ofPairRow A W V B) = _
    show _ = eqToHom (congrArg (U ⊗ ·) (obj_wordRow (A ++ V :: W :: B))) ≫ U ◁ braidAt A V W B ≫
      eqToHom (congrArg (U ⊗ ·) (obj_wordRow (A ++ W :: V :: B)).symm)
    rw [eqToHom_whiskerLeft (obj_wordRow (A ++ V :: W :: B)),
      eqToHom_whiskerLeft (obj_wordRow (A ++ W :: V :: B)).symm, RibbonDiagramB.rowMap_tensor,
      RibbonDiagramB.rowMap_tensor, RibbonDiagramB.rowMap_id]
    show (𝟙 U ⊗ₘ RibbonDiagramB.rowMap (toPairRow A V W B)) ≫
      (𝟙 U ⊗ₘ RibbonDiagramB.eval θ (crossExpr A V W B)) ≫
        (𝟙 U ⊗ₘ RibbonDiagramB.rowMap (ofPairRow A W V B)) = _
    rw [id_tensorHom, id_tensorHom, id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp,
      rowMap_eval_crossExpr θ A V W B]
    simp

/-- Its paths. -/
theorem exists_paths_crossExpr : ∀ (A : List C) (V W : C) (B : List C),
    ∃ L : List ((ℝ → Block) × C × Bool), (∀ z ∈ L, ContDiff ℝ ∞ z.1) ∧
      (crossExpr A V W B).figure = pathFigure L ∧
      L.map (fun z => (z.1 0, z.2)) = (RibbonDiagramB.places (pairRow A V W B)).zip
        (RibbonDiagramB.ends (pairRow A V W B)) ∧
      ∀ z ∈ L, IsCrossPath A.length z
  | [], V, W, B => by
    refine ⟨((fun t => Block.lHalf.comp (Block.cross Block.front Block.lHalf Block.rHalf t)),
        V, true) ::
      ((fun t => Block.lHalf.comp (Block.cross Block.back Block.rHalf Block.lHalf t)), W, true) ::
      ((((RibbonDiagramB.places (wordRow B)).zip (RibbonDiagramB.ends (wordRow B))).map
        fun z => ((fun _ => z.1), z.2)).map fun z => ((fun t => Block.rHalf.comp (z.1 t)), z.2)),
      ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Block.contDiff_comp (m := fun _ : ℝ => Block.lHalf) contDiff_const
          (Block.contDiff_cross _ _ _)
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Block.contDiff_comp (m := fun _ : ℝ => Block.lHalf) contDiff_const
          (Block.contDiff_cross _ _ _)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        show ContDiff ℝ ∞ fun _ : ℝ => Block.rHalf.comp x.1
        exact contDiff_const
    · show ((RibbonDiagramB.point (V, true)).tubeFigure
            (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
          (RibbonDiagramB.point (W, true)).tubeFigure
            (Block.cross Block.back Block.rHalf Block.lHalf)).map
              (Block.tube fun _ => Block.lHalf) ⊔
        (RibbonDiagramB.boundary (wordRow B)).cylinder.map (Block.tube fun _ => Block.rHalf) = _
      rw [pathFigure_cons, pathFigure_cons, cylinder_boundary, pathFigure_map_tube _ fun z hz => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact contDiff_const, Figure.map_sup, sup_assoc,
        Boundary.tubeFigure, Boundary.tubeFigure, Boundary.tubeFigure, Boundary.tubeFigure,
        Figure.map_tube_tube contDiff_const (Block.contDiff_cross _ _ _),
        Figure.map_tube_tube contDiff_const (Block.contDiff_cross _ _ _)]
    · simp only [pairRow, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.zip_cons_cons, List.map_map, List.zip_map_left,
        Block.cross_zero, Block.comp_one]
      exact List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2
        ⟨rfl, List.map_congr_left fun z _ => rfl⟩⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact isCrossPath_front V
      rcases List.mem_cons.1 hz with rfl | hz
      · exact isCrossPath_back W
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, -, h⟩ := restsAt_of_mem_wordRow B x hx
        exact Or.inl ⟨i + 1, by simp, h.rHalf_comp⟩
  | U :: A, V, W, B => by
    obtain ⟨L, hs, hfig, h0, hL⟩ := exists_paths_crossExpr A V W B
    refine ⟨((fun _ => Block.lHalf.comp Block.one), U, true) ::
      L.map fun z => ((fun t => Block.rHalf.comp (z.1 t)), z.2), ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact contDiff_const
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact Block.contDiff_comp (m := fun _ : ℝ => Block.rHalf) contDiff_const (hs y hy)
    · show (RibbonDiagramB.boundary (FreeMonoidalCategory.of (U, true))).cylinder.map
          (Block.tube fun _ => Block.lHalf) ⊔
        (crossExpr A V W B).figure.map (Block.tube fun _ => Block.rHalf) = _
      rw [hfig, pathFigure_cons, pathFigure_map_tube _ hs]
      congr 1
      show _ = ((RibbonDiagramB.point (U, true)).cylinder).map (Block.tube _)
      rw [Block.comp_one]
      rfl
    · simp only [pairRow, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.zip_cons_cons, List.map_map, List.zip_map_left]
      rw [← h0, List.map_map]
      exact List.cons_eq_cons.2 ⟨rfl, List.map_congr_left fun z _ => rfl⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl ⟨0, by simp, restsAt_lHalf⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact (hL y hy).rHalf_comp

/-- The motion of the crossing of the entries `k`, `k + 1`. -/
def crossMotion (k : ℕ) : PlaneMotion :=
  crossBase.conjAffine (wordPos k : ℂ) (stretch (pairScale k) 1 (pairScale_pos k).ne' one_ne_zero)

theorem crossMotion_apply (k : ℕ) (t : ℝ) (w : ℂ) : crossMotion k t w = (wordPos k : ℂ) +
    stretch (pairScale k) 1 (pairScale_pos k).ne' one_ne_zero (crossBase t
      ((stretch (pairScale k) 1 (pairScale_pos k).ne' one_ne_zero).symm (w - wordPos k))) :=
  rfl

theorem stretch_symm_re {a : ℝ} (ha : a ≠ 0) (v : ℂ) :
    ((stretch a 1 ha one_ne_zero).symm v).re = v.re / a := by
  have h := congrArg Complex.re ((stretch a 1 ha one_ne_zero).apply_symm_apply v)
  rw [stretch_apply] at h
  rw [eq_div_iff ha, mul_comm]
  simpa using h

theorem two_pairScale_lt_abs_wordPos {i k : ℕ} (h : i ≠ k) :
    2 * pairScale k < |wordPos i - wordPos k| := by
  have h1 := three_quarters_le_abs_wordPos h
  have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [pow_succ] at h1
  rw [pairScale]
  linarith

theorem crossMotion_eq_self {k : ℕ} (t : ℝ) {w : ℂ}
    (h : 2 * pairScale k ≤ |w.re - wordPos k|) : crossMotion k t w = w := by
  rw [crossMotion_apply, crossBase_of_le_norm t ?_, ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [stretch_symm_re, abs_div, abs_of_pos (pairScale_pos k), le_div_iff₀ (pairScale_pos k)]
  simpa using h

theorem crossMotion_eventuallyEq_id {i k : ℕ} (h : i ≠ k) (t : ℝ) :
    crossMotion k t =ᶠ[𝓝 (wordPos i : ℂ)] id :=
  eventually_of_mem ((isOpen_lt continuous_const
    (Complex.continuous_re.sub continuous_const).abs).mem_nhds
      (show 2 * pairScale k < |(wordPos i : ℂ).re - wordPos k| from
        two_pairScale_lt_abs_wordPos h)) fun _ hw => crossMotion_eq_self t (le_of_lt hw)

/-- Near the two points the motion is a translation and a positive scaling. -/
theorem eventually_crossMotion (k : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ w in 𝓝 ((wordPos k + ε * pairScale k : ℝ) : ℂ), ∀ t, crossMotion k t w =
      ⟨wordPos k + ε * pairScale k * (crossPoint t).re, ε * (crossPoint t).im⟩ +
        ‖crossPoint t‖ • (w - ((wordPos k + ε * pairScale k : ℝ) : ℂ)) := by
  set D := stretch (pairScale k) 1 (pairScale_pos k).ne' one_ne_zero with hD
  have hDε : D (ε : ℂ) = ((ε * pairScale k : ℝ) : ℂ) := by
    rw [hD, stretch_apply]
    apply Complex.ext <;> simp [mul_comm]
  have hc : Tendsto (fun w : ℂ => D.symm (w - wordPos k))
      (𝓝 ((wordPos k + ε * pairScale k : ℝ) : ℂ)) (𝓝 (ε : ℂ)) := by
    have h0 : Continuous fun w : ℂ => D.symm (w - wordPos k) := by fun_prop
    convert h0.tendsto _
    rw [← D.symm_apply_apply (ε : ℂ), hDε]
    push_cast
    ring_nf
  filter_upwards [hc.eventually (eventually_crossBase hε)] with w hw t
  rw [crossMotion_apply, ← hD, hw t, map_add, map_smul, map_sub, D.apply_symm_apply, hDε, hD,
    stretch_apply]
  apply Complex.ext
  · simp
    ring
  · simp

/-- **The figure of the crossing.** -/
theorem figure_crossExpr (A : List C) (V W : C) (B : List C) :
    (crossExpr A V W B).figure = (RibbonDiagramB.boundary (pairRow A V W B)).cylinder.map
      (motionMap (crossMotion A.length)) := by
  obtain ⟨L, hs, hfig, h0, hL⟩ := exists_paths_crossExpr A V W B
  set k := A.length
  have hc : ∀ x y : ℝ, faceCoord (x, y + 1 / 2) = (⟨y, 1 / 2 - x⟩ : ℂ) := fun x y => by
    apply Complex.ext <;> simp [faceCoord]
  have hc0 : ∀ y : ℝ, faceCoord (1 / 2, y + 1 / 2) = (y : ℂ) := fun y => by
    rw [hc]
    apply Complex.ext <;> simp
  rw [hfig]
  refine pathFigure_eq_map_motionMap _ hs h0 (crossMotion k).contDiff_toFun ?_ ?_
  · intro z hz t _
    rcases hL z hz with ⟨i, hi, h⟩ | ⟨ε, hε, h⟩
    · rw [(h 0).1, (h t).1, hc0]
      exact (crossMotion_eventuallyEq_id hi t).self_of_nhds
    · rw [(h 0).1, (h t).1, crossPoint_of_le (t := 0) (by norm_num)]
      simp only [Complex.one_im, Complex.one_re, mul_zero, sub_zero, mul_one]
      rw [hc0, hc, (eventually_crossMotion k hε).self_of_nhds t]
      apply Complex.ext <;> simp
  · intro z hz t _
    rcases hL z hz with ⟨i, hi, h⟩ | ⟨ε, hε, h⟩
    · refine ⟨1, one_pos, ?_⟩
      rw [(h 0).1, (h 0).2, (h t).2, hc0, (crossMotion_eventuallyEq_id hi t).fderiv_eq, fderiv_id,
        one_smul]
      rfl
    · obtain ⟨hp, c₀, hc₀, hl₀⟩ := h 0
      obtain ⟨-, c, hc', hl⟩ := h t
      have hρ : 0 < ‖crossPoint t‖ := norm_pos_iff.2 (crossPoint_ne_zero t)
      refine ⟨‖crossPoint t‖ * c₀ / c, by positivity, ?_⟩
      rw [hp, hl₀, hl, crossPoint_of_le (t := 0) (by norm_num)]
      simp only [Complex.one_im, Complex.one_re, mul_zero, sub_zero, mul_one]
      rw [hc0]
      set w₀ := ((wordPos k + ε * pairScale k : ℝ) : ℂ)
      have hfd : HasFDerivAt (crossMotion k t) (‖crossPoint t‖ • ContinuousLinearMap.id ℝ ℂ) w₀ :=
        ((((hasFDerivAt_id w₀).sub_const w₀).const_smul ‖crossPoint t‖).const_add _
          ).congr_of_eventuallyEq ((eventually_crossMotion k hε).mono fun w hw => hw t)
      rw [hfd.fderiv, faceLin_apply, faceLin_apply]
      apply Complex.ext <;> simp
      field_simp

end BordismPresentation.ModularFunctor

end
