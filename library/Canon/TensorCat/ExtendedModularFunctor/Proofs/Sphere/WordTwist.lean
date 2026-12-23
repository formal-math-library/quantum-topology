/-
The twist of one entry of a word as a motion of the face.
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.Surface.PlanarHalfTwist
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.MotionFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Placement
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# A twist in a word

The expression twisting one entry of a word turns once about its point, in coordinates
stretched as the block of the entry, and rests at the other points.

## Main definitions

* `BordismPresentation.ModularFunctor.twistExpr`: the expression.
* `BordismPresentation.ModularFunctor.twistMotion`: the motion.

## Main results

* `BordismPresentation.ModularFunctor.eval_twistExpr`.
* `BordismPresentation.ModularFunctor.figure_twistExpr`.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory TensorCat RibbonGraphB Surface.PlanarHalfTwist

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- A path of blocks which leaves the point and the framing at the place `y` of the line. -/
def RestsAt (P : ℝ → Block) (y : ℝ) : Prop :=
  ∀ t, (P t).app (1 / 2, 1 / 2) = (1 / 2, y + 1 / 2) ∧ (P t).lin (1, 0) = (1, 0)

/-- The paths of the twist at `k` in a word: turning at the place of `k`, resting elsewhere. -/
def IsTwistPath (n k : ℕ) (z : (ℝ → Block) × C × Bool) : Prop :=
  (∃ j < n, j ≠ k ∧ RestsAt z.1 (wordPos j)) ∨ ∀ t : ℝ,
    (z.1 t).app (1 / 2, 1 / 2) = (1 / 2, wordPos k + 1 / 2) ∧ ∃ c > (0 : ℝ), (z.1 t).lin (1, 0) =
      (c * Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t),
        c * Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) * (1 / 2) ^ (k + 1))

theorem app_rHalf_center (y : ℝ) :
    Block.rHalf.app (1 / 2, y + 1 / 2) = (1 / 2, 1 / 4 + y / 2 + 1 / 2) := by
  rw [Block.rHalf, Block.app_rect]
  exact Prod.ext (by ring) (by ring)

theorem RestsAt.rHalf_comp {P : ℝ → Block} {i : ℕ} (h : RestsAt P (wordPos i)) :
    RestsAt (fun t => Block.rHalf.comp (P t)) (wordPos (i + 1)) := fun t => by
  refine ⟨?_, ?_⟩
  · show (Block.rHalf.comp (P t)).app _ = _
    rw [Block.app_comp, (h t).1, app_rHalf_center, wordPos_succ]
  · show (Block.rHalf.comp (P t)).lin _ = _
    rw [Block.lin_comp, (h t).2, Block.rHalf, Block.lin_rect]
    simp

theorem IsTwistPath.rHalf_comp {n k : ℕ} {z : (ℝ → Block) × C × Bool} (h : IsTwistPath n k z) :
    IsTwistPath (n + 1) (k + 1) ((fun t => Block.rHalf.comp (z.1 t)), z.2) := by
  rcases h with ⟨j, hj, hne, h⟩ | h
  · exact Or.inl ⟨j + 1, by omega, by omega, h.rHalf_comp⟩
  · refine Or.inr fun t => ?_
    obtain ⟨hc, c, hc0, hl⟩ := h t
    refine ⟨?_, c, hc0, ?_⟩
    · show (Block.rHalf.comp (z.1 t)).app _ = _
      rw [Block.app_comp, hc, app_rHalf_center, wordPos_succ]
    · show (Block.rHalf.comp (z.1 t)).lin _ = _
      rw [Block.lin_comp, hl, Block.rHalf, Block.lin_rect]
      exact Prod.ext (by ring) (by ring)

theorem restsAt_lHalf : RestsAt (fun _ => Block.lHalf.comp Block.one) (wordPos 0) := fun _ => by
  simp only [Block.comp_one, Block.lHalf, Block.app_rect, Block.lin_rect, wordPos, Prod.mk.injEq]
  norm_num

variable [Category.{v} C]

omit [Category.{v} C] in
/-- The paths of resting strands in a word. -/
theorem restsAt_of_mem_wordRow : ∀ (L : List C),
    ∀ z ∈ (RibbonDiagramB.places (wordRow L)).zip (RibbonDiagramB.ends (wordRow L)),
      ∃ i < L.length, RestsAt (fun _ => z.1) (wordPos i)
  | [], z, hz => (List.not_mem_nil (show z ∈ ([] : List (Block × C × Bool)) from hz)).elim
  | V :: L, z, hz => by
    simp only [wordRow, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons, List.map_nil,
      List.singleton_append, List.zip_cons_cons, List.mem_cons, List.zip_map_left] at hz
    rcases hz with rfl | hz
    · exact ⟨0, by simp, restsAt_lHalf⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, hi, h⟩ := restsAt_of_mem_wordRow L y hy
      exact ⟨i + 1, by simpa using hi, h.rHalf_comp⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The expression twisting the entry `V` of the word `A V B`. -/
def twistExpr : ∀ (A : List C) (V : C) (B : List C),
    RibbonDiagramB C (wordRow (A ++ V :: B)) (wordRow (A ++ V :: B))
  | [], V, B => (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
      (RibbonDiagramB.id (wordRow B))
  | U :: A, V, B => (RibbonDiagramB.id (FreeMonoidalCategory.of (U, true))).tensor (twistExpr A V B)

omit [RightRigidCategory C] in
theorem eqToHom_whiskerLeft {X A B : C} (h : A = B) (e : X ⊗ A = X ⊗ B) :
    eqToHom e = X ◁ eqToHom h := by
  subst h
  simp

/-- It evaluates to the twist there. -/
theorem eval_twistExpr [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    ∀ (A : List C) (V : C) (B : List C),
      RibbonDiagramB.eval θ (twistExpr A V B) = eqToHom (obj_wordRow _) ≫ twistAt θ A V B ≫
        eqToHom (obj_wordRow _).symm
  | [], V, B => by
    show θ.hom.app V ⊗ₘ 𝟙 (RibbonDiagramB.obj (wordRow B)) = _
    show _ = eqToHom (congrArg (V ⊗ ·) (obj_wordRow B)) ≫ θ.hom.app V ▷ tensorWord B ≫
      eqToHom (congrArg (V ⊗ ·) (obj_wordRow B).symm)
    have key : ∀ {X Y : C} (h : X = Y) (e : V ⊗ X = V ⊗ Y) (e' : V ⊗ Y = V ⊗ X),
        θ.hom.app V ▷ X = eqToHom e ≫ θ.hom.app V ▷ Y ≫ eqToHom e' := by
      rintro X _ rfl e e'
      simp
    rw [tensorHom_id]
    exact key (obj_wordRow B) _ _
  | U :: A, V, B => by
    show 𝟙 U ⊗ₘ RibbonDiagramB.eval θ (twistExpr A V B) = _
    show _ = eqToHom (congrArg (U ⊗ ·) (obj_wordRow (A ++ V :: B))) ≫ U ◁ twistAt θ A V B ≫
      eqToHom (congrArg (U ⊗ ·) (obj_wordRow (A ++ V :: B)).symm)
    rw [eqToHom_whiskerLeft (obj_wordRow (A ++ V :: B)),
      eqToHom_whiskerLeft (obj_wordRow (A ++ V :: B)).symm, id_tensorHom, eval_twistExpr θ A V B]
    simp

/-- Its paths. -/
theorem exists_paths_twistExpr : ∀ (A : List C) (V : C) (B : List C),
    ∃ L : List ((ℝ → Block) × C × Bool), (∀ z ∈ L, ContDiff ℝ ∞ z.1) ∧
      (twistExpr A V B).figure = pathFigure L ∧
      L.map (fun z => (z.1 0, z.2)) = (RibbonDiagramB.places (wordRow (A ++ V :: B))).zip
        (RibbonDiagramB.ends (wordRow (A ++ V :: B))) ∧
      ∀ z ∈ L, IsTwistPath (A ++ V :: B).length A.length z
  | [], V, B => by
    refine ⟨((fun t => Block.lHalf.comp (Block.fullTurn t)), V, true) ::
      ((((RibbonDiagramB.places (wordRow B)).zip (RibbonDiagramB.ends (wordRow B))).map
        fun z => ((fun _ => z.1), z.2)).map fun z => ((fun t => Block.rHalf.comp (z.1 t)), z.2)),
      ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Block.contDiff_comp (m := fun _ : ℝ => Block.lHalf) contDiff_const
          Block.contDiff_fullTurn
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        show ContDiff ℝ ∞ fun _ : ℝ => Block.rHalf.comp x.1
        exact contDiff_const
    · show ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))).tubeFigure
          Block.fullTurn).map (Block.tube fun _ => Block.lHalf) ⊔
        (RibbonDiagramB.boundary (wordRow B)).cylinder.map (Block.tube fun _ => Block.rHalf) = _
      rw [pathFigure_cons, cylinder_boundary, pathFigure_map_tube _ fun z hz => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact contDiff_const]
      congr 1
      rw [Boundary.tubeFigure, Boundary.tubeFigure,
        Figure.map_tube_tube contDiff_const Block.contDiff_fullTurn]
      rfl
    · simp only [List.nil_append, wordRow, RibbonDiagramB.places, RibbonDiagramB.ends,
        List.map_cons, List.map_nil, List.singleton_append, List.zip_cons_cons, List.map_map,
        List.zip_map_left]
      refine List.cons_eq_cons.2 ⟨Prod.ext ?_ rfl, ?_⟩
      · simp only [Block.fullTurn, smoothStep_of_le (show (1 / 9 : ℝ) < 2 / 9 by norm_num)
          (show (0 : ℝ) ≤ 1 / 9 by norm_num), smoothStep_of_le
          (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (show (0 : ℝ) ≤ 7 / 9 by norm_num),
          smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num)
            (show (0 : ℝ) ≤ 4 / 9 by norm_num)]
        simp [Block.spin, Block.lHalf, Block.comp, Block.one, Block.rect, Block.app, Block.lin]
      · exact List.map_congr_left fun z _ => rfl
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · refine Or.inr fun t => ?_
        show (Block.lHalf.comp (Block.fullTurn t)).app _ = _ ∧ ∃ c > (0 : ℝ),
          (Block.lHalf.comp (Block.fullTurn t)).lin _ = _
        simp only [Block.app_comp, Block.lin_comp, Block.fullTurn]
        set c := 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2
        have hc : 0 < c := by
          have := smoothStep_le_one (1 / 9 : ℝ) (2 / 9) t
          have := smoothStep_nonneg (7 / 9 : ℝ) (8 / 9) t
          simp only [c]
          linarith
        refine ⟨?_, c, hc, ?_⟩
        · simp [Block.spin, Block.lHalf, Block.rect, Block.app, wordPos]
          constructor <;> ring
        · simp [Block.spin, Block.lHalf, Block.rect, Block.lin]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, hi, h⟩ := restsAt_of_mem_wordRow B x hx
        exact Or.inl ⟨i + 1, by simpa using hi, by simp, h.rHalf_comp⟩
  | U :: A, V, B => by
    obtain ⟨L, hs, hfig, h0, hL⟩ := exists_paths_twistExpr A V B
    refine ⟨((fun _ => Block.lHalf.comp Block.one), U, true) ::
      L.map fun z => ((fun t => Block.rHalf.comp (z.1 t)), z.2), ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact contDiff_const
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact Block.contDiff_comp (m := fun _ : ℝ => Block.rHalf) contDiff_const (hs y hy)
    · show (RibbonDiagramB.boundary (FreeMonoidalCategory.of (U, true))).cylinder.map
          (Block.tube fun _ => Block.lHalf) ⊔
        (twistExpr A V B).figure.map (Block.tube fun _ => Block.rHalf) = _
      rw [hfig, pathFigure_cons, pathFigure_map_tube _ hs]
      congr 1
      show _ = ((RibbonDiagramB.point (U, true)).cylinder).map (Block.tube _)
      rw [Block.comp_one]
      rfl
    · simp only [List.cons_append, wordRow, RibbonDiagramB.places, RibbonDiagramB.ends,
        List.map_cons, List.map_nil, List.nil_append, List.zip_cons_cons, List.map_map,
        List.zip_map_left]
      rw [← h0, List.map_map]
      exact List.cons_eq_cons.2 ⟨rfl, List.map_congr_left fun z _ => rfl⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl ⟨0, by simp, by simp, restsAt_lHalf⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact (hL y hy).rHalf_comp

/-- Full turns of the disc of radius `1 / 4` about the origin, fixed from the radius `1 / 2`
on. -/
def holeTurnMotion : PlaneMotion where
  toFun t w := rotation 0 (1 / 16) (1 / 4) (2 * smoothStep (4 / 9) (5 / 9) t, w)
  invFun t w := rotation 0 (1 / 16) (1 / 4) (-(2 * smoothStep (4 / 9) (5 / 9) t), w)
  left_inv _ _ := rotation_neg_rotation _ _ _ _ _
  right_inv _ _ := rotation_rotation_neg _ _ _ _ _
  contDiff_toFun := (contDiff_rotation _ _ _).comp
    ((contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_fst)).prodMk contDiff_snd)
  contDiff_invFun := (contDiff_rotation _ _ _).comp
    ((contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_fst)).neg.prodMk contDiff_snd)
  of_le t ht w := by
    rw [smoothStep_of_le (by norm_num) (by linarith), mul_zero, rotation_zero]
  of_ge t ht := by
    funext w
    rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) (by norm_num)]
  exists_fixed := ⟨1, fun t w hw => rotation_of_ge (by norm_num) _ (by
    rw [sub_zero]
    nlinarith)⟩

/-- The motion of the twist of the entry `k`. -/
def twistMotion (k : ℕ) : PlaneMotion :=
  holeTurnMotion.conjAffine (wordPos k : ℂ)
    (stretch ((1 / 2) ^ (k + 1)) 1 (by positivity) one_ne_zero)

theorem twistMotion_apply (k : ℕ) (t : ℝ) (w : ℂ) :
    twistMotion k t w = (wordPos k : ℂ) + stretch ((1 / 2) ^ (k + 1)) 1 (by positivity) one_ne_zero
      (holeTurnMotion t ((stretch ((1 / 2) ^ (k + 1)) 1 (by positivity) one_ne_zero).symm
        (w - wordPos k))) :=
  rfl

/-- The distance of two places of a word in the coordinates of one of them. -/
theorem three_quarters_le_abs_wordPos {i k : ℕ} (h : i ≠ k) :
    3 / 4 * (1 / 2 : ℝ) ^ (k + 1) ≤ |wordPos i - wordPos k| := by
  have hp : ∀ m : ℕ, (0 : ℝ) < (1 / 2) ^ m := fun m => by positivity
  rcases Nat.lt_or_ge i k with hik | hik
  · have h1 : ((1 / 2 : ℝ)) ^ k ≤ (1 / 2) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hik
    have h2 := hp k
    rw [pow_succ] at h1
    refine le_trans ?_ (neg_le_abs _)
    simp only [wordPos, pow_succ]
    linarith
  · have h1 : ((1 / 2 : ℝ)) ^ i ≤ (1 / 2) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := hp k
    rw [pow_succ] at h1
    refine le_trans ?_ (le_abs_self _)
    simp only [wordPos, pow_succ]
    linarith

theorem twistMotion_eventuallyEq_id {i k : ℕ} (h : i ≠ k) (t : ℝ) :
    twistMotion k t =ᶠ[𝓝 (wordPos i : ℂ)] id := by
  have hw : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have h1 := three_quarters_le_abs_wordPos h
  have ho : IsOpen {w : ℂ | 1 / 2 * (1 / 2 : ℝ) ^ (k + 1) < |w.re - wordPos k|} :=
    isOpen_lt continuous_const (Complex.continuous_re.sub continuous_const).abs
  filter_upwards [ho.mem_nhds (show 1 / 2 * (1 / 2 : ℝ) ^ (k + 1) < |(wordPos i : ℂ).re - wordPos k|
    by rw [Complex.ofReal_re]; linarith)] with w hw'
  set v := (stretch ((1 / 2) ^ (k + 1)) 1 hw.ne' one_ne_zero).symm (w - wordPos k) with hv
  have hre : (1 / 2 : ℝ) ^ (k + 1) * v.re = w.re - wordPos k := by
    have := congrArg Complex.re ((stretch ((1 / 2) ^ (k + 1)) 1 hw.ne'
      one_ne_zero).apply_symm_apply (w - wordPos k))
    rw [stretch_apply, ← hv] at this
    simpa using this
  have hbig : 1 / 2 < |v.re| := by
    replace hw' : 1 / 2 * (1 / 2 : ℝ) ^ (k + 1) < |w.re - wordPos k| := hw'
    rw [← hre, abs_mul, abs_of_pos hw] at hw'
    nlinarith
  have hfix : holeTurnMotion t v = v :=
    rotation_of_ge (by norm_num) _ (by
      rw [sub_zero]
      have := hbig.le.trans (Complex.abs_re_le_norm v)
      nlinarith)
  show twistMotion k t w = w
  rw [twistMotion_apply, ← hv, hfix, hv, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- **The figure of the twist.** -/
theorem figure_twistExpr (A : List C) (V : C) (B : List C) :
    (twistExpr A V B).figure = (RibbonDiagramB.boundary (wordRow (A ++ V :: B))).cylinder.map
      (motionMap (twistMotion A.length)) := by
  obtain ⟨L, hs, hfig, h0, hL⟩ := exists_paths_twistExpr A V B
  set k := A.length
  have hd : ∀ t w, DifferentiableAt ℝ (twistMotion k t) w := fun t w =>
    ((twistMotion k).contDiff_apply t).differentiable (by simp) w
  have hc : ∀ y : ℝ, faceCoord (1 / 2, y + 1 / 2) = (y : ℂ) := fun y => by
    apply Complex.ext <;> simp [faceCoord]
  rw [hfig]
  refine pathFigure_eq_map_motionMap _ hs h0 (twistMotion k).contDiff_toFun ?_ ?_
  · intro z hz t _
    rcases hL z hz with ⟨j, -, hj, h⟩ | h
    · rw [(h 0).1, (h t).1, hc]
      exact (twistMotion_eventuallyEq_id hj t).self_of_nhds
    · rw [(h 0).1, (h t).1, hc]
      simp [twistMotion_apply, holeTurnMotion, Surface.PlanarHalfTwist.rotation, Complex.ext_iff]
  · intro z hz t _
    rcases hL z hz with ⟨j, -, hj, h⟩ | h
    · refine ⟨1, one_pos, ?_⟩
      rw [(h 0).1, (h 0).2, (h t).2, hc, (twistMotion_eventuallyEq_id hj t).fderiv_eq, fderiv_id,
        one_smul]
      rfl
    · obtain ⟨hc0, c₀, hc₀, hl₀⟩ := h 0
      obtain ⟨-, c, hc', hl⟩ := h t
      refine ⟨c₀ / c, div_pos hc₀ hc', ?_⟩
      rw [hc0, hc, hl₀, hl]
      set D := stretch ((1 / 2) ^ (k + 1)) 1 (by positivity) one_ne_zero with hD
      set s := smoothStep (4 / 9 : ℝ) (5 / 9) t with hsdef
      let L' : ℂ →L[ℝ] ℂ := (D : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((Real.pi * (2 * s) : ℝ) * Complex.I))).comp
          (D.symm : ℂ →L[ℝ] ℂ))
      have hfd : HasFDerivAt (twistMotion k t) L' (wordPos k : ℂ) := by
        have hlin : HasFDerivAt
            (fun w : ℂ => (wordPos k : ℂ) + L' (w - wordPos k)) L' (wordPos k : ℂ) :=
          ((L'.hasFDerivAt).comp (wordPos k : ℂ)
            ((hasFDerivAt_id _).sub_const _)).const_add _
        refine hlin.congr_of_eventuallyEq ?_
        have hcont : ContinuousAt (fun w : ℂ => ‖D.symm (w - wordPos k) - 0‖ ^ 2)
            (wordPos k : ℂ) := by fun_prop
        filter_upwards [hcont.eventually_lt (continuousAt_const (y := (1 / 16 : ℝ)))
          (by simp)] with w hw
        rw [twistMotion_apply]
        show (wordPos k : ℂ) + D (rotation 0 (1 / 16) (1 / 4) (2 * s, D.symm (w - wordPos k))) = _
        rw [rotation_of_le (by norm_num) _ (le_of_lt hw)]
        simp [L']
      rw [hfd.fderiv]
      show D (Complex.exp _ * D.symm (faceLin _)) = _
      have e0 : D.symm (faceLin (c₀ * Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) (0 : ℝ)),
          c₀ * Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) (0 : ℝ)) * (1 / 2) ^ (k + 1))) =
          -(c₀ : ℂ) * Complex.I := by
        rw [ContinuousLinearEquiv.symm_apply_eq, faceLin_apply, hD, stretch_apply,
          smoothStep_of_le (by norm_num) (by norm_num)]
        apply Complex.ext <;> simp
      rw [e0, hD, stretch_apply, faceLin_apply, show Real.pi * (2 * s) = 2 * Real.pi * s by ring]
      generalize 2 * Real.pi * s = α
      apply Complex.ext <;>
        simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> field_simp

end BordismPresentation.ModularFunctor

end
