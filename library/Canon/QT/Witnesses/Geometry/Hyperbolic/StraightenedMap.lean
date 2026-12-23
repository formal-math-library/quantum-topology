import Canon.Geometry.Hyperbolic.StraightenedMap
import Canon.Geometry.Hyperbolic.StraightenedMap.Sanity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.Covering.AddCircle

open CategoryTheory Simplicial Opposite TopCat StraightenedMapSanity
open scoped Matrix

noncomputable section

namespace QT.Witnesses.Geometry.Hyperbolic.StraightenedMap

theorem lorentzForm_two (x : Fin 2 → ℝ) :
    Hyperboloid.lorentzForm 1 x = -(x 0 * x 0) + x 1 * x 1 := by
  simp [Hyperboloid.lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]

/-- The straight simplex sends the `i`-th vertex of `Δᵏ` to `vᵢ`. -/
theorem straightSimplex_vertex {n k : ℕ} (v : Fin (k + 1) → Hyperboloid.sheet n)
    (i : Fin (k + 1)) : Hyperboloid.straightSimplex v (stdSimplex.vertex i) = v i := by
  have h : ∑ j, (stdSimplex.vertex i : stdSimplex ℝ (Fin (k + 1))) j •
      (v j : Fin (n + 1) → ℝ) = v i := by
    simp [Pi.single_apply]
  refine Subtype.ext ?_
  simp only [Hyperboloid.straightSimplex, ContinuousMap.coe_mk, h, (v i).2.1, neg_neg,
    Real.sqrt_one, inv_one, one_smul]

/-- The point `(cosh t, sinh t)` of `H¹`. -/
def hypPt (t : ℝ) : Hyperboloid.sheet 1 :=
  ⟨![Real.cosh t, Real.sinh t], by
    rw [Hyperboloid.sheet, Set.mem_ofPred_eq, lorentzForm_two]
    refine ⟨?_, Real.cosh_pos t⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.cosh_sq t]⟩

theorem sheet_one_eq (x : Hyperboloid.sheet 1) : x = hypPt (Real.arsinh (x.1 1)) := by
  have hx := x.2.1
  rw [lorentzForm_two] at hx
  have h0 : (x.1 0) = √(1 + x.1 1 ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) x.2.2.le]
    nlinarith
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · simp [hypPt, Real.cosh_arsinh, h0]
  · simp [hypPt, Real.sinh_arsinh]

/-- `H¹ ≅ ℝ`, `x ↦ arsinh x₁`, the arclength coordinate. -/
def sheetHomeomorph : Hyperboloid.sheet 1 ≃ₜ ℝ where
  toFun x := Real.arsinh (x.1 1)
  invFun := hypPt
  left_inv x := (sheet_one_eq x).symm
  right_inv t := by simp [hypPt, Real.arsinh_sinh]
  continuous_toFun := Real.continuous_arsinh.comp ((continuous_apply 1).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using Real.continuous_cosh
    · simpa using Real.continuous_sinh

theorem sheetHomeomorph_hypPt (t : ℝ) : sheetHomeomorph (hypPt t) = t :=
  sheetHomeomorph.apply_symm_apply t

/-- The boost of rapidity `s`, a Lorentz isometry of `H¹`. -/
def boost (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh s, Real.sinh s; Real.sinh s, Real.cosh s]

theorem boost_hypPt (s t : ℝ) : boost s *ᵥ (hypPt t : Fin 2 → ℝ) = hypPt (t + s) := by
  ext i
  fin_cases i
  · simp [boost, hypPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cosh_add]
    ring
  · simp [boost, hypPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.sinh_add]
    ring

theorem lorentzForm_boost (s : ℝ) (v : Fin 2 → ℝ) :
    Hyperboloid.lorentzForm 1 (boost s *ᵥ v) = Hyperboloid.lorentzForm 1 v := by
  rw [lorentzForm_two, lorentzForm_two]
  simp only [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  have := Real.cosh_sq s
  linear_combination (v 1 * v 1 - v 0 * v 0) * this

/-- The translation of `H¹` by rapidity `s`. -/
def translate (s : ℝ) (z : Hyperboloid.sheet 1) : Hyperboloid.sheet 1 :=
  hypPt (sheetHomeomorph z + s)

theorem translate_apply (s : ℝ) (z : Hyperboloid.sheet 1) :
    (translate s z : Fin 2 → ℝ) = boost s *ᵥ z := by
  conv_rhs => rw [sheet_one_eq z]
  rw [boost_hypPt]
  rfl

/-- The covering `H¹ → ℝ ⧸ ℤ`, `x ↦ arsinh x₁ mod 1`. -/
def circleCover : C(Hyperboloid.sheet 1, circle) :=
  ⟨fun x => ((sheetHomeomorph x : ℝ) : AddCircle (1 : ℝ)),
    (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp sheetHomeomorph.continuous⟩

theorem circleCover_translate_int (k : ℤ) (z : Hyperboloid.sheet 1) :
    circleCover (translate k z) = circleCover z := by
  change ((sheetHomeomorph (hypPt (sheetHomeomorph z + k)) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [sheetHomeomorph_hypPt, AddCircle.coe_add]
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [hk, add_zero]
  rfl

/-- The circle `ℝ ⧸ ℤ` of length `1` is the closed hyperbolic `1`-manifold
`H¹ ⧸ ⟨boost by 1⟩`: `H¹ → ℝ ⧸ ℤ`, `x ↦ arsinh x₁ mod 1`, is a covering whose fibres are the
orbits of the boosts by integer rapidity. -/
def circleUniformization : Hyperboloid.Uniformization 1 circle where
  cover := circleCover
  isCoveringMap := (AddCircle.isCoveringMap_coe (1 : ℝ)).comp_homeomorph sheetHomeomorph
  surjective := QuotientAddGroup.mk_surjective.comp sheetHomeomorph.surjective
  exists_deck x y h := by
    set s := sheetHomeomorph y - sheetHomeomorph x
    have hs : ((s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simp only [s, AddCircle.coe_sub]
      exact sub_eq_zero.2 h.symm
    refine ⟨boost s, translate s, lorentzForm_boost s, translate_apply s, ?_, ?_⟩
    · change hypPt (sheetHomeomorph x + s) = y
      rw [add_sub_cancel, show hypPt (sheetHomeomorph y) = sheetHomeomorph.symm
        (sheetHomeomorph y) from rfl, Homeomorph.symm_apply_apply]
    · funext z
      change ((sheetHomeomorph (sheetHomeomorph.symm (sheetHomeomorph z + s)) : ℝ) :
        AddCircle (1 : ℝ)) = _
      rw [Homeomorph.apply_symm_apply, AddCircle.coe_add, hs, add_zero]
      rfl

/-- The lift of the loop: the straight segment from `(1, 0)` to `(cosh 1, sinh 1)`. -/
def loopLift : C(stdSimplex ℝ (Fin 2), Hyperboloid.sheet 1) :=
  Hyperboloid.straightSimplex ![hypPt 0, hypPt 1]

/-- The point `(1 - s, s)` of `Δ¹`, `s` clamped to `[0, 1]`. -/
def edgePt (s : ℝ) : stdSimplex ℝ (Fin 2) :=
  (stdSimplexEquivIcc ℝ).symm (Set.projIcc 0 1 zero_le_one s)

theorem continuous_edgePt : Continuous edgePt := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  · exact continuous_subtype_val.comp continuous_projIcc

theorem edgePt_coord_one (t : stdSimplex ℝ (Fin 2)) : edgePt (t 1) = t := by
  have h1 : t 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨stdSimplex.zero_le t 1, by linarith [stdSimplex.zero_le t 0, stdSimplex.add_eq_one t]⟩
  rw [edgePt, Set.projIcc_of_mem _ h1, Equiv.symm_apply_eq]
  rfl

/-- The loop traced on `[0, 1]`: `s ↦ π(loopLift(1 - s, s))`. -/
def loopPath (s : ℝ) : AddCircle (1 : ℝ) := circleCover (loopLift (edgePt s))

theorem loopLift_vertex (i : Fin 2) :
    loopLift (stdSimplex.vertex i) = ![hypPt 0, hypPt 1] i :=
  straightSimplex_vertex _ i

theorem loopPath_zero_eq_one : loopPath 0 = loopPath 1 := by
  have e0 : edgePt 0 = stdSimplex.vertex 0 := by
    rw [← edgePt_coord_one (stdSimplex.vertex 0)]
    simp
  have e1 : edgePt 1 = stdSimplex.vertex 1 := by
    rw [← edgePt_coord_one (stdSimplex.vertex 1)]
    simp
  have ht : hypPt 1 = translate ((1 : ℤ) : ℝ) (hypPt 0) := by
    rw [translate, sheetHomeomorph_hypPt]
    norm_num
  rw [loopPath, loopPath, e0, e1, loopLift_vertex, loopLift_vertex]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ht, circleCover_translate_int]

/-- The degree-one map `ℝ ⧸ ℤ → ℝ ⧸ ℤ` carrying the edge of the one-vertex triangulation onto the
projected straight segment `[(1, 0), (cosh 1, sinh 1)]`, i.e. onto the closed geodesic. -/
def loopMap : circle ⟶ circle :=
  TopCat.ofHom ⟨AddCircle.liftIco 1 0 loopPath,
    AddCircle.liftIco_zero_continuous loopPath_zero_eq_one
      (circleCover.continuous.comp (loopLift.continuous.comp continuous_edgePt)).continuousOn⟩

theorem loopMap_coe {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : loopMap (s : AddCircle (1 : ℝ)) =
    loopPath s := by
  change AddCircle.liftIco 1 0 loopPath (s : AddCircle (1 : ℝ)) = loopPath s
  rcases hs.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨hs.1, h⟩
  · rw [show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by
      rw [AddCircle.coe_period, AddCircle.coe_zero],
      AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩, loopPath_zero_eq_one]

/-- The boost by `1` translates `(1, 0)` along `H¹`: `g² x = 2 cosh 1 · g x - x`. -/
theorem isAxialTranslation_boost_one :
    Hyperboloid.IsAxialTranslation (boost 1) (hypPt 0 : Fin 2 → ℝ) := by
  have g1 : boost 1 *ᵥ (hypPt 0 : Fin 2 → ℝ) = hypPt 1 := by rw [boost_hypPt, zero_add]
  have g2 : boost 1 *ᵥ (boost 1 *ᵥ (hypPt 0 : Fin 2 → ℝ)) = hypPt 2 := by
    rw [g1, boost_hypPt]
    norm_num
  have hne (t : ℝ) (ht : t ≠ 0) : (hypPt t : Fin 2 → ℝ) ≠ hypPt 0 := by
    intro h
    have := congrFun h 1
    simp only [hypPt, Matrix.cons_val_one, Real.sinh_zero] at this
    exact ht (Real.sinh_eq_zero.1 this)
  refine ⟨g1 ▸ hne 1 one_ne_zero, g2 ▸ hne 2 two_ne_zero, -1, 2 * Real.cosh 1, ?_⟩
  rw [g2, g1]
  have c2 : Real.cosh 2 = 2 * Real.cosh 1 * Real.cosh 1 - 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.cosh_add]
    nlinarith [Real.cosh_sq (1 : ℝ)]
  have s2 : Real.sinh 2 = 2 * Real.cosh 1 * Real.sinh 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.sinh_add]
    ring
  ext i
  fin_cases i
  · simp [hypPt, c2]
    ring
  · simp [hypPt, s2]

/-- Method (b) on the circle `ℝ ⧸ ℤ = H¹ ⧸ ⟨boost by 1⟩`: the one-vertex triangulation's edge is
carried by `loopMap` onto the closed geodesic; its lift is the straight segment
`[(1, 0), (cosh 1, sinh 1)]` and the deck transformation is the boost by `1`, a loxodromic with
`(1, 0)` on its axis.
See more: thurston-gt3m-notes, §8.7, unnumbered (method (b)), p. 195. -/
def circleGeodesicLoopData :
    circleTriangulation.GeodesicLoopData circleUniformization loopMap where
  loop := circleEdge
  loop_mem := Set.mem_singleton _
  lift := loopLift
  cover_lift t := by
    rw [toSSetObjEquiv_map_app, circleEdge_apply, loopMap_coe ⟨stdSimplex.zero_le t 1,
      by linarith [stdSimplex.zero_le t 0, stdSimplex.add_eq_one t]⟩, loopPath,
      edgePt_coord_one]
    rfl
  lift_eq_straightSimplex := by
    simp only [loopLift_vertex]
    rfl
  deck := translate 1
  deckMatrix := boost 1
  deckMatrix_isometry := lorentzForm_boost 1
  deck_apply := translate_apply 1
  cover_deck z := by exact_mod_cast circleCover_translate_int 1 z
  deck_lift := by
    rw [loopLift_vertex, loopLift_vertex]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [translate, sheetHomeomorph_hypPt, zero_add]
  isAxialTranslation := by
    rw [loopLift_vertex]
    exact isAxialTranslation_boost_one

end QT.Witnesses.Geometry.Hyperbolic.StraightenedMap
