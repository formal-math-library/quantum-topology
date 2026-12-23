/-
Moving a closed part of the boundary of the four-cube into its open top facet.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.ConeMaps
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Lemmas.PiecewiseLinear.CubeBox
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates

/-!
# Moving a part of the boundary of the cube into the top facet

A closed part of the boundary of `[-1, 1]⁴` which leaves out a point is carried into the open top
facet by a piecewise-affine bijection of the cube: a signed permutation and a bend of each
coordinate bring the point to the centre of the bottom facet, and in the box chart of the boundary
without a small hole there the rest is shrunk coordinatewise.

## Main results

* `HandleCalculus.exists_cube_move`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Metric
open Knot.BoxChart (first3 punctured toBox ofBox clampTo stretch shrink depth level)
open PiecewiseLinear (IsAffineSelectionOn)

namespace HandleCalculus

/-- A continuous selection among affine maps of finite-dimensional spaces is piecewise affine. -/
theorem isPiecewiseAffineOn_of_isAffineSelectionOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hf : Continuous f) (h : IsAffineSelectionOn f univ) :
    IsPiecewiseAffineOn f s := by
  classical
  obtain ⟨A, hA⟩ := h
  refine isPiecewiseAffineOn_of_selection hf.continuousOn
    ((A.image fun a ↦ (⟨a, a.continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] F) : Finset _) : Set _)
    (Finset.finite_toSet _) fun y _ ↦ ?_
  obtain ⟨a, ha, he⟩ := hA y (mem_univ y)
  exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha), he⟩

/-- The line with slope `k` within distance `r` of the origin and slope `m` beyond. -/
def bentLine (k m r a : ℝ) : ℝ :=
  k * clampTo r a + m * (a - clampTo r a)

/-- Bending is odd. -/
theorem bentLine_neg {k m r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    bentLine k m r (-a) = -bentLine k m r a := by
  rw [bentLine, bentLine, Knot.BoxChart.clampTo_neg hr]
  ring

/-- Bending is monotone. -/
theorem monotone_bentLine {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (r : ℝ) :
    Monotone (bentLine k m r) := fun a b h ↦ by
  have h1 : clampTo r a ≤ clampTo r b := Knot.BoxChart.monotone_clampTo r h
  have h2 : a - clampTo r a ≤ b - clampTo r b := by
    simp only [clampTo, max_def, min_def]
    split_ifs <;> linarith
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hk) (mul_le_mul_of_nonneg_left h2 hm)

/-- The bent line with the reciprocal slopes undoes it. -/
theorem bentLine_bentLine {k m r : ℝ} (hk : 0 < k) (hm : 0 < m) (hr : 0 ≤ r) (a : ℝ) :
    bentLine k⁻¹ m⁻¹ (k * r) (bentLine k m r a) = a := by
  have hkr : 0 ≤ k * r := mul_nonneg hk.le hr
  have key : ∀ b, r ≤ b → bentLine k⁻¹ m⁻¹ (k * r) (bentLine k m r b) = b := fun b hb ↦ by
    have h1 : bentLine k m r b = k * r + m * (b - r) := by
      rw [bentLine, Knot.BoxChart.clampTo_of_le hr hb]
    rw [h1, bentLine, Knot.BoxChart.clampTo_of_le hkr
      (le_add_of_nonneg_right (mul_nonneg hm.le (sub_nonneg.2 hb)))]
    field_simp
    ring
  rcases le_total |a| r with h | h
  · have h1 : bentLine k m r a = k * a := by
      rw [bentLine, Knot.BoxChart.clampTo_of_abs_le h, sub_self, mul_zero, add_zero]
    rw [h1, bentLine, Knot.BoxChart.clampTo_of_abs_le (by
      rw [abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left h hk.le)]
    field_simp
    ring
  · rcases abs_choice a with e | e <;> rw [e] at h
    · exact key a h
    · have := key (-a) h
      rwa [bentLine_neg hr, bentLine_neg hkr, neg_inj] at this

/-- A coordinatewise bend read in the box chart of the boundary of the cube without a hole,
continued over the hole. -/
def boxShift (δ : ℝ) (σ : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  open scoped Classical in
  if y ∈ punctured δ then ofBox δ fun i ↦ σ (toBox δ y i)
  else Fin.snoc (fun i ↦ shrink (4 / δ) (4 - 2 * δ)
    (σ (stretch (4 / δ) (4 - 2 * δ) (first3 y i)))) (-1)

/-- An odd monotone bijection of the line which fixes `R`, and its inverse. -/
structure IsBend (R : ℝ) (σ σ' : ℝ → ℝ) : Prop where
  monotone : Monotone σ
  odd : ∀ a, σ (-a) = -σ a
  fix : σ R = R
  leftInverse : ∀ a, σ' (σ a) = a

section BoxShift

variable {δ : ℝ} {σ σ' : ℝ → ℝ}

/-- The hole with its rim. -/
def hole (δ : ℝ) : Set (Fin 4 → ℝ) :=
  {y | ‖first3 y‖ ≤ δ ∧ y 3 = -1}

/-- The punctured boundary and the hole make up the boundary. -/
theorem punctured_union_hole (hδ1 : δ ≤ 1) :
    punctured δ ∪ hole δ = sphere (0 : Fin 4 → ℝ) 1 := by
  ext y
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro (h | h)
    · exact h.1
    · rw [Knot.BoxChart.norm_eq_max, h.2, abs_neg, abs_one, max_eq_right (by linarith [h.1])]
  · intro h
    by_cases hy : δ ≤ ‖first3 y‖ ∨ y 3 = 1
    · exact .inl ⟨h, hy⟩
    · push Not at hy
      refine .inr ⟨hy.1.le, ?_⟩
      rw [Knot.BoxChart.norm_eq_max] at h
      rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at h
      · linarith [hy.1]
      · exact ((abs_eq zero_le_one).1 h).resolve_left hy.2

/-- The rim of the hole is carried to the rim of the box. -/
theorem norm_toBox_rim (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : Fin 4 → ℝ} (hy : y ∈ punctured δ)
    (hy' : y ∈ hole δ) : ‖toBox δ y‖ = 4 - δ ∧ depth y = 4 - 2 * δ := by
  have hv : ‖first3 y‖ = δ := hy'.1.antisymm (hy.2.resolve_right (by rw [hy'.2]; norm_num))
  have hd : depth y = 4 - 2 * δ := by
    rw [depth, hv, hy'.2, min_eq_left (by linarith)]
    ring
  obtain ⟨-, -, hl, h3⟩ := Knot.BoxChart.toBox_spec hδ hδ1 hy
  rw [hy'.2] at h3
  have h2 : 2 ≤ max 0 (‖toBox δ y‖ - 1) := by
    by_contra! hlt
    rw [min_eq_right hlt.le] at h3
    linarith
  have hn : 3 ≤ ‖toBox δ y‖ := by
    rcases max_choice 0 (‖toBox δ y‖ - 1) with e | e <;> rw [e] at h2 <;> linarith
  rw [level, max_eq_right (by linarith), max_eq_right (by linarith), hd] at hl
  exact ⟨by linarith, hd⟩

/-- The formula on the punctured boundary. -/
theorem boxShift_punctured {y : Fin 4 → ℝ} (hy : y ∈ punctured δ) :
    boxShift δ σ y = ofBox δ fun i ↦ σ (toBox δ y i) := by
  simp [boxShift, hy]

/-- The formula on the hole. -/
theorem boxShift_hole (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : IsBend (4 - δ) σ σ') {y : Fin 4 → ℝ}
    (hy : y ∈ hole δ) : boxShift δ σ y = Fin.snoc (fun i ↦ shrink (4 / δ) (4 - 2 * δ)
      (σ (stretch (4 / δ) (4 - 2 * δ) (first3 y i)))) (-1) := by
  by_cases hp : y ∈ punctured δ
  · obtain ⟨hn, hd⟩ := norm_toBox_rim hδ hδ1 hp hy
    rw [boxShift_punctured hp]
    have hn' : ‖fun i ↦ σ (toBox δ y i)‖ = 4 - δ := by
      rw [Knot.BoxChart.norm_map_of_monotone h.monotone h.odd, hn, h.fix]
    have hl : level (fun i ↦ σ (toBox δ y i)) = 4 - 2 * δ := by
      rw [level, hn', max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    refine Knot.BoxChart.eq_of_first3_eq ?_ ?_
    · rw [ofBox, Knot.BoxChart.first3_snoc, Knot.BoxChart.first3_snoc, hl]
      funext i
      rw [toBox, hd]
    · rw [(Knot.BoxChart.ofBox_outer hδ (by linarith) hn'.le).2, Knot.BoxChart.snoc_three]
  · simp [boxShift, hp]

/-- The punctured boundary goes into itself. -/
theorem boxShift_mem_punctured (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : IsBend (4 - δ) σ σ')
    {y : Fin 4 → ℝ} (hy : y ∈ punctured δ) :
    boxShift δ σ y ∈ punctured δ ∧ ‖fun i ↦ σ (toBox δ y i)‖ ≤ 4 - δ := by
  obtain ⟨-, hn, -, -⟩ := Knot.BoxChart.toBox_spec hδ hδ1 hy
  have hle : ‖fun i ↦ σ (toBox δ y i)‖ ≤ 4 - δ := by
    rw [Knot.BoxChart.norm_map_of_monotone h.monotone h.odd]
    exact (h.monotone hn).trans_eq h.fix
  rw [boxShift_punctured hy]
  exact ⟨(Knot.BoxChart.ofBox_spec hδ hδ1 hle).1, hle⟩

/-- The hole goes into itself. -/
theorem boxShift_mem_hole (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : IsBend (4 - δ) σ σ')
    {y : Fin 4 → ℝ} (hy : y ∈ hole δ) : boxShift δ σ y ∈ hole δ := by
  rw [boxShift_hole hδ hδ1 h hy]
  refine ⟨?_, Knot.BoxChart.snoc_three _ _⟩
  have hs : 0 ≤ 4 - 2 * δ := by linarith
  have hκ : 0 < 4 / δ := by positivity
  rw [Knot.BoxChart.first3_snoc, Knot.BoxChart.norm_map_of_monotone
    (f := fun a ↦ shrink (4 / δ) (4 - 2 * δ) (σ (stretch (4 / δ) (4 - 2 * δ) a)))
    (((Knot.BoxChart.monotone_shrink hκ.le _).comp h.monotone).comp
      (Knot.BoxChart.monotone_stretch hκ.le _))
    (fun a ↦ by rw [Knot.BoxChart.stretch_neg hs, h.odd, Knot.BoxChart.shrink_neg hs])]
  have hκδ : 4 / δ * δ = 4 := div_mul_cancel₀ _ hδ.ne'
  calc shrink (4 / δ) (4 - 2 * δ) (σ (stretch (4 / δ) (4 - 2 * δ) ‖first3 y‖))
      ≤ shrink (4 / δ) (4 - 2 * δ) (σ (stretch (4 / δ) (4 - 2 * δ) δ)) :=
        Knot.BoxChart.monotone_shrink hκ.le _
          (h.monotone (Knot.BoxChart.monotone_stretch hκ.le _ hy.1))
    _ = δ := by
      rw [Knot.BoxChart.stretch_of_le hs (by linarith), show δ + (4 - 2 * δ) = 4 - δ by ring,
        h.fix, Knot.BoxChart.shrink_of_le hκ hs (by nlinarith)]
      ring

/-- The shift of the boundary of the cube is a piecewise-affine bijection. -/
theorem isPiecewiseAffineBijOn_boxShift (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : IsBend (4 - δ) σ σ')
    (h' : IsBend (4 - δ) σ' σ) (hσ : IsPiecewiseAffineOn σ univ) :
    IsPiecewiseAffineBijOn (boxShift δ σ) (sphere 0 1) (sphere 0 1) := by
  have hc : ∀ {τ τ' : ℝ → ℝ}, IsBend (4 - δ) τ τ' → IsBend (4 - δ) τ' τ →
      ∀ y ∈ sphere (0 : Fin 4 → ℝ) 1, boxShift δ τ y ∈ sphere (0 : Fin 4 → ℝ) 1 ∧
        boxShift δ τ' (boxShift δ τ y) = y := fun {τ τ'} hτ hτ' y hy ↦ by
    rw [← punctured_union_hole hδ1] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨hm, hle⟩ := boxShift_mem_punctured hδ hδ1 hτ hy
      refine ⟨.inl hm, ?_⟩
      rw [boxShift_punctured hm, boxShift_punctured hy, Knot.BoxChart.toBox_ofBox hδ hδ1 hle]
      simp only [hτ.leftInverse]
      exact Knot.BoxChart.ofBox_toBox hδ hδ1 hy
    · have hm := boxShift_mem_hole hδ hδ1 hτ hy
      refine ⟨.inr hm, ?_⟩
      rw [boxShift_hole hδ hδ1 hτ' hm, boxShift_hole hδ hδ1 hτ hy]
      refine Knot.BoxChart.eq_of_first3_eq ?_ ?_
      · funext i
        simp only [Knot.BoxChart.first3_snoc]
        rw [Knot.BoxChart.stretch_shrink (by positivity) (by linarith), hτ.leftInverse,
          Knot.BoxChart.shrink_stretch (by positivity) (by linarith)]
      · rw [Knot.BoxChart.snoc_three, hy.2]
  refine ⟨?_, fun y hy ↦ (hc h h' y hy).1, fun y hy y' hy' he ↦ ?_, fun y hy ↦
    ⟨_, (hc h' h y hy).1, (hc h' h y hy).2⟩⟩
  · rw [← punctured_union_hole hδ1]
    have hproj : ∀ {ι : Type} [Fintype ι] (i : ι) (s : Set (ι → ℝ)),
        IsPiecewiseAffineOn (fun x : ι → ℝ ↦ x i) s := fun i s ↦
      isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).toContinuousAffineMap s
    have hclamp : ∀ r c : ℝ,
        IsPiecewiseAffineOn (fun a : ℝ ↦ clampTo r (c * a)) univ := fun r c ↦
      (Ends.isPiecewiseAffineOn_const (-r) univ).max ((Ends.isPiecewiseAffineOn_const r univ).min
        (isPiecewiseAffineOn_const_mul c
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ)))
    have hid : IsPiecewiseAffineOn (fun a : ℝ ↦ a) univ :=
      isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ
    refine IsPiecewiseAffineOn.union (Knot.BoxChart.isClosed_punctured δ) ?_ ?_ ?_
    · exact (isClosed_le (f := fun y : Fin 4 → ℝ ↦ ‖fun i : Fin 3 ↦ y i.castSucc‖) (by fun_prop)
        continuous_const).inter (isClosed_eq (continuous_apply 3) continuous_const)
    · refine IsPiecewiseAffineOn.congr ?_ fun y hy ↦ boxShift_punctured hy
      refine ((isPiecewiseAffineOn_of_isAffineSelectionOn (s := univ)
        (Knot.BoxChart.continuous_ofBox δ) (Knot.BoxChart.isAffineSelectionOn_ofBox δ)).comp
          (isPiecewiseAffineOn_pi fun i ↦ hσ.comp ((hproj i univ).comp
            (isPiecewiseAffineOn_of_isAffineSelectionOn (Knot.BoxChart.continuous_toBox δ)
              (Knot.BoxChart.isAffineSelectionOn_toBox δ)) (mapsTo_univ _ _)) (mapsTo_univ _ _))
          (mapsTo_univ _ _))
    · refine IsPiecewiseAffineOn.congr ?_ fun y hy ↦ boxShift_hole hδ hδ1 h hy
      refine isPiecewiseAffineOn_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact (Ends.isPiecewiseAffineOn_const (-1) _).congr fun y _ ↦ Fin.snoc_last _ _
      · exact ((isPiecewiseAffineOn_sub hid (hclamp (4 - 2 * δ) (4 / δ / (1 + 4 / δ)))).comp
          (hσ.comp ((isPiecewiseAffineOn_add hid (hclamp (4 - 2 * δ) (4 / δ))).comp
            (hproj j.castSucc (hole δ)) (mapsTo_univ _ _)) (mapsTo_univ _ _))
          (mapsTo_univ _ _)).congr fun y _ ↦ by simp [shrink, stretch, first3]
  · rw [← (hc h h' y hy).2, he, (hc h h' y' hy').2]

end BoxShift

/-- The line bent at `a`, which carries `a` to `0` and keeps `-1` and `1`. -/
def tilt (a x : ℝ) : ℝ :=
  min (x - a) 0 / (1 + a) + max (x - a) 0 / (1 - a)

/-- The inverse of `HandleCalculus.tilt`. -/
def untilt (a y : ℝ) : ℝ :=
  a + min y 0 * (1 + a) + max y 0 * (1 - a)

/-- Tilting keeps the interval and its ends, and is undone by untilting. -/
theorem tilt_spec {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    untilt a (tilt a x) = x ∧ tilt a (untilt a x) = x ∧ (|x| ≤ 1 → |tilt a x| ≤ 1) ∧
      (|x| ≤ 1 → |untilt a x| ≤ 1) ∧ (|x| = 1 → |tilt a x| = 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have p1 : 0 < 1 + a := by linarith
  have p2 : 0 < 1 - a := by linarith
  refine ⟨?_, ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases le_total x a with h | h
    · have hneg : (x - a) / (1 + a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) p1.le
      rw [tilt, min_eq_left (by linarith), max_eq_right (by linarith), zero_div, add_zero,
        untilt, min_eq_left hneg, max_eq_right hneg]
      field_simp
      ring
    · have hpos : 0 ≤ (x - a) / (1 - a) := div_nonneg (by linarith) p2.le
      rw [tilt, min_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add,
        untilt, min_eq_right hpos, max_eq_left hpos]
      field_simp
      ring
  · rcases le_total x 0 with h | h
    · rw [untilt, min_eq_left h, max_eq_right h, zero_mul, add_zero, tilt,
        min_eq_left (by nlinarith), max_eq_right (by nlinarith), zero_div, add_zero,
        add_sub_cancel_left, mul_div_cancel_right₀ _ p1.ne']
    · rw [untilt, min_eq_right h, max_eq_left h, zero_mul, add_zero, tilt,
        min_eq_right (by nlinarith), max_eq_left (by nlinarith), zero_div, zero_add,
        add_sub_cancel_left, mul_div_cancel_right₀ _ p2.ne']
  · obtain ⟨x1, x2⟩ := abs_le.1 hx
    rcases le_total x a with h | h
    · rw [tilt, min_eq_left (by linarith), max_eq_right (by linarith), zero_div, add_zero, abs_le,
        le_div_iff₀ p1, div_le_iff₀ p1]
      constructor <;> linarith
    · rw [tilt, min_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add, abs_le,
        le_div_iff₀ p2, div_le_iff₀ p2]
      constructor <;> linarith
  · obtain ⟨x1, x2⟩ := abs_le.1 hx
    rcases le_total x 0 with h | h
    · rw [untilt, min_eq_left h, max_eq_right h, abs_le]
      constructor <;> nlinarith
    · rw [untilt, min_eq_right h, max_eq_left h, abs_le]
      constructor <;> nlinarith
  · rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · rw [tilt, min_eq_right (by linarith), max_eq_left (by linarith), zero_div, zero_add,
        div_self p2.ne', abs_one]
    · rw [tilt, min_eq_left (by linarith), max_eq_right (by linarith), zero_div, add_zero,
        show -1 - a = -(1 + a) by ring, neg_div, div_self p1.ne', abs_neg, abs_one]

/-- Near a point of the boundary of the cube is one with one coordinate at an end only. -/
theorem exists_mem_facet_interior {A : Set (Fin 4 → ℝ)} (hA : IsClosed A) {z : Fin 4 → ℝ}
    (hz : z ∈ sphere (0 : Fin 4 → ℝ) 1) (hzA : z ∉ A) :
    ∃ w : Fin 4 → ℝ, w ∉ A ∧ ∃ i, |w i| = 1 ∧ ∀ j ≠ i, |w j| < 1 := by
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ |z j|
  have hzi : |z i| = 1 := le_antisymm (by rw [← hz, ← Real.norm_eq_abs]; exact norm_le_pi_norm z i)
    (by rw [← hz]; exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi)
  let w : ℝ → Fin 4 → ℝ := fun ε j ↦ if j = i then z j else (1 - ε) * z j
  have hw : Filter.Tendsto w (nhdsWithin 0 (Ioi 0)) (nhds z) := by
    refine (Continuous.tendsto' ?_ 0 z ?_).mono_left nhdsWithin_le_nhds
    · refine continuous_pi fun j ↦ ?_
      by_cases hj : j = i <;> simp [w, hj] <;> fun_prop
    · ext j
      simp [w]
  obtain ⟨ε, hε, hε0, hε1⟩ := ((hw.eventually (hA.isOpen_compl.mem_nhds hzA)).and
    (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  refine ⟨w ε, hε, i, by simp [w, hzi], fun j hj ↦ ?_⟩
  have hzj : |z j| ≤ 1 := by rw [← hz, ← Real.norm_eq_abs]; exact norm_le_pi_norm z j
  rw [show w ε j = (1 - ε) * z j from if_neg hj, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (z j)]

/-- A closed part of the boundary of the cube which leaves out a point is carried into the open top
facet by a piecewise-affine bijection of the cube. -/
theorem exists_cube_move {A : Set (Fin 4 → ℝ)} (hA : IsCompact A) (hAs : A ⊆ sphere 0 1)
    {z : Fin 4 → ℝ} (hz : z ∈ sphere (0 : Fin 4 → ℝ) 1) (hzA : z ∉ A) :
    ∃ f : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPiecewiseAffineBijOn f (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo f (sphere 0 1) (sphere 0 1) ∧
      MapsTo f A {p | p 3 = 1 ∧ ∀ i, i ≠ 3 → |p i| < 1} := by
  classical
  obtain ⟨w, hwA, i, hwi, hwj⟩ := exists_mem_facet_interior hA.isClosed hz hzA
  -- the signed permutation and the bends
  let e : Equiv.Perm (Fin 4) := Equiv.swap i 3
  let g : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y j ↦
    if j = 3 then -w i * y i else tilt (w (e j)) (y (e j))
  let g' : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p j ↦
    if j = i then -w i * p 3 else untilt (w j) (p (e j))
  have he : ∀ j, e j = i ↔ j = 3 := fun j ↦
    e.injective.eq_iff' (Equiv.swap_apply_right i 3)
  have he' : ∀ j, e j = 3 ↔ j = i := fun j ↦
    e.injective.eq_iff' (Equiv.swap_apply_left i 3)
  have hee : ∀ j, e (e j) = j := Equiv.swap_apply_self i 3
  have hlt : ∀ j, j ≠ 3 → |w (e j)| < 1 := fun j hj ↦ hwj _ fun h ↦ hj ((he j).1 h)
  have hwsq : -w i * -w i = 1 := by
    rcases (abs_eq zero_le_one).1 hwi with h | h <;> rw [h] <;> norm_num
  have hg'g : ∀ y, g' (g y) = y := fun y ↦ funext fun j ↦ by
    by_cases hj : j = i
    · simp only [g', g, if_pos, ← mul_assoc, hwsq, one_mul, hj]
    · have h3 : e j ≠ 3 := fun h ↦ hj ((he' j).1 h)
      simp only [g', g, if_neg hj, if_neg h3, hee]
      exact (tilt_spec (hwj j hj) _).1
  have hgg' : ∀ p, g (g' p) = p := fun p ↦ funext fun j ↦ by
    by_cases hj : j = 3
    · simp only [g', g, if_pos, ← mul_assoc, hwsq, one_mul, hj]
    · have h3 : e j ≠ i := fun h ↦ hj ((he j).1 h)
      simp only [g', g, if_neg hj, if_neg h3, hee]
      exact (tilt_spec (hlt j hj) _).2.1
  have hball : ∀ y ∈ closedBall (0 : Fin 4 → ℝ) 1,
      g y ∈ closedBall (0 : Fin 4 → ℝ) 1 ∧ g' y ∈ closedBall (0 : Fin 4 → ℝ) 1 := fun y hy ↦ by
    have hy' : ∀ j, |y j| ≤ 1 := fun j ↦
      (norm_le_pi_norm y j).trans (mem_closedBall_zero_iff.1 hy)
    constructor <;> refine mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) <;> rw [Real.norm_eq_abs]
    · by_cases hj : j = 3
      · simp [g, hj, abs_mul, hwi, hy' i]
      · simp only [g, if_neg hj]
        exact (tilt_spec (hlt j hj) _).2.2.1 (hy' _)
    · by_cases hj : j = i
      · simp [g', hj, abs_mul, hwi, hy' 3]
      · simp only [g', if_neg hj]
        exact (tilt_spec (hwj j hj) _).2.2.2.1 (hy' _)
  have hgs : MapsTo g (sphere 0 1) (sphere 0 1) := fun y hy ↦ by
    have hyb := sphere_subset_closedBall hy
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hball y hyb).1) ?_)
    rw [mem_sphere_zero_iff_norm] at hy
    obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ |y j|
    have hyj : |y j| = 1 :=
      le_antisymm (by rw [← hy, ← Real.norm_eq_abs]; exact norm_le_pi_norm y j)
        (by rw [← hy]; exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hj)
    refine le_trans (ge_of_eq ?_) (norm_le_pi_norm (g y) (e j))
    rw [Real.norm_eq_abs]
    by_cases hji : e j = 3
    · obtain rfl := (he' j).1 hji
      simp [g, hji, abs_mul, hwi, hyj]
    · simp only [g, if_neg hji, hee]
      exact (tilt_spec (hwj j fun h ↦ hji ((he' j).2 h)) _).2.2.2.2 hyj
  have hgPA : IsPiecewiseAffineOn g (closedBall 0 1) := isPiecewiseAffineOn_pi fun j ↦ by
    have hp : ∀ k, IsPiecewiseAffineOn (fun y : Fin 4 → ℝ ↦ y k) (closedBall 0 1) := fun k ↦
      isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).toContinuousAffineMap _
    by_cases hj : j = 3
    · simp only [g, if_pos hj]
      exact isPiecewiseAffineOn_const_mul _ (hp i)
    · have hd := isPiecewiseAffineOn_sub (hp (e j))
        (Ends.isPiecewiseAffineOn_const (w (e j)) (closedBall 0 1))
      have h0 := Ends.isPiecewiseAffineOn_const (0 : ℝ) (closedBall (0 : Fin 4 → ℝ) 1)
      exact (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul (1 + w (e j))⁻¹ (hd.min h0))
        (isPiecewiseAffineOn_const_mul (1 - w (e j))⁻¹ (hd.max h0))).congr fun y _ ↦ by
          simp only [g, if_neg hj, tilt, inv_mul_eq_div]
  have hgbij : IsPiecewiseAffineBijOn g (closedBall 0 1) (closedBall 0 1) :=
    ⟨hgPA, fun y hy ↦ (hball y hy).1, fun y _ y' _ h ↦ by rw [← hg'g y, h, hg'g],
      fun p hp ↦ ⟨g' p, (hball p hp).2, hgg' p⟩⟩
  -- the moved set misses the centre of the bottom facet
  set A' := g '' A with hA'
  have hA'c : IsCompact A' :=
    hA.image_of_continuousOn (hgPA.1.mono (hAs.trans sphere_subset_closedBall))
  have hA's : A' ⊆ sphere 0 1 := (image_mono hAs).trans hgs.image_subset
  have hwe : g w = Fin.snoc (0 : Fin 3 → ℝ) (-1) := by
    refine funext fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.snoc_last]
      simp only [g, show Fin.last 3 = (3 : Fin 4) from rfl, if_pos]
      nlinarith [hwsq]
    · rw [Fin.snoc_castSucc]
      have h3 : k.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last k).ne
      simp [g, h3, tilt]
  have hnot : (Fin.snoc (0 : Fin 3 → ℝ) (-1) : Fin 4 → ℝ) ∉ A' := by
    rintro ⟨y, hy, hye⟩
    rw [← hwe] at hye
    exact hwA (by rwa [← hg'g w, ← hye, hg'g])
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (hA'c.isClosed.isOpen_compl.mem_nhds hnot)
  set δ₀ := min ε 1
  have hδ₀ : 0 < δ₀ := lt_min hε one_pos
  have hAp : ∀ y ∈ A', δ₀ ≤ ‖first3 y‖ ∨ y 3 = 1 := fun y hy ↦ by
    by_contra hcon
    push Not at hcon
    have hy3 : y 3 = -1 := by
      have h := mem_sphere_zero_iff_norm.1 (hA's hy)
      rw [Knot.BoxChart.norm_eq_max] at h
      rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at h
      · linarith [hcon.1, min_le_right ε 1]
      · exact ((abs_eq zero_le_one).1 h).resolve_left hcon.2
    refine hεA (mem_ball_iff_norm.2 ?_) hy
    rw [Knot.BoxChart.norm_eq_max]
    have e1 : first3 (y - Fin.snoc (0 : Fin 3 → ℝ) (-1)) = first3 y := by
      ext k
      simp [first3]
    rw [e1, Pi.sub_apply, Knot.BoxChart.snoc_three, hy3, sub_self, abs_zero,
      max_eq_left (norm_nonneg _)]
    exact hcon.1.trans_le (min_le_left _ _)
  set δ := δ₀ / 2 with hδ'
  have hδ : 0 < δ := half_pos hδ₀
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ1 : δ ≤ 1 := by linarith
  have hmemp : ∀ y ∈ A', y ∈ punctured δ := fun y hy ↦
    ⟨mem_sphere_zero_iff_norm.1 (hA's hy), (hAp y hy).imp_left fun h ↦ by linarith⟩
  have hinner : ∀ y ∈ A', ‖toBox δ y‖ < 4 - δ := fun y hy ↦ by
    obtain ⟨-, hn, -, -⟩ := Knot.BoxChart.toBox_spec hδ hδ1 (hmemp y hy)
    refine hn.lt_of_ne fun heq ↦ ?_
    have h := Knot.BoxChart.ofBox_outer hδ (X := toBox δ y) (by linarith) hn
    rw [Knot.BoxChart.ofBox_toBox hδ hδ1 (hmemp y hy), heq, sub_sub_cancel] at h
    rcases hAp y hy with h' | h' <;> linarith [h.1, h.2]
  obtain ⟨r, hr1, hrR, hrA⟩ : ∃ r, 1 ≤ r ∧ r < 4 - δ ∧ ∀ y ∈ A', ‖toBox δ y‖ ≤ r := by
    rcases A'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, le_rfl, by linarith, by simp [he]⟩
    · obtain ⟨y₀, hy₀, hmax⟩ := hA'c.exists_isMaxOn hne
        (Knot.BoxChart.continuous_toBox δ).norm.continuousOn
      exact ⟨max 1 ‖toBox δ y₀‖, le_max_left _ _, max_lt (by linarith) (hinner y₀ hy₀),
        fun y hy ↦ (hmax hy).trans (le_max_right _ _)⟩
  -- the shift
  have hr0 : 0 < r := by linarith
  set k := (2 * r)⁻¹ with hk'
  set m := (4 - δ - 1 / 2) / (4 - δ - r) with hm'
  have hk : 0 < k := by positivity
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hkr : k * r = 1 / 2 := by rw [hk']; field_simp
  have hfix : bentLine k m r (4 - δ) = 4 - δ := by
    rw [bentLine, Knot.BoxChart.clampTo_of_le hr0.le hrR.le, hkr, hm',
      div_mul_cancel₀ _ (by linarith : 4 - δ - r ≠ 0)]
    ring
  have hb : IsBend (4 - δ) (bentLine k m r) (bentLine k⁻¹ m⁻¹ (k * r)) :=
    ⟨monotone_bentLine hk.le hm.le r, bentLine_neg hr0.le, hfix,
      bentLine_bentLine hk hm hr0.le⟩
  have hb' : IsBend (4 - δ) (bentLine k⁻¹ m⁻¹ (k * r)) (bentLine k m r) :=
    ⟨monotone_bentLine (inv_nonneg.2 hk.le) (inv_nonneg.2 hm.le) _,
      bentLine_neg (mul_nonneg hk.le hr0.le),
      by conv_lhs => rw [← hfix, bentLine_bentLine hk hm hr0.le],
      fun a ↦ by
        have := bentLine_bentLine (inv_pos.2 hk) (inv_pos.2 hm) (mul_nonneg hk.le hr0.le) a
        rwa [inv_inv, inv_inv, inv_mul_cancel_left₀ hk.ne'] at this⟩
  have hσ : IsPiecewiseAffineOn (bentLine k m r) univ := by
    have hid := isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ
    have hcl := (Ends.isPiecewiseAffineOn_const (-r) (univ : Set ℝ)).max
      ((Ends.isPiecewiseAffineOn_const r univ).min hid)
    exact (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul k hcl)
      (isPiecewiseAffineOn_const_mul m (isPiecewiseAffineOn_sub hid hcl))).congr
        fun a _ ↦ rfl
  have hG := isPiecewiseAffineBijOn_boxShift hδ hδ1 hb hb' hσ
  -- the cone on it
  obtain ⟨q, hq⟩ := exists_bijOn_sphereModel 3
  obtain ⟨T, hT, hTs⟩ := GluingSpines.isCompactPolyhedron_image
    ⟨_, finite_properFaceComplex, rfl⟩ hq.isPiecewiseAffineOn
  rw [hq.bijOn.image_eq] at hTs
  have hrad : IsRadialBase (0 : Fin 4 → ℝ) (sphere (0 : Fin 4 → ℝ) 1) :=
    isRadialBase_of_subset_sphere subset_rfl
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver hT (v := (0 : Fin 4 → ℝ)) (hTs.symm ▸ hrad) hrad
    (show IsPiecewiseAffineBijOn (boxShift δ (bentLine k m r)) T.space (sphere 0 1) by
      rw [hTs]; exact hG)
  have hcone : coneOver (0 : Fin 4 → ℝ) (sphere 0 1) = closedBall 0 1 := by
    have := coneOver_inter_sphere (R := (univ : Set (Fin 4 → ℝ))) (fun _ _ _ _ ↦ trivial)
      ⟨fun _ ↦ 1, mem_univ _, by simp⟩
    simpa using this
  rw [hTs, hcone] at hΦ
  have hΦs : ∀ y ∈ sphere (0 : Fin 4 → ℝ) 1, Φ y = boxShift δ (bentLine k m r) y := fun y hy ↦ by
    simpa using hval y (hTs.symm ▸ hy) 1 (by simp)
  refine ⟨Φ ∘ g, hΦ.comp hgbij, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · show Φ (g y) ∈ _
    exact hΦs _ (hgs hy) ▸ hG.bijOn.mapsTo (hgs hy)
  · have hy' : g y ∈ A' := mem_image_of_mem g hy
    show Φ (g y) ∈ _
    rw [hΦs _ (hA's hy'), boxShift_punctured (hmemp _ hy')]
    set X := fun j ↦ bentLine k m r (toBox δ (g y) j)
    have hX : ‖X‖ ≤ 1 / 2 := by
      rw [Knot.BoxChart.norm_map_of_monotone hb.monotone hb.odd]
      refine (hb.monotone (hrA _ hy')).trans_eq ?_
      rw [bentLine, Knot.BoxChart.clampTo_of_le hr0.le le_rfl, sub_self, mul_zero, add_zero, hkr]
    have hl : level X = 0 := by
      rw [level, max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [ofBox, Knot.BoxChart.snoc_three, max_eq_left (by linarith), min_eq_right (by norm_num),
        sub_zero]
    · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, j = l.castSucc :=
        ⟨j.castPred hj, (Fin.castSucc_castPred j hj).symm⟩
      rw [ofBox, Fin.snoc_castSucc, hl, Knot.BoxChart.shrink_zero]
      calc |X l| ≤ ‖X‖ := norm_le_pi_norm X l
        _ < 1 := by linarith

end HandleCalculus
