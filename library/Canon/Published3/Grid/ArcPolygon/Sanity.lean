import Canon.Lemmas.Grid.StandardCurve
import Canon.Published3.Grid.ArcPolygon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.Separation.Connected

/-!
# Tests for arc presentations

The arcs of a grid diagram are an arc presentation. Its vertices and its pages with an arc are those
of the columns and of the rows, and the arc in the page of a row joins the columns of the `O` and of
the `X` of this row, so the arc presentation gives the diagram back. For the grid diagram with two
columns it is a great circle.

The binding circle itself is no arc presentation, and neither is a circle that touches it in one
point.
-/

namespace Published3.ArcPolygonTest

open Published3.Grid Set

open scoped Real Topology

variable {n : ℕ} (G : Grid.Diagram n) (φ θ : Fin n ↪o Ico (0 : ℝ) (2 * π)) (i : Fin n)

/-- A function that vanishes at every jump of a step function of modulus one has a continuous
product with it. -/
theorem continuous_mul_floor {g : ℝ → ℝ} {s : ℝ} (hg : Continuous g) (h0 : ∀ k : ℤ, g (k - s) = 0)
    {u : ℤ → ℂ} (hu : ∀ k, ‖u k‖ = 1) : Continuous fun x => g x * u ⌊x + s⌋ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : (⌊x + s⌋ : ℝ) = x + s
  · have h : g x = 0 := by rw [← add_sub_cancel_right x s, ← hx, h0]
    rw [ContinuousAt, h, Complex.ofReal_zero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    simpa [h, hu] using hg.norm.tendsto x
  · have h : ∀ᶠ y in 𝓝 x, ⌊y + s⌋ = ⌊x + s⌋ := by
      have h := (continuous_id.add continuous_const : Continuous fun y : ℝ => y + s).continuousAt
        (Ico_mem_nhds ((Int.floor_le (x + s)).lt_of_ne hx) (Int.lt_floor_add_one _))
      exact Filter.eventually_of_mem h fun y hy => Int.floor_eq_on_Ico _ _ hy
    exact ((Complex.continuous_ofReal.comp hg).mul continuous_const).continuousAt.congr
      (h.mono fun y hy => congrArg (fun k => (g y : ℂ) * u k) hy.symm)

/-- The path through the component of the column `i`: at the time `k` it passes through the vertex
of the column after `k` steps, and afterwards through the page of the row of the `O` of this
column. -/
noncomputable def path (x : ℝ) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[|Real.cos (π * x)| * Circle.exp (φ ((G.next ^ ⌊x + 2⁻¹⌋) i)),
      |Real.sin (π * x)| * Circle.exp (θ (G.O ((G.next ^ ⌊x⌋) i)))], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]⟩

theorem continuous_path : Continuous (path G φ θ i) := by
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.mpr
    ⟨?_, ?_⟩))).subtype_mk _
  · refine continuous_mul_floor (g := fun x => |Real.cos (π * x)|) (by fun_prop) (fun k => ?_)
      (u := fun k => Circle.exp (φ ((G.next ^ k) i))) fun k => Circle.norm_coe _
    rw [show π * (k - 2⁻¹) = k * π - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_int_mul_pi,
      abs_zero]
  · have h := continuous_mul_floor (g := fun x => |Real.sin (π * x)|) (s := 0) (by fun_prop)
      (fun k => by rw [sub_zero, mul_comm, Real.sin_int_mul_pi, abs_zero])
      (u := fun k => Circle.exp (θ (G.O ((G.next ^ k) i)))) fun k => Circle.norm_coe _
    simp only [add_zero] at h
    exact h

theorem path_zpow (q : ℤ) (x : ℝ) : path G φ θ ((G.next ^ q) i) x = path G φ θ i (x + q) := by
  have h (m : ℤ) : (G.next ^ m) ((G.next ^ q) i) = (G.next ^ (m + q)) i := by
    rw [zpow_add, Equiv.Perm.mul_apply]
  have h1 : |Real.cos (π * (x + q))| = |Real.cos (π * x)| := by
    rw [mul_add, mul_comm π (q : ℝ), Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have h2 : |Real.sin (π * (x + q))| = |Real.sin (π * x)| := by
    rw [mul_add, mul_comm π (q : ℝ), Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  simp only [path, h, h1, h2, add_right_comm x (q : ℝ), Int.floor_add_intCast]

theorem abs_mul_circle_eq {a b : ℝ} {u v : Circle} (h : ((|a| : ℝ) : ℂ) * u = (|b| : ℝ) * v) :
    |a| = |b| ∧ (a ≠ 0 → u = v) := by
  have h' : |a| = |b| := by simpa [Circle.norm_coe] using congrArg norm h
  refine ⟨h', fun ha => Circle.ext (mul_left_cancel₀ ?_ (h.trans (by rw [h'])))⟩
  exact Complex.ofReal_ne_zero.2 (abs_ne_zero.2 ha)

theorem exp_angle_injective : Function.Injective fun c => Circle.exp (φ c) := fun c d h =>
  φ.injective (Subtype.ext (Circle.exp_injOn_Ico (by simp) (φ c).2 (φ d).2 h))

theorem floor_add_half (x : ℝ) : ⌊x + 2⁻¹⌋ = ⌊x⌋ ∨ ⌊x + 2⁻¹⌋ = ⌊x⌋ + 1 := by
  have h1 : ⌊x⌋ ≤ ⌊x + 2⁻¹⌋ := Int.floor_mono (by linarith)
  have h2 : ⌊x + 2⁻¹⌋ ≤ ⌊x + 1⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_one] at h2
  omega

/-- The path passes through different points in a period. -/
theorem path_eq {i j : Fin n} {x y : ℝ} (h : path G φ θ i x = path G φ θ j y) :
    (G.next ^ ⌊x⌋) i = (G.next ^ ⌊y⌋) j ∧ Int.fract x = Int.fract y := by
  obtain ⟨h0, hc⟩ := abs_mul_circle_eq (congrArg (fun p => p.1 0) h)
  obtain ⟨-, hs⟩ := abs_mul_circle_eq (congrArg (fun p => p.1 1) h)
  replace hc (h : Real.cos (π * x) ≠ 0) := exp_angle_injective φ (hc h)
  replace hs (h : Real.sin (π * x) ≠ 0) := G.O.injective (exp_angle_injective θ (hs h))
  have key : ∃ k : ℤ, y = x + k := by
    have h1 : Real.cos (2 * (π * x)) = Real.cos (2 * (π * y)) := by
      rw [Real.cos_two_mul, Real.cos_two_mul, (sq_eq_sq_iff_abs_eq_abs _ _).2 h0]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h1
    · exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
    · have hy : y = k - x := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      by_contra hne
      have h2 (m : ℤ) (hm : 2 * x = m) : False := hne ⟨k - m, by push_cast; linarith⟩
      have h3 : 2 * Real.sin (π * x) * Real.cos (π * x) ≠ 0 := by
        rw [← Real.sin_two_mul, ne_eq, Real.sin_eq_zero_iff]
        rintro ⟨m, hm⟩
        exact h2 m (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
      have f1 : ⌊y⌋ = k - ⌊x⌋ - 1 := by
        have h := (Int.floor_le x).lt_of_ne fun h => h2 (2 * ⌊x⌋) (by push_cast; linarith)
        exact Int.floor_eq_iff.2 ⟨by push_cast; linarith [Int.lt_floor_add_one x],
          by push_cast; linarith⟩
      have f2 : ⌊y + 2⁻¹⌋ = k - ⌊x + 2⁻¹⌋ := by
        have h := (Int.floor_le (x + 2⁻¹)).lt_of_ne fun h =>
          h2 (2 * ⌊x + 2⁻¹⌋ - 1) (by push_cast; linarith)
        exact Int.floor_eq_iff.2 ⟨by push_cast; linarith [Int.lt_floor_add_one (x + 2⁻¹)],
          by push_cast; linarith⟩
      have hs := hs (right_ne_zero_of_mul (left_ne_zero_of_mul h3))
      have hc := hc (right_ne_zero_of_mul h3)
      rcases floor_add_half x with h | h
      · rw [f2, h, hs, show k - ⌊x⌋ = ⌊y⌋ + 1 by omega] at hc
        exact G.zpow_add_one_ne _ _ hc.symm
      · rw [f2, h, show k - (⌊x⌋ + 1) = ⌊y⌋ by omega, ← hs] at hc
        exact G.zpow_add_one_ne _ _ hc
  obtain ⟨k, rfl⟩ := key
  refine ⟨?_, by simp⟩
  by_cases hx : Real.sin (π * x) = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hx
    obtain rfl : (m : ℝ) = x := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have h := hc fun h => by simpa [hx, h] using Real.sin_sq_add_cos_sq (π * m)
    have h2 : ⌊(2⁻¹ : ℝ)⌋ = 0 := by norm_num
    rw [add_right_comm, Int.floor_add_intCast, Int.floor_intCast_add, h2, add_zero] at h
    rwa [Int.floor_add_intCast, Int.floor_intCast]
  · exact hs hx

theorem exists_cos_sin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ x ∈ Icc (0 : ℝ) (2⁻¹), Real.cos (π * x) = a ∧ Real.sin (π * x) = b := by
  have hb1 : b ≤ 1 := by nlinarith
  have hx : π * (Real.arcsin b / π) = Real.arcsin b := mul_div_cancel₀ _ Real.pi_ne_zero
  refine ⟨Real.arcsin b / π, ⟨div_nonneg (Real.arcsin_nonneg.2 hb) Real.pi_pos.le, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two b]
  · rw [hx, Real.cos_arcsin, ← h, add_sub_cancel_right, Real.sqrt_sq ha]
  · rw [hx, Real.sin_arcsin (by linarith) hb1]

/-- The paths run through the arcs. -/
theorem mem_arcPresentation {p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} :
    p ∈ arcPresentation G φ θ ↔ ∃ i x, path G φ θ i x = p := by
  constructor
  · rintro ⟨c, r, hr, ⟨a, ha, h0⟩, b, hb, h1⟩
    have h : a ^ 2 + b ^ 2 = 1 := by
      have := p.2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one,
        h0, h1] at this
      simpa [mul_pow, Circle.norm_coe] using this
    obtain ⟨x, hx, rfl, rfl⟩ := exists_cos_sin ha hb h
    rcases hr with rfl | rfl
    · refine ⟨c, x, Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨.trans ?_ h0.symm,
        .trans ?_ h1.symm⟩))⟩
      · rcases hx.2.eq_or_lt with rfl | hx2
        · simp [path, ← div_eq_mul_inv]
        · have h : ⌊x + 2⁻¹⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith⟩
          simp [path, h, abs_of_nonneg ha]
      · have h : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx.1, by linarith [hx.2]⟩
        simp [path, h, abs_of_nonneg hb]
    · refine ⟨c, -x, Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨.trans ?_ h0.symm,
        .trans ?_ h1.symm⟩))⟩
      · have h : ⌊-x + 2⁻¹⌋ = 0 :=
          Int.floor_eq_zero_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simp [path, h, abs_of_nonneg ha]
      · rcases hx.1.eq_or_lt with rfl | hx1
        · simp [path]
        · have h : ⌊-x⌋ = -1 :=
            Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.2], by push_cast; linarith⟩
          have h2 : G.O ((G.next ^ (-1 : ℤ)) c) = G.X c := (G.X_zpow 0 c).symm
          simp [path, h, h2, abs_of_nonneg hb, -zpow_neg]
  · rintro ⟨i, x, rfl⟩
    refine ⟨(G.next ^ ⌊x + 2⁻¹⌋) i, G.O ((G.next ^ ⌊x⌋) i), ?_, ⟨_, abs_nonneg _, rfl⟩, _,
      abs_nonneg _, rfl⟩
    rcases floor_add_half x with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, G.X_zpow, add_sub_cancel_right])

/-- Finitely many closed paths without common points form a link. -/
theorem exists_link {X : Type*} [TopologicalSpace X] {k : ℕ} {f : Fin k → ℝ → X}
    (hf : ∀ j, Continuous (f j)) (hper : ∀ j, Function.Periodic (f j) (2 * π))
    (hinj : ∀ i j s t, f i s = f j t → i = j ∧ ∃ z : ℤ, s - t = z * (2 * π)) :
    ∃ γ : C(Fin k × Circle, X), Function.Injective γ ∧ range γ = ⋃ j, range (f j) := by
  have hg (j : Fin k) (s : ℝ) : (hper j).lift (AddCircle.homeomorphCircle'.symm (Circle.exp s)) =
      f j s := by
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨⟨fun p => (hper p.1).lift (AddCircle.homeomorphCircle'.symm p.2),
    continuous_prod_of_discrete_left.mpr fun j => ?_⟩, ?_, ?_⟩
  · exact (continuous_coinduced_dom.mpr (hf j) : Continuous (hper j).lift).comp
      AddCircle.homeomorphCircle'.symm.continuous
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨rfl, z, hz⟩ := hinj i j s t ((hg i s).symm.trans (h.trans (hg j t)))
    exact Prod.ext rfl (Circle.exp_eq_exp.mpr ⟨z, by linarith⟩)
  · ext p
    simp only [mem_range, mem_iUnion, Prod.exists, ContinuousMap.coe_mk]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      exact ⟨s, (hg j s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨Circle.exp s, hg j s⟩

theorem isLink : ∃ (k : ℕ) (γ : C(Fin k × Circle, Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
    Function.Injective γ ∧ range γ = arcPresentation G φ θ := by
  obtain ⟨start, hstart⟩ := G.exists_start
  let m (j : Fin (Fintype.card G.Component)) : ℕ := Function.minimalPeriod G.next (start j)
  have hm (j) : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Grid.Diagram.minimalPeriod_pos _ _).ne'
  obtain ⟨γ, hγ, h⟩ := exists_link (f := fun j s => path G φ θ (start j) (s * m j / (2 * π)))
    (fun j => (continuous_path G φ θ _).comp (by fun_prop))
    (fun j s => by
      have h := path_zpow G φ θ (start j) (m j) (s * m j / (2 * π))
      rw [zpow_natCast, Equiv.Perm.coe_pow, Function.iterate_minimalPeriod, Int.cast_natCast] at h
      refine .trans (congrArg _ ?_) h.symm
      field_simp)
    (fun j j' s t h => by
      obtain ⟨h1, h2⟩ := path_eq G φ θ h
      obtain rfl : j = j' := hstart.1 (by
        rw [Function.comp_apply, ← G.comp_zpow, h1, G.comp_zpow, Function.comp_apply])
      obtain ⟨z, hz⟩ := (Grid.Diagram.zpow_apply_eq_iff _ _ _ _).1 h1
      refine ⟨rfl, z, ?_⟩
      have h3 : (⌊s * m j / (2 * π)⌋ : ℝ) - ⌊t * m j / (2 * π)⌋ = m j * z := by exact_mod_cast hz
      have h4 : s * m j / (2 * π) - t * m j / (2 * π) = m j * z := by
        linarith [Int.floor_add_fract (s * m j / (2 * π)), Int.floor_add_fract (t * m j / (2 * π))]
      have := hm j
      field_simp at h4
      linarith)
  refine ⟨_, γ, hγ, h.trans ?_⟩
  ext p
  simp only [mem_iUnion, mem_range, mem_arcPresentation]
  constructor
  · rintro ⟨j, s, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨i, x, rfl⟩
    obtain ⟨j, hj⟩ := hstart.2 (G.comp i)
    obtain ⟨q, rfl⟩ := G.comp_eq_comp_iff.1 hj
    refine ⟨j, (x + q) * (2 * π) / m j, ?_⟩
    rw [path_zpow]
    congr 1
    have := hm j
    field_simp

/-- The points of the binding circle. -/
noncomputable def bindingPoint (u : Circle) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[u, 0], by simp [EuclideanSpace.norm_eq, Circle.norm_coe]⟩

/-- Value: the vertices belong to the columns. -/
theorem inter_bindingCircle : arcPresentation G φ θ ∩ bindingCircle =
    range fun c => bindingPoint (Circle.exp (φ c)) := by
  ext p
  constructor
  · rintro ⟨⟨c, r, -, ⟨a, ha, h0⟩, -⟩, h1⟩
    refine ⟨c, Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨.trans ?_ h0.symm, h1.symm⟩))⟩
    have h1 : p.1 1 = 0 := h1
    have h := p.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one,
      h0, h1] at h
    have h : a ^ 2 = 1 := by simpa [mul_pow, Circle.norm_coe] using h
    obtain rfl : a = 1 := by nlinarith
    simp [bindingPoint]
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c, G.O c, .inl rfl, ⟨1, zero_le_one, by simp [bindingPoint]⟩, 0, le_rfl,
      by simp [bindingPoint]⟩, rfl⟩

theorem path_mem_page {x : ℝ} {η : Circle} : path G φ θ i x ∈ page η ↔
    Real.sin (π * x) ≠ 0 ∧ Circle.exp (θ (G.O ((G.next ^ ⌊x⌋) i))) = η := by
  constructor
  · rintro ⟨r, hr, h⟩
    rw [← abs_of_pos hr] at h
    obtain ⟨h1, h2⟩ := abs_mul_circle_eq h
    have h3 := abs_ne_zero.1 (h1.trans_ne (abs_pos.2 hr.ne').ne')
    exact ⟨h3, h2 h3⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, abs_pos.2 h, rfl⟩

/-- Value: the arc in the page of the row `r` joins the vertices of the columns of its `O` and of
its `X`. -/
theorem exists_arc (r : Fin n) :
    ∃ α : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1), Function.Injective α ∧
      α '' Ioo 0 1 = arcPresentation G φ θ ∩ page (Circle.exp (θ r)) ∧
      α 0 = bindingPoint (Circle.exp (φ (G.O.symm r))) ∧
      α 1 = bindingPoint (Circle.exp (φ (G.X.symm r))) := by
  have hfloor (s : unitInterval) : ⌊(s : ℝ)⌋ = 0 ∨ ⌊(s : ℝ)⌋ = 1 := by
    have h0 := Int.floor_nonneg.2 s.2.1
    have h1 := Int.floor_mono s.2.2
    rw [Int.floor_one] at h1
    omega
  refine ⟨⟨fun s => path G φ θ (G.O.symm r) s,
    (continuous_path G φ θ _).comp continuous_subtype_val⟩, fun s t h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := path_eq G φ θ h
    refine Subtype.ext ?_
    rw [← Int.floor_add_fract (s : ℝ), ← Int.floor_add_fract (t : ℝ), h2]
    rcases hfloor s with hs | hs <;> rcases hfloor t with ht | ht
    · rw [hs, ht]
    · rw [hs, ht] at h1
      exact (G.zpow_add_one_ne 0 _ h1.symm).elim
    · rw [hs, ht] at h1
      exact (G.zpow_add_one_ne 0 _ h1).elim
    · rw [hs, ht]
  · ext p
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hs0 : 0 < (s : ℝ) := hs0
      have hs1 : (s : ℝ) < 1 := hs1
      refine ⟨(mem_arcPresentation G φ θ).2 ⟨_, _, rfl⟩, (path_mem_page G φ θ _).2 ⟨?_, ?_⟩⟩
      · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
          (mul_lt_of_lt_one_right Real.pi_pos hs1)).ne'
      · simp [Int.floor_eq_zero_iff.2 ⟨hs0.le, hs1⟩]
    · rintro ⟨h, hp⟩
      obtain ⟨i, x, rfl⟩ := (mem_arcPresentation G φ θ).1 h
      obtain ⟨h1, h2⟩ := (path_mem_page G φ θ _).1 hp
      obtain rfl := exp_angle_injective θ h2
      refine ⟨⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        ⟨(Int.fract_nonneg x).lt_of_ne fun h => h1 ?_, Int.fract_lt_one x⟩, ?_⟩
      · rw [← Int.floor_add_fract x, ← h, add_zero, mul_comm, Real.sin_int_mul_pi]
      · rw [Equiv.symm_apply_apply]
        exact (path_zpow G φ θ i _ _).trans (by rw [Int.fract_add_floor])
  · have h : ⌊(2⁻¹ : ℝ)⌋ = 0 := by norm_num
    simp [path, bindingPoint, h]
  · have h : ⌊1 + (2⁻¹ : ℝ)⌋ = 1 := by norm_num
    simp [path, bindingPoint, h, Grid.Diagram.next]

/-- **A grid diagram gives an arc presentation.** -/
theorem isArcPresentation : IsArcPresentation (arcPresentation G φ θ) where
  isLink := isLink G φ θ
  finite_vertices := by
    rw [inter_bindingCircle]
    exact finite_range _
  isArc η := by
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨p, h, hp⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨i, x, rfl⟩ := (mem_arcPresentation G φ θ).1 h
    obtain ⟨-, rfl⟩ := (path_mem_page G φ θ _).1 hp
    obtain ⟨α, h1, h2, h3, h4⟩ := exists_arc G φ θ (G.O ((G.next ^ ⌊x⌋) i))
    rw [inter_bindingCircle]
    exact ⟨α, h1, ⟨_, h3.symm⟩, ⟨_, h4.symm⟩, h2⟩

/-- Value: the pages with an arc belong to the rows. -/
theorem nonempty_inter_page {η : Circle} :
    (arcPresentation G φ θ ∩ page η).Nonempty ↔ ∃ r, Circle.exp (θ r) = η := by
  constructor
  · rintro ⟨p, h, hp⟩
    obtain ⟨i, x, rfl⟩ := (mem_arcPresentation G φ θ).1 h
    exact ⟨_, ((path_mem_page G φ θ _).1 hp).2⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨α, -, h, -⟩ := exists_arc G φ θ r
    rw [← h]
    exact (nonempty_Ioo.2 zero_lt_one).image α

/-- Property: there are as many vertices as columns. -/
theorem ncard_vertices : (arcPresentation G φ θ ∩ bindingCircle).ncard = n := by
  rw [inter_bindingCircle, ← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  exact fun c d h => exp_angle_injective φ (Circle.ext (congrArg (fun p => p.1 0) h))

/-- The angles of the vertices of a regular polygon. -/
noncomputable def regular (n : ℕ) : Fin n ↪o Ico (0 : ℝ) (2 * π) :=
  OrderEmbedding.ofStrictMono (fun c => ⟨2 * π * c / n, by positivity, by
    have hc : (c : ℝ) < n := Nat.cast_lt.2 c.2
    have hn : (0 : ℝ) < n := (Nat.cast_nonneg _).trans_lt hc
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hc Real.two_pi_pos⟩) fun c d h => Subtype.mk_lt_mk.2 (by
    have hd : (0 : ℝ) < n := (Nat.cast_nonneg _).trans_lt (Nat.cast_lt.2 d.2)
    have h : (c : ℝ) < d := Nat.cast_lt.2 h
    gcongr)

/-- Value: the grid diagram with two columns, whose link is the unknot, gives the great circle of
the points with real coordinates. -/
theorem arcPresentation_two :
    arcPresentation ⟨1, Equiv.swap 0 1, by decide⟩ (regular 2) (regular 2) =
      {p | (p.1 0).im = 0 ∧ (p.1 1).im = 0} := by
  have key (z : ℂ) : (∃ c, ∃ a : ℝ, 0 ≤ a ∧ z = a * Circle.exp (regular 2 c)) ↔ z.im = 0 := by
    have h0 : Circle.exp (regular 2 0) = 1 := by simp [regular]
    have h1 : (Circle.exp (regular 2 1) : ℂ) = -1 := by simp [regular]
    constructor
    · rintro ⟨c, a, -, rfl⟩
      fin_cases c
      · simp [h0]
      · simp [h1]
    · intro hz
      rcases le_total 0 z.re with h | h
      · exact ⟨0, z.re, h, by simp [h0, Complex.ext_iff, hz]⟩
      · exact ⟨1, -z.re, neg_nonneg.2 h, by simp [h1, Complex.ext_iff, hz]⟩
  have hG (c r : Fin 2) : r = (1 : Equiv.Perm (Fin 2)) c ∨ r = Equiv.swap 0 1 c := by
    revert c r
    decide
  ext p
  simp only [arcPresentation, mem_ofPred_eq, hG, true_and, ← key]
  exact ⟨fun ⟨c, r, h, h'⟩ => ⟨⟨c, h⟩, r, h'⟩, fun ⟨⟨c, h⟩, r, h'⟩ => ⟨c, r, h, h'⟩⟩

/-- Value: the page in the direction `u` contains the point `(0, u)`, its centre. -/
theorem mem_page (u : Circle)
    (h : !₂[0, (u : ℂ)] ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ⟨!₂[0, (u : ℂ)], h⟩ ∈ page u :=
  ⟨1, one_pos, by simp⟩

theorem nontrivial_circle : Nontrivial Circle := ⟨1, -1, by norm_num [Circle.ext_iff]⟩

/-- Non-example: the binding circle has infinitely many points in common with itself. -/
theorem not_isArcPresentation_bindingCircle : ¬ IsArcPresentation bindingCircle := fun h => by
  have := nontrivial_circle
  have : Infinite Circle := PreconnectedSpace.infinite
  refine infinite_of_injective_forall_mem (s := bindingCircle ∩ bindingCircle) (f := bindingPoint)
    (fun s t hst => ?_) (fun t => ?_) h.finite_vertices
  · exact Circle.ext (by simpa [bindingPoint] using hst)
  · simp [bindingCircle, bindingPoint]

/-- Non-example: a single point is no link. -/
theorem not_isArcPresentation_singleton (p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ¬ IsArcPresentation {p} := fun h => by
  obtain ⟨n, γ, hγ, h⟩ := h.isLink
  obtain ⟨⟨j, u⟩, -⟩ : p ∈ range γ := h ▸ mem_singleton p
  have := nontrivial_circle
  obtain ⟨v, hv⟩ := exists_ne u
  have key (w : Fin n × Circle) : γ w = p := by
    have : γ w ∈ range γ := mem_range_self w
    rwa [h] at this
  exact hv (congrArg Prod.snd (hγ ((key (j, v)).trans (key (j, u)).symm)))

/-- The circle of the points `((1 + u) / 2, |1 - u| / 2)`, where `|u| = 1`. -/
noncomputable def loop (u : Circle) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[(1 + u) / 2, (‖(1 - u : ℂ)‖ / 2 : ℝ)], by
    have h := parallelogram_law_with_norm ℝ (1 : ℂ) u
    have hu := Circle.norm_coe u
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
    simp [hu] at h ⊢
    linarith⟩

theorem loop_mem_bindingCircle {u : Circle} : loop u ∈ bindingCircle ↔ u = 1 := by
  simp [bindingCircle, loop, sub_eq_zero, Circle.ext_iff, eq_comm (a := (1 : ℂ))]

/-- Non-example: a circle that touches the binding circle in one point and has all its other points
in one page. -/
theorem not_isArcPresentation_loop : ¬ IsArcPresentation (range loop) := fun h => by
  obtain h | ⟨α, hα, ⟨⟨u, hu⟩, h0⟩, ⟨⟨v, hv⟩, h1⟩, -⟩ := h.isArc 1
  · exact eq_empty_iff_forall_notMem.mp h (loop (-1)) ⟨mem_range_self _, 1, one_pos, by
      norm_num [loop]⟩
  · rw [← hu, loop_mem_bindingCircle] at h0
    rw [← hv, loop_mem_bindingCircle] at h1
    exact zero_ne_one (hα (hu.symm.trans (by rw [h0, ← h1, hv])))

end Published3.ArcPolygonTest
