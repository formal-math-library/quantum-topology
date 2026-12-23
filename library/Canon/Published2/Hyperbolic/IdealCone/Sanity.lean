/-
Tests for `Canon.Published2.Hyperbolic.IdealCone`: infinite cones over ideal polygons.
-/
import Canon.Hyperbolic.BorromeanStructure
import Canon.Lemmas.Checks.Lobachevsky.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Links2.Hyperbolic.Hull
import Canon.Published2.Hyperbolic.Hull.Sanity
import Canon.Published2.Hyperbolic.IdealCone

/-!
# Tests for infinite cones over ideal polygons

* The cone stands on the unit hemisphere, over a polygon inscribed in the unit circle
  (`mem_idealCone_iff`), and the dihedral angle at the `k`-th side is `αₖ` (`arg_shapeParameter`).
* For three angles it is the ideal tetrahedron with these dihedral angles.
* For four right angles it is one half of the regular ideal octahedron.
-/

namespace Published2.Hyperbolic.IdealConeSanity

open _root_.Hyperbolic MeasureTheory
open scoped MatrixGroups OnePoint Pointwise Real

variable {n : ℕ} (α : Fin n → ℝ)

/-- The vertices of the base. -/
noncomputable def vertex (k : Fin n) : ℂ :=
  Circle.exp (2 * ∑ j with j < k, α j)

/-- The cone over a polygon inscribed in the unit circle lies over the polygon and above the unit
hemisphere. -/
theorem mem_idealCone_iff (p : UpperHalfSpace) :
    p ∈ idealCone α ↔
      p.z ∈ convexHull ℝ (Set.range (vertex α)) ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2 := by
  have h1 : idealCone α =
      hull (insert (Sum.inr ∞) (finitePoint '' (Sum.inr '' Set.range (vertex α)))) := by
    rw [idealCone, ← Set.range_comp, ← Set.range_comp]
    rfl
  have h2 : lift '' (Sum.inr '' Set.range (vertex α)) = Set.range (vertex α) ×ˢ {1} := by
    rw [Set.image_image, Set.prod_singleton]
    refine Set.image_congr ?_
    rintro _ ⟨k, rfl⟩
    exact Prod.ext rfl (Circle.normSq_coe _)
  rw [h1, mem_hull_infty_iff, h2, convexHull_prod, convexHull_singleton]
  constructor
  · rintro ⟨A, hA, h, rfl⟩
    exact ⟨h, hA⟩
  · exact fun ⟨h, hA⟩ => ⟨1, hA, h, rfl⟩

/-- The first vertex of the base is `1`: the cone contains the vertical half-line over it. -/
theorem mem_idealCone_of_z_eq_one [NeZero n] {p : UpperHalfSpace} (hp : p.z = 1) :
    p ∈ idealCone α := by
  refine (mem_idealCone_iff α p).2 ⟨subset_convexHull ℝ _ ⟨0, ?_⟩, ?_⟩
  · simp [vertex, hp]
  · simp [hp, sq_nonneg]

/-- Half the argument of the `k`-th vertex. -/
noncomputable def halfArg (k : Fin n) : ℝ :=
  ∑ j with j < k, α j

/-- The arguments increase along the polygon. -/
theorem halfArg_add_le (h : ∀ j, 0 < α j) {j k : Fin n} (hjk : j < k) :
    halfArg α j + α j ≤ halfArg α k := by
  rw [halfArg, add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (h i).le
  rcases Finset.mem_insert.1 hi with rfl | hi
  · simpa using hjk
  · simpa using (Finset.mem_filter.1 hi).2.trans hjk

/-- The arguments stay below `2π`. -/
theorem halfArg_add_le_pi (h : ∀ j, 0 < α j) (hs : ∑ j, α j = π) (k : Fin n) :
    halfArg α k + α k ≤ π := by
  rw [halfArg, add_comm, ← Finset.sum_insert (by simp), ← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (h i).le

/-- The vertex after the `k`-th one. -/
theorem vertex_add_one [NeZero n] (hs : ∑ j, α j = π) (k : Fin n) :
    vertex α (k + 1) = Circle.exp (2 * (halfArg α k + α k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [halfArg, add_comm (∑ j with j < k, α j), ← Finset.sum_insert (by simp)]
  rcases eq_or_ne k (Fin.last m) with rfl | hk
  · have h1 : insert (Fin.last m) (Finset.univ.filter (· < Fin.last m)) = Finset.univ := by
      ext i
      simp [Fin.lt_last_iff_ne_last, or_iff_not_imp_left]
    rw [h1, hs, vertex, Fin.last_add_one]
    simp
  · have h1 : insert k (Finset.univ.filter (· < k)) = Finset.univ.filter (· < k + 1) := by
      have h2 := Fin.val_add_one k
      rw [if_neg hk] at h2
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, h2,
        Fin.ext_iff]
      omega
    rw [h1, vertex]

/-- The difference of two points of the unit circle. -/
theorem exp_sub_exp (a b : ℝ) : ((Circle.exp (2 * a) : ℂ) - Circle.exp (2 * b)) =
    Real.sin (a - b) * (2 * Complex.I * Complex.exp ((a + b) * Complex.I)) := by
  have h1 : (2 * a : ℂ) * Complex.I = (a - b) * Complex.I + (a + b) * Complex.I := by ring
  have h2 : (2 * b : ℂ) * Complex.I = -(a - b) * Complex.I + (a + b) * Complex.I := by ring
  rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_sin, Complex.sin]
  push_cast
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  linear_combination -(Complex.exp (-(a - b) * Complex.I) - Complex.exp ((a - b) * Complex.I)) *
    Complex.exp ((a + b) * Complex.I) * Complex.I_sq

/-- The dihedral angle at the `k`-th side, between the base and the face through the apex `∞`, is
`αₖ`. -/
theorem arg_shapeParameter [NeZero n] (h : ∀ j, 0 < α j) (hs : ∑ j, α j = π) {k j : Fin n}
    (hk : j ≠ k) (hk1 : j ≠ k + 1) :
    (shapeParameter ![(vertex α k : OnePoint ℂ), vertex α (k + 1), ∞, vertex α j]).arg = α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h1 : shapeParameter ![(vertex α k : OnePoint ℂ), vertex α (k + 1), ∞, vertex α j] =
      (vertex α j - vertex α (k + 1)) / (vertex α j - vertex α k) := by
    simp [shapeParameter, idealBracket, homogeneousCoord]
  have h0 : ∀ i, 0 ≤ halfArg α i := fun i => Finset.sum_nonneg fun i _ => (h i).le
  have h2 : 0 < Real.sin (halfArg α j - (halfArg α k + α k)) /
      Real.sin (halfArg α j - halfArg α k) := by
    have hj := h j
    have hjπ := halfArg_add_le_pi α h hs j
    have hkπ := halfArg_add_le_pi α h hs k
    have hk0 := h k
    rcases lt_or_gt_of_ne hk with hjk | hjk
    · have h3 := halfArg_add_le α h hjk
      refine div_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) ?_)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [h0 j]))
      rcases eq_or_ne k (Fin.last m) with rfl | hlast
      · have h4 := halfArg_add_le α h
          (Fin.pos_iff_ne_zero.2 (by rwa [Fin.last_add_one] at hk1) : 0 < j)
        linarith [h 0, h0 0]
      · have h4 := halfArg_add_le α h (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hlast))
        linarith [h (k + 1), halfArg_add_le_pi α h hs (k + 1), h0 j]
    · have h3 := halfArg_add_le α h (Fin.lt_add_one_iff.2 (hjk.trans_le (Fin.le_last j)))
      have h4 := halfArg_add_le α h ((Fin.add_one_le_of_lt hjk).lt_of_ne hk1.symm)
      have h5 := h (k + 1)
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h0 k]))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h0 k]))
  have h3 : (vertex α j - vertex α (k + 1)) / (vertex α j - vertex α k) =
      ((Real.sin (halfArg α j - (halfArg α k + α k)) /
        Real.sin (halfArg α j - halfArg α k) : ℝ) : ℂ) * Complex.exp (α k * Complex.I) := by
    rw [vertex_add_one α hs, vertex, ← halfArg, vertex, ← halfArg, exp_sub_exp, exp_sub_exp]
    have h4 : ((halfArg α j : ℂ) + ((halfArg α k + α k : ℝ) : ℂ)) * Complex.I =
      (halfArg α j + halfArg α k) * Complex.I + α k * Complex.I := by push_cast; ring
    rw [h4, Complex.exp_add]
    have h5 := Complex.exp_ne_zero ((halfArg α j + halfArg α k) * Complex.I)
    have h6 : (Real.sin (halfArg α j - halfArg α k) : ℂ) ≠ 0 := fun h => by
      simp [Complex.ofReal_eq_zero.1 h] at h2
    push_cast
    field_simp
  rw [h1, h3, Complex.arg_real_mul _ h2, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
  exact ⟨by linarith [h k, Real.pi_pos], by linarith [h0 k, halfArg_add_le_pi α h hs k]⟩

/-- **The cone over a triangle is the ideal tetrahedron with the same dihedral angles.** -/
theorem exists_smul_idealCone_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = π) :
    ∃ g : SL(2, ℂ), g • idealCone ![c, a, b] = idealTetrahedronOfAngles a b c := by
  have hs : Real.sin c ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hc (by linarith)).ne'
  have h0 : vertex ![c, a, b] 0 = Circle.exp (2 * 0) := by simp [vertex]
  have h1 : vertex ![c, a, b] 1 = Circle.exp (2 * c) := by
    simp [vertex, Finset.sum_filter]
  have h2 : vertex ![c, a, b] 2 = Circle.exp (2 * (c + a)) := by
    simp [vertex, Finset.sum_filter, Fin.sum_univ_three]
  have h01 : vertex ![c, a, b] 0 - vertex ![c, a, b] 1 ≠ 0 := by
    rw [h0, h1, exp_sub_exp, zero_sub, Real.sin_neg]
    exact mul_ne_zero (by exact_mod_cast neg_ne_zero.2 hs) (by simp)
  set v : Fin 4 → OnePoint ℂ := ![∞, (vertex ![c, a, b] 0 : OnePoint ℂ),
      (vertex ![c, a, b] 1 : OnePoint ℂ), (vertex ![c, a, b] 2 : OnePoint ℂ)] with hv
  have hS : idealCone ![c, a, b] = idealSimplex v := by
    rw [← HullSanity.hull_range_ideal, idealCone]
    congr 1
    ext x
    simp [Fin.exists_fin_succ, hv, vertex, eq_comm]
  have h4 : shapeParameter v = angleVertex a b c := by
    have h5 : shapeParameter v = (vertex ![c, a, b] 0 - vertex ![c, a, b] 2) /
        (vertex ![c, a, b] 0 - vertex ![c, a, b] 1) := by
      simp [shapeParameter, hv]
    have h6 : ((0 : ℝ) + ((c + a : ℝ) : ℂ)) * Complex.I =
      ((0 : ℝ) + (c : ℂ)) * Complex.I + a * Complex.I := by push_cast; ring
    have h7 : Real.sin (c + a) = Real.sin b := by rw [← Real.sin_pi_sub, ← h]; ring_nf
    have h8 : (Real.sin c : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [h5, h0, h1, h2, exp_sub_exp, exp_sub_exp, h6, Complex.exp_add, zero_sub, zero_sub,
      Real.sin_neg, Real.sin_neg, h7, angleVertex]
    push_cast
    field_simp
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one v (OnePoint.infty_ne_coe _)
    (OnePoint.infty_ne_coe _) (fun h => h01 (sub_eq_zero.2 (OnePoint.coe_injective h)))
    (OnePoint.infty_ne_coe _)
  exact ⟨g, by rw [hS, smul_idealSimplex, hg, h4]; rfl⟩

/-- The volume of the cone over a triangle. -/
theorem volume_idealCone {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = π) :
    volume (idealCone ![c, a, b]) =
      ENNReal.ofReal (lobachevsky a + lobachevsky b + lobachevsky c) := by
  have : SMulInvariantMeasure SL(2, ℂ) UpperHalfSpace volume := ⟨fun g _ hs =>
    (UpperHalfSpace.measurePreserving_isometryEquiv (.constSMul g)).measure_preimage
      hs.nullMeasurableSet⟩
  obtain ⟨g, hg⟩ := exists_smul_idealCone_eq ha hb hc h
  rw [← Checks.IdealTetrahedronVolume.volume_idealTetrahedronOfAngles ha hb hc h, ← hg,
    measure_smul]

/-- The square with the corners `1`, `i`, `-1` and `-i`. -/
theorem mem_convexHull_square (z : ℂ) :
    z ∈ convexHull ℝ {1, Complex.I, -1, -Complex.I} ↔ |z.re| + |z.im| ≤ 1 := by
  constructor
  · intro h
    refine convexHull_min (t := {z : ℂ | |z.re| + |z.im| ≤ 1}) ?_ ?_ h
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have h1 := abs_add_le (a * x.re) (b * y.re)
      have h2 := abs_add_le (a * x.im) (b * y.im)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.add_im,
        Complex.im_ofReal_mul]
      nlinarith
  · intro h
    have h1 := (convex_convexHull ℝ {1, Complex.I, -1, -Complex.I}).sum_mem (t := Finset.univ)
      (w := ![z.re⁺ + (1 - |z.re| - |z.im|) / 2, z.im⁺, z.re⁻ + (1 - |z.re| - |z.im|) / 2, z.im⁻])
      (z := ![1, Complex.I, -1, -Complex.I]) ?_ ?_ ?_
    · have h2 := posPart_sub_negPart z.re
      have h3 := posPart_sub_negPart z.im
      convert h1 using 1
      refine Complex.ext ?_ ?_ <;> simp [Fin.sum_univ_four]
      · linarith
      · linarith
    · have h2 := posPart_nonneg z.re
      have h3 := posPart_nonneg z.im
      have h4 := negPart_nonneg z.re
      have h5 := negPart_nonneg z.im
      intro i _
      fin_cases i <;> simp <;> linarith
    · have h2 := posPart_add_negPart z.re
      have h3 := posPart_add_negPart z.im
      simp [Fin.sum_univ_four]
      linarith
    · intro i _
      exact subset_convexHull ℝ _ (by fin_cases i <;> simp)

/-- **The cone over a square is one half of the regular ideal octahedron.** -/
theorem idealCone_pi_div_four :
    idealCone (fun _ : Fin 4 => π / 4) =
      {p ∈ IsBorromeanStructure.idealOctahedron | 1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  have h0 : Set.range (vertex fun _ : Fin 4 => π / 4) = {1, Complex.I, -1, -Complex.I} := by
    have h1 : ∀ k : Fin 4, vertex (fun _ : Fin 4 => π / 4) k = Complex.I ^ (k : ℕ) := by
      intro k
      rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul, vertex, Circle.coe_exp]
      have h2 : (Finset.univ.filter (· < k)).card = (k : ℕ) := by fin_cases k <;> rfl
      rw [Finset.sum_const, h2]
      congr 1
      push_cast
      simp
      ring
    ext z
    simp [Fin.exists_fin_succ, h1, eq_comm]
  ext p
  rw [mem_idealCone_iff, h0, mem_convexHull_square, Set.mem_ofPred_eq,
    IsBorromeanStructure.idealOctahedron, Set.mem_ofPred_eq]
  refine and_congr_left fun h => ?_
  have h2 : 0 < Complex.normSq p.z + p.t ^ 2 + 1 := by linarith
  simp only [IsBorromeanStructure.kleinCoord, Fin.sum_univ_three, abs_div, abs_of_pos h2,
    Matrix.cons_val]
  rw [abs_of_nonneg (sub_nonneg.2 h), ← add_div, ← add_div, div_le_one h2, abs_mul, abs_mul,
    abs_two]
  constructor <;> intro h <;> linarith

end Published2.Hyperbolic.IdealConeSanity
