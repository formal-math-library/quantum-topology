import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The facets of a simplex that is mapped to a space of one dimension less

Let `y₀, …, yₙ₊₁` be `n + 2` points of an oriented `n`-dimensional real vector space, and let `p` be
a point that lies on no simplex spanned by `n` of them. Of the simplices that arise when one of the
points is left out, `p` lies in none or in exactly two, and these two have opposite signs in the
boundary of the simplex `⟨y₀, …, yₙ₊₁⟩`.

## Main results

* `Published.PiecewiseLinear.mem_interior_convexHull_iff`: the interior of a simplex consists of the
  points with positive barycentric coordinates.
* `Published.PiecewiseLinear.sum_sign_facet_eq_zero`: the signs of the facets that contain `p` add
  up to zero.
-/

namespace Published.PiecewiseLinear

variable {E : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis (Fin n) ℝ E)

/-- The points `y₀, …, yₙ` are affinely independent if the vectors `yᵢ - y₀` have a determinant
different from zero. -/
theorem affineIndependent_of_det_ne_zero (y : Fin (n + 1) → E)
    (h : b.det (fun i => y i.succ - y 0) ≠ 0) : AffineIndependent ℝ y := by
  have hb := (Module.Basis.is_basis_iff_det b).2 (isUnit_iff_ne_zero.2 h)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ y 0]
  exact (linearIndependent_equiv' (finSuccAboveEquiv 0) (by
    ext i; simp [finSuccAboveEquiv])).1 hb.1

/-- A point with the barycentric coordinates `t` lies in the interior of the simplex with the
vertices `y₀, …, yₙ` if and only if the coordinates are positive. -/
theorem mem_interior_convexHull_iff (y : Fin (n + 1) → E)
    (h : b.det (fun i => y i.succ - y 0) ≠ 0) (t : Fin (n + 1) → ℝ) (ht : ∑ i, t i = 1) :
    ∑ i, t i • y i ∈ interior (convexHull ℝ (Set.range y)) ↔ ∀ i, 0 < t i := by
  have hy := affineIndependent_of_det_ne_zero b y h
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have htot : affineSpan ℝ (Set.range y) = ⊤ := by
    rw [hy.affineSpan_eq_top_iff_card_eq_finrank_add_one, Module.finrank_eq_card_basis b]
    simp
  let β : AffineBasis (Fin (n + 1)) ℝ E := ⟨y, hy, htot⟩
  have hβ : (β : Fin (n + 1) → E) = y := rfl
  have hc : ∀ i, β.coord i (∑ i, t i • y i) = t i := fun i => by
    have := β.coord_apply_combination_of_mem (Finset.mem_univ i) ht
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ ht, hβ] at this
  rw [← hβ, β.interior_convexHull, Set.mem_ofPred_eq]
  simp only [hβ, hc]

/-- The determinant of the vectors `yᵢ - y₀` is that of the matrix whose rows are the coordinates of
the points `yᵢ`, preceded by `1`. -/
theorem det_of_cons_one (y : Fin (n + 1) → E) :
    (Matrix.of fun i => Fin.cons (1 : ℝ) (b.repr (y i)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = b.det fun i => y i.succ - y 0 := by
  have h := Matrix.det_eq_of_forall_row_eq_smul_add_const
    (A := Matrix.of fun i => Fin.cons (1 : ℝ) (b.repr (y i)))
    (B := Matrix.of fun i => (Fin.cons (α := fun _ => Fin (n + 1) → ℝ)
      (Fin.cons (1 : ℝ) (b.repr (y 0)))
      (fun i => Fin.cons (0 : ℝ) (b.repr (y i.succ - y 0))) i : Fin (n + 1) → ℝ))
    (fun i => if i = 0 then 0 else 1) 0 (by simp) (fun i j => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp)
  rw [h, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp,
    add_zero, Module.Basis.det_apply, ← Matrix.det_transpose (Matrix.submatrix _ _ _)]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero]
  congr 1

/-- The affine relation between `n + 2` points of an `n`-dimensional space: the coefficient of each
point is, up to the sign, the determinant of the others. -/
theorem sum_det_smul_eq_zero (y : Fin (n + 2) → E) :
    ∑ m : Fin (n + 2), (-1) ^ (m : ℕ) *
        b.det (fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) = 0 ∧
      ∑ m : Fin (n + 2), ((-1) ^ (m : ℕ) *
        b.det (fun i => y (m.succAbove i.succ) - y (m.succAbove 0))) • y m = 0 := by
  have key : ∀ k : Fin (n + 1), ∑ m : Fin (n + 2), (-1) ^ (m : ℕ) *
      (Fin.cons (1 : ℝ) (b.repr (y m)) : Fin (n + 1) → ℝ) k *
        b.det (fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) = 0 := fun k => by
    let M : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ := Matrix.of fun i => Fin.cons 1 (b.repr (y i))
    let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.of fun i => Fin.cons (M i k) (M i)
    have hA : A.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := k.succ)
      (Fin.succ_ne_zero k).symm fun i => by simp [A]
    rw [Matrix.det_succ_column_zero] at hA
    rw [← hA]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact (det_of_cons_one b fun i => y (m.succAbove i)).symm
  refine ⟨by simpa using key 0, b.ext_elem fun k => ?_⟩
  have hk := key k.succ
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [← hk]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.cons_succ]
  ring

/-- The line `t - r D` of points in barycentric coordinates enters a simplex through exactly one
facet, if it meets the simplex and crosses no face of codimension two. -/
theorem existsUnique_facet {ι : Type*} [Fintype ι] {t D : ι → ℝ}
    (hgen : ∀ r, (∀ j, 0 ≤ t j - r * D j) → ∀ i j, t i = r * D i → t j = r * D j → i = j)
    {r₀ : ℝ} (h₀ : ∀ j, 0 ≤ t j - r₀ * D j) {j₀ : ι} (hj₀ : 0 < D j₀) :
    ∃! m, 0 < D m ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => 0 < D j)
    (fun j => t j / D j) ⟨j₀, by simpa using hj₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
  have hle : r₀ ≤ t m / D m := by
    rw [le_div_iff₀ hm]; linarith [h₀ m]
  have hnn : ∀ j, 0 ≤ t j - t m / D m * D j := fun j => by
    rcases lt_or_ge 0 (D j) with hj | hj
    · have := hmin j hj
      rw [le_div_iff₀ hj] at this
      linarith
    · nlinarith [h₀ j]
  have hzero : t m = t m / D m * D m := by field_simp
  refine ⟨m, ⟨hm, fun j hj => ?_⟩, fun m' hm' => ?_⟩
  · refine lt_of_le_of_ne (hnn j) fun h => hj ?_
    exact hgen _ hnn j m (by linarith) hzero
  · by_contra hne
    have h1 := hm'.2 m (Ne.symm hne)
    have h2 := hmin m' hm'.1
    rw [div_le_iff₀ hm] at h2
    linarith

/-- The line `t - r D` leaves a simplex as often as it enters it. -/
theorem sum_indicator_sign_eq_zero {ι : Type*} [Fintype ι] {t D : ι → ℝ}
    (hgen : ∀ r, (∀ j, 0 ≤ t j - r * D j) → ∀ i j, t i = r * D i → t j = r * D j → i = j)
    (hD : ∑ j, D j = 0) :
    ∑ m, Set.indicator {m | D m ≠ 0 ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j}
      (fun m => (SignType.sign (D m) : ℤ)) m = 0 := by
  classical
  by_cases h : ∃ m, D m ≠ 0 ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j
  · obtain ⟨m, hm, hmj⟩ := h
    have h₀ : ∀ j, 0 ≤ t j - t m / D m * D j := fun j => by
      rcases eq_or_ne j m with rfl | hj
      · rw [div_mul_cancel₀ _ hm, sub_self]
      · exact (hmj j hj).le
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero D hD
      ⟨m, Finset.mem_univ m, hm⟩
    obtain ⟨j₁, -, hj₁⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun j => -D j)
      (by rw [Finset.sum_neg_distrib, hD, neg_zero]) ⟨m, Finset.mem_univ m, neg_ne_zero.2 hm⟩
    obtain ⟨a, ha, ha'⟩ := existsUnique_facet hgen h₀ hj₀
    obtain ⟨c, hc, hc'⟩ := existsUnique_facet (t := t) (D := fun j => -D j)
      (fun r hr i j hi hj => hgen (-r) (fun j => by linarith [hr j]) i j (by linarith)
        (by linarith)) (r₀ := -(t m / D m)) (fun j => by linarith [h₀ j]) hj₁
    have hf : ∀ m, Set.indicator {m | D m ≠ 0 ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j}
        (fun m => (SignType.sign (D m) : ℤ)) m =
          (if m = a then 1 else 0) - if m = c then 1 else 0 := by
      intro m
      have hneg : ∀ m j, t m / -D m * -D j = t m / D m * D j := fun m j => by
        rw [div_neg, neg_mul_neg]
      simp only [hneg] at hc hc'
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rcases lt_trichotomy (D m) 0 with h | h | h
      · have hma : m ≠ a := fun e => lt_asymm h (e ▸ ha.1)
        have hmc : (∀ j, j ≠ m → 0 < t j - t m / D m * D j) ↔ m = c :=
          ⟨fun hq => hc' m ⟨neg_pos.2 h, hq⟩, fun e => e ▸ hc.2⟩
        simp only [hmc, h.ne, ne_eq, not_false_eq_true, true_and, sign_neg h, if_neg hma]
        split_ifs <;> simp
      · have hma : m ≠ a := fun e => ha.1.ne' (e ▸ h)
        have hmc : m ≠ c := fun e => (neg_pos.1 hc.1).ne (e ▸ h)
        simp [h, hma, hmc]
      · have hmc : m ≠ c := fun e => lt_asymm h (e ▸ neg_pos.1 hc.1)
        have hma : (∀ j, j ≠ m → 0 < t j - t m / D m * D j) ↔ m = a :=
          ⟨fun hq => ha' m ⟨h, hq⟩, fun e => e ▸ ha.2⟩
        simp only [hma, h.ne', ne_eq, not_false_eq_true, true_and, sign_pos h, if_neg hmc]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl fun m _ => hf m]
    simp
  · exact Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem
      (s := {m | D m ≠ 0 ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j}) (fun hm => h ⟨m, hm⟩) _

/-- Let `p` be a point that lies on no simplex spanned by `n` of the points `y₀, …, yₙ₊₁`. The signs
of the facets of `⟨y₀, …, yₙ₊₁⟩` that contain `p`, with the signs of the facets in the boundary,
add up to zero. -/
theorem sum_sign_facet_eq_zero (y : Fin (n + 2) → E) (p : E)
    (hy : ∀ i j, i ≠ j → p ∉ convexHull ℝ (y '' {i, j}ᶜ)) :
    ∑ m : Fin (n + 2), (-1) ^ (m : ℕ) *
      (interior (convexHull ℝ (Set.range (y ∘ m.succAbove)))).indicator (fun _ =>
        (SignType.sign (b.det fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) : ℤ)) p = 0 := by
  classical
  by_cases hex : ∃ m : Fin (n + 2), p ∈ interior (convexHull ℝ (Set.range (y ∘ m.succAbove)))
  · obtain ⟨m, hm⟩ := hex
    have hmem : p ∈ convexHull ℝ (Set.range y) :=
      convexHull_mono (Set.range_comp_subset_range _ _) (interior_subset hm)
    rw [convexHull_range_eq_exists_affineCombination] at hmem
    obtain ⟨s, w, -, hw, hwp⟩ := hmem
    obtain ⟨t, ht, htp⟩ : ∃ t : Fin (n + 2) → ℝ, ∑ i, t i = 1 ∧ ∑ i, t i • y i = p := by
      refine ⟨(s : Set (Fin (n + 2))).indicator w, ?_, ?_⟩
      · rw [← hw, Finset.sum_indicator_subset _ (Finset.subset_univ s)]
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hwp
        rw [← hwp]
        simp [Set.indicator_apply, ite_smul]
    obtain ⟨hD, hDy⟩ := sum_det_smul_eq_zero b y
    set D : Fin (n + 2) → ℝ := fun m => (-1) ^ (m : ℕ) *
      b.det (fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) with hDdef
    have hsum : ∀ r, ∑ i, (t i - r * D i) = 1 := fun r => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hD, mul_zero, sub_zero]
    have hsmul : ∀ r, ∑ i, (t i - r * D i) • y i = p := fun r => by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [htp, hDy, smul_zero, sub_zero]
    have hgen : ∀ r, (∀ j, 0 ≤ t j - r * D j) →
        ∀ i j, t i = r * D i → t j = r * D j → i = j := by
      intro r hr i j hi hj
      by_contra hij
      have hz : ∀ k, k ∉ ({i, j}ᶜ : Finset (Fin (n + 2))) → t k - r * D k = 0 := fun k hk => by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_not] at hk
        rcases hk with rfl | rfl
        · exact sub_eq_zero.2 hi
        · exact sub_eq_zero.2 hj
      refine hy i j hij ?_
      rw [← hsmul r, ← Finset.sum_subset (Finset.subset_univ {i, j}ᶜ)
        fun k _ hk => by rw [hz k hk, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun k _ => hr k) ?_ fun k hk =>
        subset_convexHull ℝ _ ⟨k, by simpa using hk, rfl⟩
      rw [← hsum r]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hz k hk
    rw [← sum_indicator_sign_eq_zero hgen hD]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hdet : b.det (fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) = 0
    · have : D m = 0 := by simp [hDdef, hdet]
      simp [hdet, this]
    · have hDm : D m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
      have hμ := mem_interior_convexHull_iff b (y ∘ m.succAbove) hdet
        (fun i => t (m.succAbove i) - t m / D m * D (m.succAbove i)) (by
          have := hsum (t m / D m)
          rwa [Fin.sum_univ_succAbove _ m, div_mul_cancel₀ _ hDm, sub_self, zero_add] at this)
      have hp' : ∑ i, (t (m.succAbove i) - t m / D m * D (m.succAbove i)) •
          (y ∘ m.succAbove) i = p := by
        have := hsmul (t m / D m)
        rwa [Fin.sum_univ_succAbove _ m, div_mul_cancel₀ _ hDm, sub_self, zero_smul,
          zero_add] at this
      have hq : (∀ i, 0 < t (m.succAbove i) - t m / D m * D (m.succAbove i)) ↔
          m ∈ {m | D m ≠ 0 ∧ ∀ j, j ≠ m → 0 < t j - t m / D m * D j} := by
        refine ⟨fun h => ⟨hDm, fun j hj => ?_⟩, fun h i => h.2 _ (Fin.succAbove_ne m i)⟩
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact h i
      rw [hp', hq] at hμ
      have hs : (SignType.sign (D m) : ℤ) = (-1) ^ (m : ℕ) *
          (SignType.sign (b.det fun i => y (m.succAbove i.succ) - y (m.succAbove 0)) : ℤ) := by
        simp [hDdef, sign_mul, sign_pow]
      rw [Set.indicator_apply, Set.indicator_apply, hs]
      simp only [hμ, mul_ite, mul_zero]
  · push Not at hex
    exact Finset.sum_eq_zero fun m _ => by rw [Set.indicator_of_notMem (hex m), mul_zero]

end Published.PiecewiseLinear
