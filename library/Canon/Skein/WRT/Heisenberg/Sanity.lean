import Canon.Skein.WRT.Heisenberg
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Canon.Skein.WRT.Representation

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Real Quaternion

local notation "E²" => EuclideanSpace ℝ (Fin 2)

local notation "rotℍ " q => (ContinuousLinearMap.mul ℝ ℍ[ℝ] q ∘L
  ContinuousLinearMap.flip (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (star q))

attribute [local instance] finrank_real_complex_fact'

namespace Complex

/-- `Z_0 = ∅`: the only root of `ζ^1 = -1` is `-1`, which is excluded (degenerate case). -/
theorem upperRootsOfNegOne_zero : upperRootsOfNegOne 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨h, hne, _⟩ =>
    hne (by simpa only [mul_zero, zero_add, pow_one] using h)

/-- `Z_1 = {e^{iπ/3}} = {1/2 + (√3/2) i}`: the cube roots of `-1` are `-1, e^{±iπ/3}`. -/
theorem upperRootsOfNegOne_one : upperRootsOfNegOne 1 = {⟨1 / 2, √3 / 2⟩} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  ext ζ
  simp only [upperRootsOfNegOne, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h, hne, him⟩
    have hq : ζ ^ 2 - ζ + 1 = 0 := by
      have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
    have hre := congrArg Complex.re hq
    have hi := congrArg Complex.im hq
    simp only [pow_two, sub_re, add_re, mul_re, one_re, zero_re, sub_im, add_im, mul_im, one_im,
      zero_im] at hre hi
    have ha : ζ.re = 1 / 2 := by
      have : ζ.im * (2 * ζ.re - 1) = 0 := by linear_combination hi
      rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
    rw [ha] at hre
    have hb : (ζ.im - √3 / 2) * (ζ.im + √3 / 2) = 0 := by linear_combination -hre - h3 / 4
    rcases mul_eq_zero.1 hb with h0 | h0
    · exact Complex.ext ha (by simp only; linarith)
    · linarith
  · rintro rfl
    refine ⟨?_, fun h => ?_, by simp only; positivity⟩
    · show (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 3 = -1
      apply Complex.ext <;>
        simp only [pow_three, mul_re, mul_im, neg_re, neg_im, one_re, one_im]
      · linear_combination (-3 / 8 : ℝ) * h3
      · linear_combination (-√3 / 8) * h3
    · have := congrArg Complex.im h
      simp only [neg_im, one_im, neg_zero] at this
      linarith

/-- `e^{iπ/(2n+1)} ∈ Z_n` for `n ≥ 1`: the first root of `-1` of order `2n+1` counterclockwise. -/
theorem exp_mem_upperRootsOfNegOne {n : ℕ} (hn : 1 ≤ n) :
    exp (((π / (2 * n + 1) : ℝ) : ℂ) * I) ∈ upperRootsOfNegOne n := by
  have hd : (0 : ℝ) < 2 * n + 1 := by positivity
  have him : 0 < (exp (((π / (2 * n + 1) : ℝ) : ℂ) * I)).im := by
    rw [exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hd]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  refine ⟨?_, fun h => by
    rw [h] at him
    simp only [neg_im, one_im, neg_zero, lt_self_iff_false] at him, him⟩
  rw [← exp_nat_mul]
  have hc : (2 * (n : ℂ) + 1) ≠ 0 := by norm_cast
  have : ((2 * n + 1 : ℕ) : ℂ) * (((π / (2 * n + 1) : ℝ) : ℂ) * I) = π * I := by
    push_cast; field_simp
  rw [this, exp_pi_mul_I]

/-- The `k`-th root of `-1` of order `2n+1`, counted counterclockwise from `1`. -/
theorem exp_pow_eq_neg_one (n k : ℕ) :
    exp ((((2 * k + 1) * π / (2 * n + 1) : ℝ) : ℂ) * I) ^ (2 * n + 1) = -1 := by
  rw [← exp_nat_mul]
  have hc : (2 * (n : ℂ) + 1) ≠ 0 := by norm_cast
  have : ((2 * n + 1 : ℕ) : ℂ) * ((((2 * k + 1) * π / (2 * n + 1) : ℝ) : ℂ) * I) =
      π * I + (k : ℤ) * (2 * π * I) := by
    push_cast; field_simp; ring
  rw [this, exp_periodic.int_mul, exp_pi_mul_I]

/-- `Z_n = {e^{(2k+1)iπ/(2n+1)} | 0 ≤ k < n}`: the roots of `-1` of order `2n+1` with argument in
`(0, π)` are the first `n` of them counterclockwise from `1`. -/
theorem upperRootsOfNegOne_eq_image (n : ℕ) :
    upperRootsOfNegOne n =
      (fun k : ℕ => exp ((((2 * k + 1) * π / (2 * n + 1) : ℝ) : ℂ) * I)) '' Iio n := by
  have hd : (0 : ℝ) < 2 * n + 1 := by positivity
  ext ζ
  constructor
  · rintro ⟨h, hne, him⟩
    have hnorm : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ (2 * n + 1) = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).1 h1
    have hζ : ζ = exp (arg ζ * I) := by
      have := norm_mul_exp_arg_mul_I ζ
      rw [hnorm, ofReal_one, one_mul] at this
      exact this.symm
    have h0 : 0 < arg ζ := by
      rcases (arg_nonneg_iff.2 him.le).lt_or_eq with h' | h'
      · exact h'
      · have := (arg_eq_zero_iff.1 h'.symm).2
        rw [this] at him; exact absurd him (lt_irrefl _)
    have hπ : arg ζ < π := by
      rcases (arg_le_pi ζ).lt_or_eq with h' | h'
      · exact h'
      · have := (arg_eq_pi_iff.1 h').2
        rw [this] at him; exact absurd him (lt_irrefl _)
    rw [hζ, ← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    have hm' : ((2 * n + 1 : ℕ) : ℝ) * arg ζ = π + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    push_cast at hm'
    have hm0 : 0 ≤ m := by
      by_contra hneg
      push Not at hneg
      have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    have hmn : m < n := by
      by_contra hge
      push Not at hge
      have : (n : ℝ) ≤ m := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    refine ⟨m.toNat, ?_, ?_⟩
    · simp only [mem_Iio]; omega
    · have hcast : ((m.toNat : ℕ) : ℝ) = m := by
        have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
        exact_mod_cast this
      simp only
      rw [hζ]
      congr 2
      rw [hcast]
      have : arg ζ = (2 * m + 1) * π / (2 * n + 1) := by
        field_simp; linarith
      rw [this]
  · rintro ⟨k, hk, rfl⟩
    simp only [mem_Iio] at hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have him : 0 < (exp ((((2 * k + 1) * π / (2 * n + 1) : ℝ) : ℂ) * I)).im := by
      rw [exp_ofReal_mul_I_im]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hd]
      nlinarith [Real.pi_pos]
    refine ⟨exp_pow_eq_neg_one n k, fun h => ?_, him⟩
    simp only at h
    rw [h] at him
    simp only [neg_im, one_im, neg_zero, lt_self_iff_false] at him

/-- `Z_n` has exactly `n` elements. -/
theorem ncard_upperRootsOfNegOne (n : ℕ) : (upperRootsOfNegOne n).ncard = n := by
  have hd : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [upperRootsOfNegOne_eq_image, InjOn.ncard_image, ← Finset.coe_Iio, ncard_coe_finset,
    Nat.card_Iio]
  intro k hk l hl hkl
  simp only [mem_Iio] at hk hl
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast hl
  have harg : ∀ j : ℕ, (j : ℝ) + 1 ≤ n →
      arg (exp ((((2 * j + 1) * π / (2 * n + 1) : ℝ) : ℂ) * I)) = (2 * j + 1) * π / (2 * n + 1) := by
    intro j hj
    rw [arg_exp_mul_I, toIocMod_eq_self]
    constructor
    · have : (0 : ℝ) < (2 * j + 1) * π / (2 * n + 1) := by positivity
      linarith [Real.pi_pos]
    · rw [show -π + 2 * π = π by ring, div_le_iff₀ hd]
      nlinarith [Real.pi_pos]
  have := congrArg arg hkl
  simp only at this
  rw [harg k hk', harg l hl'] at this
  have h3 : (k : ℝ) = l := by
    field_simp at this; linarith
  exact_mod_cast h3

end Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E² S] [IsManifold (𝓡 2) ∞ S]

namespace ClosedCurve.Plane

/-- Near a simple zero `z` of `f`, `f y` has the sign of `f'(z) (y - z)`. -/
theorem exists_sign_near_simple_zero {f : ℝ → ℝ} {z d : ℝ} (hf : HasDerivAt f d z) (hz : f z = 0)
    (hd : d ≠ 0) : ∃ ε > 0, ∀ y, |y - z| < ε → y ≠ z → 0 < f y / (y - z) * d := by
  have hpos : ∀ᶠ w in 𝓝 d, 0 < w * d :=
    ((continuous_id.mul continuous_const).tendsto d).eventually
      (lt_mem_nhds (by
        simpa only [Pi.mul_apply, id_eq, mul_self_pos, ne_eq] using mul_self_pos.2 hd))
  have h := hf.tendsto_slope.eventually hpos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun y hy hne => ?_⟩
  have := h (by rwa [Real.dist_eq]) hne
  simpa only [gt_iff_lt, slope_def_field, hz, sub_zero] using this

/-- The zeros of `f` in `[a, b]`. -/
def zerosIn (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {x | x ∈ Icc a b ∧ f x = 0}

/-- Propositional bookkeeping for `sign_iff_even_ncard`. -/
theorem iff_aux {p q r t e : Prop} (hs : r ↔ ¬t) (he : ¬e) :
    (p ↔ q) ↔ ((p ↔ r) ↔ (e ↔ (t ↔ q))) := by
  by_cases p <;> by_cases q <;> by_cases t <;>
    simp_all only [not_true_eq_false, iff_false, iff_true, not_false_eq_true]

/-- Parity of simple zeros: if `f` is continuous on `[a, b]`, nonzero at `a, b`, with only simple
zeros, finitely many of them, then `f a, f b` have the same sign iff their number is even. -/
theorem sign_iff_even_ncard (f : ℝ → ℝ) (hc : Continuous f)
    (hs : ∀ z, f z = 0 → ∃ d, HasDerivAt f d z ∧ d ≠ 0) :
    ∀ n : ℕ, ∀ a b, a ≤ b → f a ≠ 0 → f b ≠ 0 → (zerosIn f a b).Finite →
      (zerosIn f a b).ncard = n → ((0 < f a ↔ 0 < f b) ↔ Even n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab ha hb hfin hn
  rcases (zerosIn f a b).eq_empty_or_nonempty with he | ⟨z, ⟨hza, hzb⟩, hz⟩
  · rw [he, ncard_empty] at hn
    subst hn
    simp only [show Even 0 from ⟨0, rfl⟩, iff_true]
    by_contra hne
    have hmem : (0 : ℝ) ∈ uIcc (f a) (f b) := by
      rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
      · exact absurd (iff_of_false (by linarith) (by linarith)) hne
      · exact ⟨by simp only [inf_le_iff]; left; linarith,
          by simp only [le_sup_iff]; right; linarith⟩
      · exact ⟨by simp only [inf_le_iff]; right; linarith,
          by simp only [le_sup_iff]; left; linarith⟩
      · exact absurd (iff_of_true h1 h2) hne
    obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc hc.continuousOn hmem
    rw [uIcc_of_le hab] at hx
    exact (he ▸ (show x ∈ zerosIn f a b from ⟨hx, hfx⟩) : x ∈ (∅ : Set ℝ))
  · obtain ⟨d, hd, hd0⟩ := hs z hz
    obtain ⟨ε, hε, hsign⟩ := exists_sign_near_simple_zero hd hz hd0
    have haz : a < z := lt_of_le_of_ne hza fun h => ha (h ▸ hz)
    have hzb' : z < b := lt_of_le_of_ne hzb fun h => hb (h.symm ▸ hz)
    set η := min (ε / 2) (min ((z - a) / 2) ((b - z) / 2)) with hη
    have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hηa : η ≤ (z - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηb : η ≤ (b - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hloc : ∀ y, |y - z| ≤ η → y ≠ z → 0 < f y / (y - z) * d := fun y hy hne =>
      hsign y (hy.trans_lt hηε) hne
    have hl := hloc (z - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη0])
      (by linarith)
    have hr := hloc (z + η) (by rw [add_sub_cancel_left, abs_of_pos hη0]) (by linarith)
    rw [show z - η - z = -η by ring] at hl
    rw [show z + η - z = η by ring] at hr
    have hl' : f (z - η) * d < 0 := by
      have : 0 < -(f (z - η) * d) / η := by rw [neg_div]; convert hl using 1; ring
      have := (div_pos_iff_of_pos_right hη0).1 this
      linarith
    have hr' : 0 < f (z + η) * d := by
      have : 0 < f (z + η) * d / η := by convert hr using 1; ring
      exact (div_pos_iff_of_pos_right hη0).1 this
    have hfl : f (z - η) ≠ 0 := fun h => by simp only [h, zero_mul, lt_self_iff_false] at hl'
    have hfr : f (z + η) ≠ 0 := fun h => by simp only [h, zero_mul, lt_self_iff_false] at hr'
    have hswap : (0 < f (z - η) ↔ ¬ 0 < f (z + η)) := by
      rcases lt_or_gt_of_ne hd0 with hd1 | hd1
      · constructor
        · intro h1 h2; nlinarith
        · intro h2; by_contra h1; push Not at h1 h2
          have : f (z + η) < 0 := lt_of_le_of_ne h2 hfr
          have : f (z - η) < 0 := lt_of_le_of_ne h1 hfl
          nlinarith
      · constructor
        · intro h1 h2; nlinarith
        · intro h2; by_contra h1; push Not at h1 h2
          have : f (z + η) < 0 := lt_of_le_of_ne h2 hfr
          have : f (z - η) < 0 := lt_of_le_of_ne h1 hfl
          nlinarith
    have hsplit : zerosIn f a b =
        zerosIn f a (z - η) ∪ ({z} ∪ zerosIn f (z + η) b) := by
      ext x
      simp only [zerosIn, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_Icc]
      constructor
      · rintro ⟨⟨hxa, hxb⟩, hx⟩
        by_cases h1 : x ≤ z - η
        · exact Or.inl ⟨⟨hxa, h1⟩, hx⟩
        by_cases h2 : z + η ≤ x
        · exact Or.inr (Or.inr ⟨⟨h2, hxb⟩, hx⟩)
        by_cases h3 : x = z
        · exact Or.inr (Or.inl h3)
        have := hloc x (abs_le.2 ⟨by linarith, by linarith⟩) h3
        simp only [hx, zero_div, zero_mul, lt_self_iff_false] at this
      · rintro (⟨⟨hxa, hxb⟩, hx⟩ | rfl | ⟨⟨hxa, hxb⟩, hx⟩)
        · exact ⟨⟨hxa, by linarith⟩, hx⟩
        · exact ⟨⟨hza, hzb⟩, hz⟩
        · exact ⟨⟨by linarith, hxb⟩, hx⟩
    have hd1 : Disjoint (zerosIn f a (z - η)) ({z} ∪ zerosIn f (z + η) b) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨_, hx1⟩, _⟩ (hx | ⟨⟨hx2, _⟩, _⟩)
      · rw [mem_singleton_iff] at hx; linarith
      · linarith
    have hd2 : Disjoint ({z} : Set ℝ) (zerosIn f (z + η) b) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨⟨hx2, _⟩, _⟩; linarith
    have hf1 : (zerosIn f a (z - η)).Finite := hfin.subset (hsplit ▸ subset_union_left)
    have hf2 : (zerosIn f (z + η) b).Finite :=
      hfin.subset (hsplit ▸ subset_union_right.trans (subset_union_right.trans le_rfl))
    have hcard : n = (zerosIn f a (z - η)).ncard + (1 + (zerosIn f (z + η) b).ncard) := by
      rw [← hn, hsplit, ncard_union_eq hd1 hf1 ((finite_singleton z).union hf2),
        ncard_union_eq hd2 (finite_singleton z) hf2, ncard_singleton]
    have e1 := ih _ (by omega) a (z - η) (by linarith) ha hfl hf1 rfl
    have e2 := ih _ (by omega) (z + η) b (by linarith) hfr hb hf2 rfl
    rw [hcard, Nat.even_add, Nat.even_add, ← e1, ← e2]
    exact iff_aux hswap Nat.not_even_one

/-- The identification `ℂ ≅ ℝ²`, `z ↦ (Re z, Im z)`. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] E² := Complex.orthonormalBasisOneI.repr

theorem toPlane_apply_zero (z : ℂ) : toPlane z 0 = z.re := rfl

theorem toPlane_apply_one (z : ℂ) : toPlane z 1 = z.im := rfl

/-- The unit circle `s ↦ s` of the plane, counterclockwise. -/
def unitCircle : ClosedCurve E² :=
  ⟨fun s => toPlane s, toPlane.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere⟩

theorem unitCircle_apply (s : Circle) : unitCircle s = toPlane s := rfl

/-- The velocity of a closed curve of the plane is the derivative of `w ↦ δ(t e^{iw})` at `0`. -/
theorem hasDerivAt_velocity (δ : ClosedCurve E²) (t : Circle) :
    HasDerivAt (fun w : ℝ => δ (t * Circle.exp w)) (δ.velocity t) 0 := by
  have hsm : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun w : ℝ => δ (t * Circle.exp w)) :=
    δ.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hd : ContDiff ℝ ∞ (fun w : ℝ => δ (t * Circle.exp w)) := contMDiff_iff_contDiff.1 hsm
  have := ((hd.differentiable (by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])) 0).hasDerivAt
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv]
  exact this

theorem hasDerivAt_circle_mul_exp (t : Circle) :
    HasDerivAt (fun w : ℝ => ((t * Circle.exp w : Circle) : ℂ)) (t * Complex.I) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul (t : ℂ)
  simp only [id, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  have e : (fun w : ℝ => ((t * Circle.exp w : Circle) : ℂ)) =
      fun y : ℝ => (t : ℂ) * Complex.exp (y * Complex.I) := by
    funext w; rw [Circle.coe_mul, Circle.coe_exp]
  rw [e]; simpa only [Complex.ofReal_one, one_mul] using h

theorem velocity_unitCircle (s : Circle) : unitCircle.velocity s = toPlane (s * Complex.I) := by
  refine (hasDerivAt_velocity unitCircle s).unique ?_
  exact toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_circle_mul_exp s)

theorem unitCircle_sq (s : Circle) : unitCircle s 0 ^ 2 + unitCircle s 1 ^ 2 = 1 := by
  rw [unitCircle_apply, toPlane_apply_zero, toPlane_apply_one]
  have := Circle.normSq_coe s
  rw [Complex.normSq_apply] at this
  nlinarith

/-- A point of the plane at distance `1` from the origin lies on the unit circle. -/
theorem exists_unitCircle_eq {x : E²} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : ∃ s, unitCircle s = x := by
  have hn : ‖toPlane.symm x‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hx, Real.sqrt_one]
  exact ⟨⟨toPlane.symm x, mem_sphere_zero_iff_norm.2 hn⟩, toPlane.apply_symm_apply x⟩

/-- The crossings of `δ` with the unit circle are the parameters where `|δ| = 1`. -/
theorem ncard_inter_eq (δ : ClosedCurve E²) :
    {st : Circle × Circle | unitCircle st.1 = δ st.2}.ncard =
      {t : Circle | δ t 0 ^ 2 + δ t 1 ^ 2 = 1}.ncard := by
  rw [← InjOn.ncard_image (f := Prod.snd)]
  · congr 1
    ext t
    constructor
    · rintro ⟨st, hst, rfl⟩
      show _ = _
      rw [← show unitCircle st.1 = δ st.2 from hst]
      exact unitCircle_sq _
    · intro ht
      obtain ⟨s, hs⟩ := exists_unitCircle_eq ht
      exact ⟨(s, t), hs, rfl⟩
  · rintro ⟨s, t⟩ h ⟨s', t'⟩ h' htt
    simp only at htt
    subst htt
    have h'' : unitCircle s = unitCircle s' := (show unitCircle s = δ t from h).trans h'.symm
    have : s = s' := Subtype.ext (toPlane.injective h'')
    rw [this]

/-- `F(u) = |δ(e^{iu})|² - 1`. -/
def normSqSub (δ : ClosedCurve E²) (u : ℝ) : ℝ :=
  δ (Circle.exp u) 0 ^ 2 + δ (Circle.exp u) 1 ^ 2 - 1

theorem hasDerivAt_normSqSub (δ : ClosedCurve E²) (u : ℝ) :
    HasDerivAt (normSqSub δ) (2 * (δ (Circle.exp u) 0 * δ.velocity (Circle.exp u) 0 +
      δ (Circle.exp u) 1 * δ.velocity (Circle.exp u) 1)) u := by
  have hg := hasDerivAt_velocity δ (Circle.exp u)
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : E² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : E² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have hG := ((h0.pow 2).add (h1.pow 2)).sub_const 1
  rw [← sub_self u] at hG
  have hc := hG.comp_sub_const u u
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [normSqSub, Pi.add_apply, Pi.pow_apply, Function.comp_apply,
      ← Circle.exp_add, add_sub_cancel]
    rfl
  · simp only [Function.comp_def, sub_self, Circle.exp_zero, mul_one]
    simp only [Nat.cast_ofNat, Fin.isValue, PiLp.proj_apply, Nat.add_one_sub_one, pow_one]
    ring

/-- The punctured plane `ℝ² ∖ {0}`, an open subset of `ℝ²`. -/
def punctured : TopologicalSpace.Opens E² := ⟨{0}ᶜ, isOpen_compl_singleton⟩

theorem toPlane_ne_zero (s : Circle) : toPlane s ≠ 0 := fun h => by
  have := congrArg norm h
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe, norm_zero] at this
  exact one_ne_zero this

/-- The unit circle of the punctured plane, counterclockwise. -/
def puncturedCircle : ClosedCurve punctured :=
  ⟨fun s => ⟨toPlane s, toPlane_ne_zero s⟩,
    (ContMDiff.subtypeVal_comp_iff punctured _).1 unitCircle.contMDiff⟩

/-- A closed curve of the punctured plane, read in the plane. -/
def toPlaneCurve (δ : ClosedCurve punctured) : ClosedCurve E² :=
  ⟨fun s => δ s, contMDiff_subtype_val.comp δ.contMDiff⟩

theorem toPlaneCurve_puncturedCircle : toPlaneCurve puncturedCircle = unitCircle := rfl

/-- The velocity of a closed curve of the punctured plane is its velocity in the plane. -/
theorem velocity_toPlaneCurve (δ : ClosedCurve punctured) (t : Circle) :
    (toPlaneCurve δ).velocity t = δ.velocity t := by
  have hf : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => δ (t * Circle.exp u)) 0 :=
    (δ.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => (δ (t * Circle.exp u) : E²)) 0 :=
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])).comp 0 hf
  have key : (show ℝ →L[ℝ] E² from mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ => δ (t * Circle.exp u)) 0) =
      mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ => (δ (t * Circle.exp u) : E²)) 0 := by
    rw [hf.mfderiv, hg.mfderiv]
    rfl
  exact (congrArg (fun L : ℝ →L[ℝ] E² => L 1) key).symm

end ClosedCurve.Plane

namespace TwistingAlgebra

/-- `Tr([2]) = 1` on the group algebra of `H = ℤ`: `2 ≠ 0` but `2 ≡ 0` mod 2. -/
theorem Trace.apply_single_two (T : Trace fun γ : ℤ => Finsupp.single γ (1 : ℂ)) :
    T.toLinearMap (Finsupp.single 2 1) = 1 :=
  (T.apply_gen 2).trans (Set.indicator_of_mem
    (show (2 : ℤ) ∈ ((zsmulAddGroupHom (α := ℤ) 2).range : Set ℤ) from
      ⟨1, by simp only [zsmulAddGroupHom_apply, Int.zsmul_eq_mul, mul_one]⟩) _)

/-- `Tr([1]) = 0` on the group algebra of `H = ℤ`: `1 ∉ 2ℤ`. -/
theorem Trace.apply_single_one (T : Trace fun γ : ℤ => Finsupp.single γ (1 : ℂ)) :
    T.toLinearMap (Finsupp.single 1 1) = 0 :=
  (T.apply_gen 1).trans (Set.indicator_of_notMem
    (show (1 : ℤ) ∉ ((zsmulAddGroupHom (α := ℤ) 2).range : Set ℤ) by
      rintro ⟨y, hy⟩; simp only [zsmulAddGroupHom_apply, Int.zsmul_eq_mul] at hy; omega) _)

/-- The trace exists on the group algebra `ℤ →₀ ℂ` of `H = ℤ`. -/
theorem Trace.nonempty_single : Nonempty (Trace fun γ : ℤ => Finsupp.single γ (1 : ℂ)) :=
  ⟨⟨Finsupp.linearCombination ℂ (Set.indicator ((zsmulAddGroupHom (α := ℤ) 2).range : Set ℤ) 1),
    fun γ => by
      simp only [AddMonoidHom.coe_range, Finsupp.linearCombination_single, smul_eq_mul,
        one_mul]⟩⟩

/-- `Tr([0]) = 1`: the empty curve has trace `1` (degenerate case, `0 ∈ 2H`). -/
theorem Trace.apply_gen_zero {H : Type*} [AddCommGroup H] {A : Type*} [AddCommGroup A]
    [Module ℂ A] {gen : H → A} (T : Trace gen) : T.toLinearMap (gen 0) = 1 :=
  (T.apply_gen 0).trans (Set.indicator_of_mem (AddSubgroup.zero_mem _) _)

open Matrix in
/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

open Matrix in
/-- The Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The generators `[(m, n)] = i^{mn} X^m Z^n` of Marché's `A` for the torus (`X² = Z² = 1`, so
only the parities of `m, n` enter the matrix part). -/
def pauliGen (γ : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I ^ (γ.1 * γ.2) • (pauliX ^ (γ.1 % 2).toNat * pauliZ ^ (γ.2 % 2).toNat)

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, Matrix.mul_fin_two, Matrix.one_fin_two]
  norm_num

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, Matrix.mul_fin_two, Matrix.one_fin_two]
  norm_num

theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  rw [pauliX, pauliZ, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons]
  norm_num

theorem pow_emod_two_mul_pow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M * M = 1) (m m' : ℤ) :
    M ^ (m % 2).toNat * M ^ (m' % 2).toNat = M ^ ((m + m') % 2).toNat := by
  rw [Int.add_emod]
  rcases Int.emod_two_eq_zero_or_one m with h | h <;>
    rcases Int.emod_two_eq_zero_or_one m' with h' | h' <;>
    norm_num [h, h', hM]

theorem neg_one_zpow_mul_emod (n m : ℤ) :
    (-1 : ℂ) ^ (n * m) = (-1) ^ ((n % 2).toNat * (m % 2).toNat) := by
  rcases Int.emod_two_eq_zero_or_one n with h | h <;>
    rcases Int.emod_two_eq_zero_or_one m with h' | h'
  all_goals norm_num [h, h']
  all_goals first
    | exact (Int.even_mul.2 (Or.inl (Int.even_iff.2 h))).neg_one_zpow
    | exact (Int.even_mul.2 (Or.inr (Int.even_iff.2 h'))).neg_one_zpow
    | exact (Int.odd_mul.2 ⟨Int.odd_iff.2 h, Int.odd_iff.2 h'⟩).neg_one_zpow

theorem pauliZ_pow_mul_pauliX_pow (n m : ℤ) :
    pauliZ ^ (n % 2).toNat * pauliX ^ (m % 2).toNat =
      (-1 : ℂ) ^ (n * m) • (pauliX ^ (m % 2).toNat * pauliZ ^ (n % 2).toNat) := by
  rw [neg_one_zpow_mul_emod]
  rcases Int.emod_two_eq_zero_or_one n with h | h <;>
    rcases Int.emod_two_eq_zero_or_one m with h' | h' <;>
    norm_num [h, h', pauliZ_mul_pauliX]

theorem I_zpow_two_mul (k : ℤ) : Complex.I ^ (2 * k) = (-1) ^ k := by
  rw [zpow_mul, zpow_two, Complex.I_mul_I]

/-- Relation (1) of Marché's Definition 3.1 for `ω = det`: `[γ][δ] = i^{-ω(γ, δ)} [γ + δ]`. -/
theorem pauliGen_mul (γ δ : ℤ × ℤ) :
    pauliGen γ * pauliGen δ = Complex.I ^ (-(γ.1 * δ.2 - γ.2 * δ.1)) • pauliGen (γ + δ) := by
  obtain ⟨m, n⟩ := γ
  obtain ⟨m', n'⟩ := δ
  have hcore : pauliX ^ (m % 2).toNat * pauliZ ^ (n % 2).toNat *
      (pauliX ^ (m' % 2).toNat * pauliZ ^ (n' % 2).toNat) =
      (-1 : ℂ) ^ (n * m') • (pauliX ^ ((m + m') % 2).toNat * pauliZ ^ ((n + n') % 2).toNat) := by
    rw [← pow_emod_two_mul_pow pauliX_mul_self, ← pow_emod_two_mul_pow pauliZ_mul_self,
      mul_assoc, ← mul_assoc (pauliZ ^ _), pauliZ_pow_mul_pauliX_pow, smul_mul_assoc,
      mul_smul_comm, mul_assoc, mul_assoc]
  simp only [pauliGen, Prod.mk_add_mk, smul_mul_assoc, mul_smul_comm, hcore, smul_smul]
  congr 1
  rw [← I_zpow_two_mul, ← zpow_add₀ Complex.I_ne_zero, ← zpow_add₀ Complex.I_ne_zero,
    ← zpow_add₀ Complex.I_ne_zero]
  ring_nf

/-- Relation (1) of Marché's Definition 3.1: `[γ]² = 1`. -/
theorem pauliGen_mul_self (γ : ℤ × ℤ) : pauliGen γ * pauliGen γ = 1 := by
  rw [pauliGen_mul, mul_comm γ.1, sub_self, neg_zero, zpow_zero, one_smul]
  obtain ⟨m, n⟩ := γ
  have hm : (m + m) % 2 = 0 := by omega
  have hn : (n + n) % 2 = 0 := by omega
  have h4 : (m + m) * (n + n) = 2 * (2 * (m * n)) := by ring
  simp only [pauliGen, Prod.mk_add_mk, hm, hn, h4, I_zpow_two_mul, Int.toNat_zero, pow_zero,
    mul_one]
  rw [(even_two_mul (m * n)).neg_one_zpow, one_smul]

/-- Marché's trace on his `A` for the torus: `Tr = ½ trace` on the Pauli algebra,
`Tr([(m, n)]) = 1` if `m, n` are even and `0` otherwise. -/
def pauliTrace : Trace pauliGen where
  toLinearMap := (1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ
  apply_gen γ := by
    obtain ⟨m, n⟩ := γ
    have hmem : (m, n) ∈ ((zsmulAddGroupHom (α := ℤ × ℤ) 2).range : Set (ℤ × ℤ)) ↔
        m % 2 = 0 ∧ n % 2 = 0 := by
      constructor
      · rintro ⟨⟨a, b⟩, hab⟩
        simp only [zsmulAddGroupHom_apply, Prod.smul_mk, Int.zsmul_eq_mul, Prod.mk.injEq] at hab
        omega
      · rintro ⟨hm, hn⟩
        refine ⟨(m / 2, n / 2), ?_⟩
        simp only [zsmulAddGroupHom_apply, Prod.smul_mk, Int.zsmul_eq_mul, Prod.mk.injEq]
        omega
    classical
    rw [Set.indicator_apply]
    simp only [hmem, Pi.one_apply, LinearMap.smul_apply, Matrix.traceLinearMap_apply, pauliGen,
      Matrix.trace_smul, smul_eq_mul]
    rcases Int.emod_two_eq_zero_or_one m with h | h <;>
      rcases Int.emod_two_eq_zero_or_one n with h' | h'
    · obtain ⟨a, rfl⟩ := Int.even_iff.2 h
      obtain ⟨b, rfl⟩ := Int.even_iff.2 h'
      rw [if_pos ⟨h, h'⟩, show (a + a) * (b + b) = 2 * (2 * (a * b)) by ring, I_zpow_two_mul,
        (even_two_mul (a * b)).neg_one_zpow, h, h']
      norm_num
    all_goals
      rw [if_neg (by omega), h, h']
      norm_num [pauliX, pauliZ, Matrix.trace_fin_two, Matrix.mul_fin_two]

/-- The Pauli model's trace is half the matrix trace. -/
theorem pauliTrace_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliTrace.toLinearMap M = M.trace / 2 := by
  show (1 / 2 : ℂ) • M.trace = M.trace / 2
  rw [smul_eq_mul, one_div, inv_mul_eq_div]

end TwistingAlgebra

namespace FlatConnection

variable {o : HQFT.ManifoldOrientation (𝓡 2) S}

/-- A collar's core `Φ(S¹ × {0})` and far edge `Φ(S¹ × {1})` are disjoint. -/
theorem CurveCollar.core_ne_farEdge (Φ : CurveCollar o) (t t' : Circle) :
    Φ.toFun (t, 0) ≠ Φ.toFun (t', 1) := fun h => by
  have := Φ.injOn ⟨trivial, left_mem_Icc.2 zero_le_one⟩ ⟨trivial, right_mem_Icc.2 zero_le_one⟩ h
  simp only [Prod.mk.injEq, zero_ne_one, and_false] at this

/-- Non-instance: a collar positive for `o` is not a collar for the reversed orientation. -/
theorem CurveCollar.toFun_ne_of_reverse (Φ : CurveCollar o) (Ψ : CurveCollar o.reverse) :
    Φ.toFun ≠ Ψ.toFun := by
  intro h
  have h1 := Φ.positive 1 0 ⟨le_rfl, zero_le_one⟩
  have h2 := Ψ.positive 1 0 ⟨le_rfl, zero_le_one⟩
  rw [← h] at h2
  simp only [HQFT.ManifoldOrientation.reverse, Units.val_neg, Int.cast_neg, neg_mul] at h1 h2
  linarith

/-- A bump profile integrates to `1` over `[0, 1]`. -/
theorem BumpProfile.intervalIntegral_zero_one (ϕ : BumpProfile) :
    ∫ r in (0 : ℝ)..1, ϕ.toFun r = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero, ϕ.integral_eq_one]
  intro x hx
  by_contra h
  exact hx (ϕ.support_subset h)

/-- Bump profiles exist: the normalised smooth bump centred at `1/2` of radius `1/2`. -/
theorem BumpProfile.nonempty : Nonempty BumpProfile := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f.normed MeasureTheory.volume, f.contDiff_normed, ?_, f.integral_normed⟩⟩
  rw [f.support_normed_eq]
  intro x hx
  have hr : f.rOut = 1 / 2 := rfl
  rw [Metric.mem_ball, Real.dist_eq, hr, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- The rotation of `q` is `x ↦ q x q̄`. -/
theorem rot_apply (q x : ℍ[ℝ]) : (rotℍ q) x = q * (x * star q) := rfl

/-- `x ↦ q x q̄` for `q = z ∈ ℂ ⊂ ℍ` rotates the `(j, k)`-plane by `2 arg z` (scaled by `|z|²`). -/
theorem rot_coeComplex_apply (z : ℂ) (x : ℍ[ℝ]) :
    ((rotℍ (z : ℍ[ℝ])) x).imJ = (z.re ^ 2 - z.im ^ 2) * x.imJ - 2 * z.re * z.im * x.imK ∧
      ((rotℍ (z : ℍ[ℝ])) x).imK = 2 * z.re * z.im * x.imJ + (z.re ^ 2 - z.im ^ 2) * x.imK := by
  rw [rot_apply]
  constructor <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex] <;> ring

/-- Where `∫_0^s ϕ = 1/4`, `g_γ = exp(iπ/4)` is the quarter turn about `i`: `j ↦ k`, `k ↦ -j`. -/
theorem curveGauge_apply_of_integral_eq_quarter (Φ : CurveCollar o) (ϕ : BumpProfile)
    (t : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : ∫ r in (0 : ℝ)..s, ϕ.toFun r = 1 / 4)
    (x : ℍ[ℝ]) : (curveGauge Φ ϕ (Φ.toFun (t, s)) x).imJ = -x.imK ∧
      (curveGauge Φ ϕ (Φ.toFun (t, s)) x).imK = x.imJ := by
  have h : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ.toFun p = Φ.toFun (t, s) :=
    ⟨(t, s), ⟨trivial, hs⟩, rfl⟩
  have heq : Classical.choose h = (t, s) :=
    Φ.injOn (Classical.choose_spec h).1 ⟨trivial, hs⟩ (Classical.choose_spec h).2
  rw [curveGauge, dif_pos h]
  simp only [heq, hq]
  obtain ⟨h1, h2⟩ := rot_coeComplex_apply (Complex.exp (π * ((1 / 4 : ℝ) : ℂ) * Complex.I)) x
  have hre : (Complex.exp (π * ((1 / 4 : ℝ) : ℂ) * Complex.I)).re = √2 / 2 := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, show π * (1 / 4 : ℝ) = π / 4 by ring,
      Real.cos_pi_div_four]
  have him : (Complex.exp (π * ((1 / 4 : ℝ) : ℂ) * Complex.I)).im = √2 / 2 := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im, show π * (1 / 4 : ℝ) = π / 4 by ring,
      Real.sin_pi_div_four]
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hre, him] at h1 h2
  exact ⟨h1.trans (by linear_combination (-x.imK / 2) * h22),
    h2.trans (by linear_combination (x.imJ / 2) * h22)⟩

/-- On the far edge `s = 1` of the collar, `g_γ = exp(iπ) = -1`, the identity of `SO(3)`. -/
theorem curveGauge_apply_farEdge (Φ : CurveCollar o) (ϕ : BumpProfile) (t : Circle) :
    curveGauge Φ ϕ (Φ.toFun (t, 1)) = ContinuousLinearMap.id ℝ ℍ[ℝ] := by
  have h : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ.toFun p = Φ.toFun (t, 1) :=
    ⟨(t, 1), ⟨trivial, zero_le_one, le_rfl⟩, rfl⟩
  have heq : Classical.choose h = (t, 1) :=
    Φ.injOn (Classical.choose_spec h).1 ⟨trivial, zero_le_one, le_rfl⟩ (Classical.choose_spec h).2
  rw [curveGauge, dif_pos h]
  simp only [heq, ϕ.intervalIntegral_zero_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
  refine ContinuousLinearMap.ext fun x => ?_
  show ((-1 : ℂ) : ℍ[ℝ]) * (x * star ((-1 : ℂ) : ℍ[ℝ])) = x
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im] <;> ring

/-- Off the collar, `g_γ = 1`: `g_γ(x) = id` for `x ∉ Φ(S¹ × [0, 1])`. -/
theorem curveGauge_of_notMem (Φ : CurveCollar o) (ϕ : BumpProfile) {x : S}
    (hx : x ∉ Φ.toFun '' ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1)) :
    curveGauge Φ ϕ x = ContinuousLinearMap.id ℝ ℍ[ℝ] := by
  rw [curveGauge, dif_neg]
  rintro ⟨p, hp, rfl⟩
  exact hx ⟨p, hp, rfl⟩

/-- On the core `γ = Φ(S¹ × {0})`, `g_γ = exp(0) = 1`. -/
theorem curveGauge_apply_core (Φ : CurveCollar o) (ϕ : BumpProfile) (t : Circle) :
    curveGauge Φ ϕ (Φ.toFun (t, 0)) = ContinuousLinearMap.id ℝ ℍ[ℝ] := by
  have h : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ.toFun p = Φ.toFun (t, 0) :=
    ⟨(t, 0), ⟨trivial, le_rfl, zero_le_one⟩, rfl⟩
  have heq : Classical.choose h = (t, 0) :=
    Φ.injOn (Classical.choose_spec h).1 ⟨trivial, le_rfl, zero_le_one⟩ (Classical.choose_spec h).2
  rw [curveGauge, dif_pos h]
  simp only [heq, intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero]
  refine ContinuousLinearMap.ext fun x => ?_
  show ((1 : ℂ) : ℍ[ℝ]) * (x * star ((1 : ℂ) : ℍ[ℝ])) = x
  simp only [Quaternion.coeComplex_one, star_one, mul_one, one_mul]

/-- `ρ(γ) = 1` forces `θ([ρ]) = 0` (`tr ρ(γ) = 2 = 2 cos 0`). -/
theorem traceAngleFunction_eq_zero_of_apply_eq_one {Γ : Type*} [Group Γ] (a : Γ)
    (ρ : Γ →* unitary ℍ[ℝ]) (h : ρ a = 1) :
    traceAngleFunction (ConjClasses.mk a) (CharacterVariety.repClass ρ) = 0 := by
  show Real.arccos ((ρ a : ℍ[ℝ])).re / π = 0
  rw [h]
  simp only [OneMemClass.coe_one, Quaternion.re_one, Real.arccos_one, zero_div]

end FlatConnection

namespace AliasAgreement.RootsOfUnity

/-- The source's set `U` of roots of unity of order `2N`, `N ≥ 3` odd, agrees with the library's
`SO3Evaluation.points`, read through Mathlib's `orderOf`: a complex number lies in it iff its
order is `2N` for some odd `N ≥ 3`. -/
theorem points_agreement (A : ℂ) :
    A ∈ SO3Evaluation.points ↔ ∃ N : ℕ, Odd N ∧ 3 ≤ N ∧ orderOf A = 2 * N := by
  constructor
  · rintro ⟨N, hN, h3, hA⟩
    exact ⟨N, hN, h3, hA.eq_orderOf.symm⟩
  · rintro ⟨N, hN, h3, hA⟩
    exact ⟨N, hN, h3, hA ▸ IsPrimitiveRoot.orderOf A⟩

end AliasAgreement.RootsOfUnity

namespace AliasAgreement.GermSpace

/-- The source's `C^U_{a.e.}` agrees with the library's `SO3Evaluation.AEFunctions`, Mathlib's
germs along the cofinite filter on `U`: two functions on `U` give the same element iff they
differ at finitely many points only, and multiplication by `SO3Evaluation.ratFunc R` is, by
unfolding, `(R · f)(ζ) = R(ζ) f(ζ)`. -/
theorem aeFunctions_agreement (f g : SO3Evaluation.points → ℂ) (R : RatFunc ℚ) :
    ((f : SO3Evaluation.AEFunctions) = (g : SO3Evaluation.AEFunctions) ↔
        {ζ | f ζ ≠ g ζ}.Finite) ∧
      SO3Evaluation.ratFunc R * (f : SO3Evaluation.AEFunctions) =
        ((fun ζ : SO3Evaluation.points => R.eval (algebraMap ℚ ℂ) (ζ : ℂ) * f ζ) :
          SO3Evaluation.AEFunctions) := by
  refine ⟨?_, rfl⟩
  rw [Filter.Germ.coe_eq, Filter.EventuallyEq, Filter.eventually_cofinite]

end AliasAgreement.GermSpace

namespace AliasAgreement.TraceAngle

/-- The source's trace-angle function `θ` agrees with the library's
`FlatConnection.traceAngleFunction` on `SU(2) = unitary ℍ[ℝ]` (where `tr = 2 Re`): its value at
`[ρ]` on the class of `a` is the unique `t ∈ [0, 1]` with `tr ρ(a) = 2 cos(π t)`. -/
theorem traceAngle_agreement {Γ : Type*} [Group Γ] (a : Γ) (ρ : Γ →* unitary ℍ[ℝ])
    (t : ℝ) :
    FlatConnection.traceAngleFunction (ConjClasses.mk a) (CharacterVariety.repClass ρ) = t ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * ((ρ a : ℍ[ℝ])).re = 2 * Real.cos (π * t) := by
  show Real.arccos ((ρ a : ℍ[ℝ])).re / π = t ↔ _
  have hu := congrArg (fun q : ℍ[ℝ] => q.re) (Unitary.mul_star_self_of_mem (ρ a).prop)
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_one] at hu
  have hx : ((ρ a : ℍ[ℝ])).re * ((ρ a : ℍ[ℝ])).re ≤ 1 := by
    nlinarith [mul_self_nonneg ((ρ a : ℍ[ℝ])).imI, mul_self_nonneg ((ρ a : ℍ[ℝ])).imJ,
      mul_self_nonneg ((ρ a : ℍ[ℝ])).imK]
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hx)
  constructor
  · rintro rfl
    refine ⟨⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, ?_⟩
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos h1 h2]
  · rintro ⟨⟨ht0, ht1⟩, hc⟩
    have hc' : ((ρ a : ℍ[ℝ])).re = Real.cos (π * t) := by linarith
    rw [hc', Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]

end AliasAgreement.TraceAngle

namespace AliasAgreement.BraKet

/-- Mathlib's `inner`, proposed for `⟨Z(M+)|Z(M-)⟩`: on `ℂ^ι` it is the bra-ket
`Σ_i conj(x_i) y_i`, conjugate-linear in the bra. -/
theorem braKet_agreement {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = ∑ i, (starRingEnd ℂ) (x i) * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply']

end AliasAgreement.BraKet

namespace FlatConnection

variable {o : HQFT.ManifoldOrientation (𝓡 2) S}

/-- `curveGauge` does not read a collar off `S¹ × [0, 1]`: collars agreeing on `S¹ × [0, 1]` give
the same gauge transformation `g_γ`.
Catalogue: qt-con-the-gauge-transformation-g-attached-to-an-oriented-curve. -/
theorem curveGauge_congr_of_eqOn (Φ Ψ : CurveCollar o) (ϕ : BumpProfile)
    (h : EqOn Φ.toFun Ψ.toFun ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1)) :
    curveGauge Φ ϕ = curveGauge Ψ ϕ := by
  funext x
  by_cases hx : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Φ.toFun p = x
  · have hy : ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Ψ.toFun p = x :=
      let ⟨p, hp, hpx⟩ := hx
      ⟨p, hp, (h hp).symm.trans hpx⟩
    have heq : Classical.choose hx = Classical.choose hy :=
      Ψ.injOn (Classical.choose_spec hx).1 (Classical.choose_spec hy).1
        ((h (Classical.choose_spec hx).1).symm.trans
          ((Classical.choose_spec hx).2.trans (Classical.choose_spec hy).2.symm))
    rw [curveGauge, curveGauge, dif_pos hx, dif_pos hy]
    simp only [heq]
  · have hy : ¬ ∃ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Ψ.toFun p = x :=
      fun ⟨p, hp, hpx⟩ => hx ⟨p, hp, (h hp).trans hpx⟩
    rw [curveGauge, curveGauge, dif_neg hx, dif_neg hy]

end FlatConnection
