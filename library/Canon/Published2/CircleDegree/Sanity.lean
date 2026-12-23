/-
Tests for `Canon.Published2.CircleDegree`.
-/
import Canon.Lemmas.Links2.SimpleZeros
import Canon.Published2.CircleDegree
import Canon.Topology.CircleMapDegree.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Tests for the degree modulo two of a map of the circle

* The sign is the parity of the number of points that go to a regular value.
* Along a lift of a loop of period one to the line it is the parity of the number of turns.
* The power map with exponent `n` has the sign `(-1) ^ n`; the identity has the sign `-1`, a
  constant map and the squaring map have the sign `1`.
* Homotopic maps have the same sign.  Signs multiply when maps are multiplied, and a composite is
  odd exactly when both maps are.
-/

namespace Published2.CircleDegree.Sanity

open Published2.CircleDegree Real Set

variable {f g : C(Circle, Circle)}

/-- The sign is `1` exactly when the degree is even. -/
theorem sign_eq_one_iff : sign f = 1 ↔ Even (Circle.mapDegree f) :=
  Int.negOnePow_eq_one_iff _

/-- The sign is `-1` exactly when the degree is odd. -/
theorem sign_eq_neg_one_iff : sign f = -1 ↔ Odd (Circle.mapDegree f) :=
  Int.negOnePow_eq_neg_one_iff _

/-- The sign of the power map with exponent `n` is `(-1) ^ n`. -/
theorem sign_zpow (n : ℤ) : sign ⟨fun z : Circle => z ^ n, continuous_zpow n⟩ = (-1) ^ n := by
  rw [sign, Circle.mapDegree_zpow, Int.negOnePow_def]

/-- The identity map is odd. -/
theorem sign_id : sign (ContinuousMap.id Circle) = -1 := by
  rw [sign, Circle.mapDegree_id, Int.negOnePow_one]

/-- A constant map is even. -/
theorem sign_const (c : Circle) : sign (ContinuousMap.const Circle c) = 1 := by
  rw [sign, Circle.mapDegree_const, Int.negOnePow_zero]

/-- The squaring map is even although it is not null-homotopic. -/
theorem sign_sq : sign ⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ = 1 ∧
    ¬ (⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ : C(Circle, Circle)).Nullhomotopic := by
  refine ⟨by rw [sign_zpow]; rfl, fun h => ?_⟩
  have := Circle.mapDegree_eq_zero_iff_nullhomotopic.2 h
  rw [Circle.mapDegree_zpow] at this
  exact absurd this (by decide)

/-- Homotopic maps have the same sign. -/
theorem sign_eq_of_homotopic (h : f.Homotopic g) : sign f = sign g := by
  rw [sign, sign, Circle.mapDegree_eq_of_homotopic h]

/-- The sign of the pointwise product of two maps is the product of their signs. -/
theorem sign_mul : sign (f * g) = sign f * sign g := by
  rw [sign, sign, sign, ← Int.negOnePow_add, ← Circle.mapDegree_mul]
  rfl

/-- A composite is odd exactly when both maps are odd. -/
theorem sign_comp : sign (f.comp g) = -1 ↔ sign f = -1 ∧ sign g = -1 := by
  rw [sign_eq_neg_one_iff, sign_eq_neg_one_iff, sign_eq_neg_one_iff, Circle.mapDegree_comp,
    Int.odd_mul]

/-- **Loops of period one.**  If a continuous function `F` on the line lifts the loop
`t ↦ f (exp (2πit))` and grows by `d` full turns over a period, then the sign is `(-1) ^ d`. -/
theorem sign_eq_of_lift {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp (2 * π * t))) {d : ℤ} {t : ℝ}
    (hd : F (t + 1) = F t + d * (2 * π)) : sign f = (-1) ^ d := by
  have h₀ : 2 * π ≠ 0 := by positivity
  have := Circle.mapDegree_eq_of_lift (f := f) (F := fun t => F (t / (2 * π)))
    (hF.comp (continuous_id.div_const _)) (fun t => by rw [h, mul_div_cancel₀ _ h₀]) (d := d)
    (t := 2 * π * t) (by
      rw [add_div, div_self h₀, mul_div_cancel_left₀ _ h₀, hd])
  rw [sign, this, Int.negOnePow_def]

/-- **Points over a regular value.**  Let `F` be a lift of `f` to the line whose derivative is not
zero at the points that go to `y`.  Then the sign of `f` is the parity of the number of points of
the circle that `f` sends to `y`. -/
theorem sign_eq_card {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) {y : Circle} (s : Finset Circle)
    (hs : ∀ z, z ∈ s ↔ f z = y)
    (hy : ∀ t, f (Circle.exp t) = y → ∃ F', HasDerivAt F F' t ∧ F' ≠ 0) :
    sign f = (-1) ^ s.card := by
  have hπ := pi_pos
  have hT : 0 < 2 * π := by positivity
  -- a point `a` of the line that does not go to `y`
  obtain ⟨z, hz⟩ : ∃ z, z ∉ s := by
    by_contra! hall
    exact Ioc_infinite (show -π < π by linarith)
      ((s.finite_toSet.image fun z : Circle => Complex.arg z).subset fun t ht =>
        ⟨Circle.exp t, hall _, Circle.arg_exp ht.1 ht.2⟩)
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  rw [hs] at hz
  -- the number of turns
  obtain ⟨d, hd⟩ : ∃ d : ℤ, F (a + 2 * π) = F a + d * (2 * π) := by
    rw [← Circle.exp_eq_exp, h, h, Circle.exp_add_two_pi]
  have hdeg : sign f = (-1) ^ d := by
    rw [sign, Circle.mapDegree_eq_of_lift hF h hd, Int.negOnePow_def]
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
  -- the points that go to `y` are the zeros of `g`
  set g : ℝ → ℝ := fun t => sin ((F t - θ) / 2) with hg
  have hzero (t : ℝ) : g t = 0 ↔ f (Circle.exp t) = Circle.exp θ := by
    rw [← h, Circle.exp_eq_exp, hg]
    simp only [sin_eq_zero_iff]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩
  have hga : g a ≠ 0 := fun h' => hz ((hzero a).1 h')
  have hgb : g (a + 2 * π) = (-1) ^ d * g a := by
    simp only [hg, hd]
    rw [show (F a + d * (2 * π) - θ) / 2 = (F a - θ) / 2 + d * π by ring, sin_add_int_mul_pi]
  have hsign : (-1 : ℝ) ^ d ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hmod (z : Circle) : Circle.exp (toIcoMod hT a (Complex.arg z)) = z := by
    rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  have hinj : Function.Injective fun z : Circle => toIcoMod hT a (Complex.arg z) :=
    fun z w hzw => by rw [← hmod z, ← hmod w]; exact congrArg Circle.exp hzw
  have key := SimpleZeros.even_card_iff (g := g) (a := a) (b := a + 2 * π) (by linarith)
    (by fun_prop) hga (by rw [hgb]; exact mul_ne_zero hsign hga)
    (s.image fun z : Circle => toIcoMod hT a (Complex.arg z)) (fun t => ?_) (fun t ht => ?_)
  · rw [Finset.card_image_of_injective _ hinj, hgb] at key
    have hsq : 0 < g a * g a := mul_self_pos.2 hga
    rw [hdeg]
    rcases Int.even_or_odd d with hd' | hd'
    · rw [hd'.neg_one_zpow] at key ⊢
      rw [(key.2 (by rwa [one_mul])).neg_one_pow]
    · rw [hd'.neg_one_zpow] at key ⊢
      rw [(Nat.not_even_iff_odd.1 fun h => by have := key.1 h; nlinarith).neg_one_pow]
  · rw [Finset.mem_image, hzero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico hT a _), by rw [hmod, ← hs]; exact hz⟩
    · rintro ⟨⟨hat, hta⟩, ht⟩
      have hta' : t < a + 2 * π := lt_of_le_of_ne hta fun h' => hz (by
        rw [h', Circle.exp_add_two_pi] at ht; exact ht)
      refine ⟨Circle.exp t, (hs _).2 ht, ?_⟩
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      exact (toIcoMod_eq_iff hT).2 ⟨⟨hat, hta'⟩, n, by rw [hn, zsmul_eq_mul]⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨F', hF', hF'₀⟩ := hy _ (by rw [hmod, ← hs]; exact hz)
    have h₀ : sin ((F (toIcoMod hT a (Complex.arg z)) - θ) / 2) = 0 :=
      (hzero _).2 (by rw [hmod, ← hs]; exact hz)
    refine ⟨_, ((hF'.sub_const θ).div_const 2).sin, mul_ne_zero (fun h' => ?_) (by simpa)⟩
    have := sin_sq_add_cos_sq ((F (toIcoMod hT a (Complex.arg z)) - θ) / 2)
    rw [h₀, h'] at this
    norm_num at this

end Published2.CircleDegree.Sanity
