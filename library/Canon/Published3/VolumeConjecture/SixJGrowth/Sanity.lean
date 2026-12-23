import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.VolumeConjecture.BorromeanGrowth
import Canon.Published3.VolumeConjecture.SixJGrowth

/-!
# Tests for the growth rate of the quantum 6j-symbols

At `q = exp(2πi/r)`, `r` odd, the parts are the growth rates of the expressions in quantum
factorials for which the source introduces them:

* `tendsto_log_triangleCoefficient`: the triangle coefficients of the quantum `6j`-symbols;
* `tendsto_log_summand`: the summands of the quantum `6j`-symbols.

The growth rates for equal angles `π` and `4π / 3` are the volumes of the regular ideal octahedron
and of the regular ideal tetrahedron. A quantum `6j`-symbol with a zero is elementary, and its
growth rate vanishes. The growth rate has the symmetries of the tetrahedron.
-/

namespace Published3.SixJGrowthSanity

open Filter Hyperbolic Real Topology VolumeConjecture

/-! ### Growth of the quantum factorials -/

/-- The absolute value of the quantum factorial `{n}!` at `q = exp(2πi/r)`, the product of the
numbers `|q^k - q^(-k)|` for `1 ≤ k ≤ n`. -/
noncomputable def absFactorial (r n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, |2 * sin (((k : ℝ) + 1) * (2 * π / r))|

/-- No factor of a quantum factorial `{n}!` with `n < r` vanishes. -/
theorem two_mul_sin_ne_zero {m k : ℕ} (hk : k + 1 < 2 * m + 1) :
    2 * sin (((k : ℝ) + 1) * (2 * π / (2 * m + 1 : ℕ))) ≠ 0 := by
  refine mul_ne_zero two_ne_zero fun h => ?_
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h
  have hr : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (j : ℝ) * (2 * m + 1 : ℕ) = 2 * (k + 1) := by
    have : (j : ℝ) * (2 * m + 1 : ℕ) * π = 2 * (k + 1) * π := by
      rw [mul_right_comm, hj]; field_simp
    exact mul_right_cancel₀ pi_ne_zero this
  have h2 : j * (2 * m + 1 : ℕ) = 2 * ((k : ℤ) + 1) := by exact_mod_cast h1
  have hdvd : ((2 * m + 1 : ℕ) : ℤ) ∣ (k : ℤ) + 1 := by
    refine IsCoprime.dvd_of_dvd_mul_left (y := 2) ⟨1, -m, by push_cast; ring⟩ ⟨j, ?_⟩
    rw [← h2, mul_comm]
  have := Int.le_of_dvd (by positivity) hdvd
  omega

/-- A quantum factorial `{n}!` with `n < r` is not zero. -/
theorem absFactorial_pos {m n : ℕ} (hn : n < 2 * m + 1) : 0 < absFactorial (2 * m + 1) n :=
  Finset.prod_pos fun k hk =>
    abs_pos.2 (two_mul_sin_ne_zero (by have := Finset.mem_range.1 hk; omega))

/-- The growth rate of the quantum factorials is minus the Lobachevsky function. -/
theorem tendsto_log_absFactorial {n : ℕ → ℕ} (hn : ∀ᶠ m in atTop, n m < 2 * m + 1) {x : ℝ}
    (hx : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * n m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * log (absFactorial (2 * m + 1) (n m))) atTop
      (𝓝 (-lobachevsky x)) := by
  have h1 : Tendsto (fun m : ℕ => -lobachevsky (2 * π / (2 * m + 1 : ℕ) * n m)) atTop
      (𝓝 (-lobachevsky x)) :=
    ((FigureEightLongitude.continuous_lobachevsky.tendsto x).comp hx).neg
  have hodd : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id)
  have h2 : Tendsto (fun m : ℕ => 64 * π * (log (2 * m + 1 : ℕ) / (2 * m + 1 : ℕ))) atTop
      (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hodd
    simpa [Function.comp_def] using this.const_mul (64 * π)
  have h3 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * log (absFactorial (2 * m + 1) (n m)) -
      -lobachevsky (2 * π / (2 * m + 1 : ℕ) * n m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hn, eventually_ge_atTop 1] with m hm hm1
    have hr : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
    have hlog : log (absFactorial (2 * m + 1) (n m)) = oddRootLogFactorial (2 * m + 1) (n m) := by
      rw [absFactorial, log_prod fun k hk => abs_ne_zero.2 (two_mul_sin_ne_zero
        (by have := Finset.mem_range.1 hk; omega))]
      rfl
    have key := abs_oddRootLogFactorial_add_le (r := 2 * m + 1) ⟨m, rfl⟩ (by omega) hm
    have e : 2 * π / (2 * m + 1 : ℕ) * log (absFactorial (2 * m + 1) (n m)) -
        -lobachevsky (2 * π / (2 * m + 1 : ℕ) * n m) = 2 * π / (2 * m + 1 : ℕ) *
        (oddRootLogFactorial (2 * m + 1) (n m) +
          (2 * m + 1 : ℕ) / (2 * π) * lobachevsky (n m * (2 * π / (2 * m + 1 : ℕ)))) := by
      rw [hlog, mul_comm (n m : ℝ)]
      field_simp
      ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left key (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  simpa using h3.add h1

/-- A bounded change of a colour does not change its angle. -/
theorem tendsto_mul_of_abs_sub_le {a b : ℕ → ℕ} {x C : ℝ} (h : ∀ᶠ m in atTop, |(a m : ℝ) - b m| ≤ C)
    (ha : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * a m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * b m) atTop (𝓝 x) := by
  have hodd : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id)
  have h0 : Tendsto (fun m : ℕ => 2 * π * C / (2 * m + 1 : ℕ)) atTop (𝓝 0) :=
    hodd.const_div_atTop _
  have h1 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * ((a m : ℝ) - b m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h] with m hm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
    gcongr
  simpa [mul_sub] using ha.sub h1

/-- The angle of half a colour, rounded down, is half the angle. -/
theorem tendsto_half {a : ℕ → ℕ} {x : ℝ}
    (ha : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * a m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (a m / 2 : ℕ)) atTop (𝓝 (x / 2)) := by
  have h := tendsto_mul_of_abs_sub_le (b := fun m => 2 * (a m / 2)) (C := 1)
    (Eventually.of_forall fun m => ?_) ha
  · refine (h.div_const 2).congr fun m => ?_
    push_cast
    ring
  · have h1 : 2 * (a m / 2) ≤ a m := by omega
    have h2 : a m ≤ 2 * (a m / 2) + 1 := by omega
    have h1' : ((2 * (a m / 2) : ℕ) : ℝ) ≤ a m := by exact_mod_cast h1
    have h2' : (a m : ℝ) ≤ (2 * (a m / 2) : ℕ) + 1 := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith

/-- The angle of a difference of colours is the difference of the angles. -/
theorem tendsto_tsub {a b : ℕ → ℕ} {x y : ℝ} (h : ∀ᶠ m in atTop, b m ≤ a m)
    (ha : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * a m) atTop (𝓝 x))
    (hb : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * b m) atTop (𝓝 y)) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (a m - b m : ℕ)) atTop (𝓝 (x - y)) := by
  refine (ha.sub hb).congr' ?_
  filter_upwards [h] with m hm
  rw [Nat.cast_sub hm, mul_sub]

/-- **Triangle coefficients.** For colours `a = x + y`, `b = x + z` and `c = y + z` with the
angles `α`, `β` and `γ`, the coefficient `Δ(a, b, c)`, whose square is
`ζ {x}! {y}! {z}! / {x + y + z + 1}!` up to sign with `ζ = |{1}|`, grows at the rate
`ν(α, β, γ)`. -/
theorem tendsto_log_triangleCoefficient {x y z : ℕ → ℕ} {α β γ : ℝ}
    (h : ∀ᶠ m in atTop, x m + y m + z m + 1 < 2 * m + 1)
    (ha : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (x m + y m : ℕ)) atTop (𝓝 α))
    (hb : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (x m + z m : ℕ)) atTop (𝓝 β))
    (hc : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (y m + z m : ℕ)) atTop (𝓝 γ)) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * log √(absFactorial (2 * m + 1) 1 *
      absFactorial (2 * m + 1) (x m) * absFactorial (2 * m + 1) (y m) *
      absFactorial (2 * m + 1) (z m) / absFactorial (2 * m + 1) (x m + y m + z m + 1))) atTop
      (𝓝 (trianglePhase α β γ)) := by
  have hx : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * x m) atTop (𝓝 ((α + β - γ) / 2)) := by
    refine (((ha.add hb).sub hc).div_const 2).congr fun m => ?_
    push_cast; ring
  have hy : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * y m) atTop (𝓝 ((α - β + γ) / 2)) := by
    refine (((ha.sub hb).add hc).div_const 2).congr fun m => ?_
    push_cast; ring
  have hz : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * z m) atTop (𝓝 ((-α + β + γ) / 2)) := by
    refine (((ha.neg.add hb).add hc).div_const 2).congr fun m => ?_
    push_cast; ring
  have hs : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (x m + y m + z m + 1 : ℕ)) atTop
      (𝓝 ((α + β + γ) / 2)) := by
    refine tendsto_mul_of_abs_sub_le (a := fun m => x m + y m + z m) (C := 1)
      (Eventually.of_forall fun m => by push_cast; rw [abs_le]; constructor <;> linarith) ?_
    refine (((ha.add hb).add hc).div_const 2).congr fun m => ?_
    push_cast; ring
  have h0 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (1 : ℕ)) atTop (𝓝 0) := by
    refine tendsto_mul_of_abs_sub_le (a := fun _ => 0) (b := fun _ => 1) (C := 1) ?_ ?_ <;> simp
  have e1 := tendsto_log_absFactorial (n := fun _ => 1)
    (by filter_upwards [eventually_ge_atTop 1] with m hm; omega) h0
  have ex := tendsto_log_absFactorial (h.mono fun m hm => by omega) hx
  have ey := tendsto_log_absFactorial (h.mono fun m hm => by omega) hy
  have ez := tendsto_log_absFactorial (h.mono fun m hm => by omega) hz
  have es := tendsto_log_absFactorial h hs
  have := ((((e1.add ex).add ey).add ez).sub es).div_const 2
  rw [lobachevsky_zero] at this
  refine (this.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [h] with m hm
    have p1 := absFactorial_pos (m := m) (n := 1) (by omega)
    have px := absFactorial_pos (m := m) (n := x m) (by omega)
    have py := absFactorial_pos (m := m) (n := y m) (by omega)
    have pz := absFactorial_pos (m := m) (n := z m) (by omega)
    have ps := absFactorial_pos hm
    rw [log_sqrt (by positivity), log_div (by positivity) ps.ne', log_mul (by positivity) pz.ne',
      log_mul (by positivity) py.ne', log_mul p1.ne' px.ne']
    ring
  · rw [trianglePhase]; ring

/-- The colours of the edges of the face opposite to the vertex `v` of a tetrahedron, added. -/
def faceSum {R : Type*} [AddCommMonoid R] (c : Fin 6 → R) (v : Fin 4) : R :=
  ∑ e with (Tetrahedron.edgeEnds e).1 ≠ v ∧ (Tetrahedron.edgeEnds e).2 ≠ v, c e

/-- The colours of the edges of a tetrahedron other than the edge `i` and its opposite edge `i + 3`,
added. -/
def quadSum {R : Type*} [AddCommMonoid R] (c : Fin 6 → R) (i : Fin 3) : R :=
  ∑ e with e ≠ i.castAdd 3 ∧ e ≠ i.natAdd 3, c e

/-- The four sums over faces. -/
theorem faceSum_eq {R : Type*} [AddCommMonoid R] (c : Fin 6 → R) :
    faceSum c = ![c 0 + c 4 + c 5, c 1 + c 3 + c 5, c 2 + c 3 + c 4, c 0 + c 1 + c 2] := by
  funext v
  rw [faceSum, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases v <;> simp [Tetrahedron.edgeEnds]

/-- The three sums over quadrilaterals. -/
theorem quadSum_eq {R : Type*} [AddCommMonoid R] (c : Fin 6 → R) :
    quadSum c = ![c 1 + c 2 + c 4 + c 5, c 0 + c 2 + c 3 + c 5, c 0 + c 1 + c 3 + c 4] := by
  funext i
  rw [quadSum, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases i <;> simp [Fin.ext_iff]

/-- **Summands of the quantum `6j`-symbols.** For colours `c` of the edges of a tetrahedron with the
angles `θ` and an index `z` with the angle `Z`, the summand
`{z + 1}! / (∏ {z - T}! ∏ {Q - z}!)` grows at the rate `F(Z, θ)`; here `T` runs through half the
sums of the colours over the faces, and `Q` through half the sums over the quadrilaterals. -/
theorem tendsto_log_summand {c : ℕ → Fin 6 → ℕ} {z : ℕ → ℕ} {θ : Fin 6 → ℝ} {Z : ℝ}
    (hc : ∀ e, Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * c m e) atTop (𝓝 (θ e)))
    (hz : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * z m) atTop (𝓝 Z))
    (h : ∀ᶠ m in atTop, z m + 1 < 2 * m + 1 ∧ (∀ e, c m e < 2 * m + 1) ∧
      (∀ v, faceSum (c m) v / 2 ≤ z m) ∧ ∀ i, z m ≤ quadSum (c m) i / 2) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * log (absFactorial (2 * m + 1) (z m + 1) /
      ((∏ v, absFactorial (2 * m + 1) (z m - faceSum (c m) v / 2)) *
        ∏ i, absFactorial (2 * m + 1) (quadSum (c m) i / 2 - z m)))) atTop
      (𝓝 (sixJPhase θ Z)) := by
  have hz1 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (z m + 1 : ℕ)) atTop (𝓝 Z) :=
    tendsto_mul_of_abs_sub_le (C := 1) (Eventually.of_forall fun m => by simp) hz
  have hQ : ∀ᶠ m in atTop, ∀ i, quadSum (c m) i / 2 - z m < 2 * m + 1 := by
    filter_upwards [h] with m hm i
    obtain ⟨-, h1, h2, h3⟩ := hm
    rw [faceSum_eq] at h2
    rw [quadSum_eq] at h3 ⊢
    have := h1 0; have := h1 1; have := h1 2; have := h1 3; have := h1 4; have := h1 5
    have := h2 0; have := h2 1; have := h2 2; have := h2 3
    fin_cases i <;> simp at * <;> omega
  have hT : ∀ v, Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (z m - faceSum (c m) v / 2 : ℕ))
      atTop (𝓝 (Z - faceSum θ v / 2)) := fun v => by
    refine tendsto_tsub (h.mono fun m hm => hm.2.2.1 v) hz (tendsto_half ?_)
    simp only [faceSum, Nat.cast_sum, Finset.mul_sum]
    exact tendsto_finsetSum _ fun e _ => hc e
  have hV : ∀ i, Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (quadSum (c m) i / 2 - z m : ℕ))
      atTop (𝓝 (quadSum θ i / 2 - Z)) := fun i => by
    refine tendsto_tsub (h.mono fun m hm => hm.2.2.2 i) (tendsto_half ?_) hz
    simp only [quadSum, Nat.cast_sum, Finset.mul_sum]
    exact tendsto_finsetSum _ fun e _ => hc e
  have e1 := tendsto_log_absFactorial (h.mono fun m hm => hm.1) hz1
  have e2 := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_log_absFactorial (h.mono fun m hm => by omega) (hT v)
  have e3 := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_log_absFactorial (hQ.mono fun m hm => hm i) (hV i)
  refine (((e1.sub e2).sub e3).congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [h, hQ] with m hm hm'
    have p1 := absFactorial_pos hm.1
    have p2 : ∀ v, 0 < absFactorial (2 * m + 1) (z m - faceSum (c m) v / 2) :=
      fun v => absFactorial_pos (by omega)
    have p3 : ∀ i, 0 < absFactorial (2 * m + 1) (quadSum (c m) i / 2 - z m) :=
      fun i => absFactorial_pos (hm' i)
    have q2 := Finset.prod_pos fun v (_ : v ∈ Finset.univ) => p2 v
    have q3 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => p3 i
    rw [log_div p1.ne' (mul_pos q2 q3).ne', log_mul q2.ne' q3.ne',
      log_prod fun v _ => (p2 v).ne', log_prod fun i _ => (p3 i).ne', ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  · simp only [sixJPhase, faceSum_eq, quadSum_eq, Fin.sum_univ_four, Fin.sum_univ_three,
      triangleHalfSum, quadrilateralHalfSum, Matrix.cons_val]
    ring

/-! ### Values and symmetries -/

/-- The numbers over which the maximum is taken. -/
abbrev range (θ : Fin 6 → ℝ) : Set ℝ :=
  {Z | (∀ i, triangleHalfSum θ i ≤ Z) ∧ (∀ j, Z ≤ quadrilateralHalfSum θ j) ∧ Z ≤ 2 * π}

theorem triangleHalfSum_const (x : ℝ) (i : Fin 4) :
    triangleHalfSum (fun _ => x) i = 3 / 2 * x := by
  fin_cases i <;> simp [triangleHalfSum] <;> ring

theorem quadrilateralHalfSum_const (x : ℝ) (j : Fin 3) :
    quadrilateralHalfSum (fun _ => x) j = 2 * x := by
  fin_cases j <;> simp [quadrilateralHalfSum] <;> ring

/-- The growth rate of the summands for equal angles. -/
theorem sixJPhase_const (x Z : ℝ) : sixJPhase (fun _ => x) Z =
    4 * lobachevsky (Z - 3 / 2 * x) + 3 * lobachevsky (2 * x - Z) - lobachevsky Z := by
  simp [sixJPhase, triangleHalfSum_const, quadrilateralHalfSum_const]

/-- The term of a triangle with equal angles. -/
theorem trianglePhase_const (x : ℝ) :
    trianglePhase x x x = (lobachevsky (3 / 2 * x) - 3 * lobachevsky (x / 2)) / 2 := by
  rw [trianglePhase]
  ring_nf

/-- The term of a triangle does not depend on the order of the angles. -/
theorem trianglePhase_comm (α β γ : ℝ) : trianglePhase α β γ = trianglePhase β α γ := by
  simp only [trianglePhase]
  ring_nf

theorem trianglePhase_comm' (α β γ : ℝ) : trianglePhase α β γ = trianglePhase α γ β := by
  simp only [trianglePhase]
  ring_nf

/-- The triangle coefficients with a colour `0` do not grow. -/
theorem trianglePhase_zero (α β : ℝ) : trianglePhase α β 0 = 0 := by
  rw [trianglePhase, show (-α + β + 0) / 2 = -((α - β + 0) / 2) by ring, lobachevsky_neg]
  ring_nf

/-- At three right angles the rate of the triangle coefficients is `-2 Λ(π/4)`. -/
theorem trianglePhase_pi_div_two :
    trianglePhase (π / 2) (π / 2) (π / 2) = -2 * lobachevsky (π / 4) := by
  have h : lobachevsky ((π / 2 + π / 2 + π / 2) / 2) = -lobachevsky (π / 4) := by
    rw [← lobachevsky_pi_sub]; ring_nf
  rw [trianglePhase, h]
  ring_nf

/-- **With all angles `π` the growth rate is the volume of the regular ideal octahedron.** -/
theorem sixJGrowth_pi : sixJGrowth (fun _ => π) = 8 * lobachevsky (π / 4) := by
  have h (Z : ℝ) : lobachevsky (2 * π - Z) = -lobachevsky Z := by
    rw [show 2 * π - Z = -Z + π + π by ring, lobachevsky_add_pi, lobachevsky_add_pi,
      lobachevsky_neg]
  have hmax : IsGreatest (sixJPhase (fun _ => π) '' range fun _ => π)
      (8 * lobachevsky (π / 4)) := by
    constructor
    · refine ⟨7 / 4 * π, ⟨fun i => ?_, fun j => ?_, by linarith [pi_pos]⟩, ?_⟩
      · linarith [triangleHalfSum_const π i, pi_pos]
      · linarith [quadrilateralHalfSum_const π j, pi_pos]
      · have h1 := h (7 / 4 * π)
        rw [show 2 * π - 7 / 4 * π = π / 4 by ring] at h1
        rw [sixJPhase_const, show 7 / 4 * π - 3 / 2 * π = π / 4 by ring,
          show 2 * π - 7 / 4 * π = π / 4 by ring]
        linarith
    · rintro _ ⟨Z, ⟨h1, -, h2⟩, rfl⟩
      have h1 := (triangleHalfSum_const π 0).symm.trans_le (h1 0)
      have h3 := lobachevsky_add_le_two_mul_midpoint (sub_nonneg.2 h1) (sub_nonneg.2 h2)
        (by linarith [pi_pos])
      rw [show (Z - 3 / 2 * π + (2 * π - Z)) / 2 = π / 4 by ring] at h3
      rw [sixJPhase_const]
      linarith [h Z]
  rw [sixJGrowth, hmax.csSup_eq, trianglePhase_const, show 3 / 2 * π = π / 2 + π by ring,
    lobachevsky_add_pi, lobachevsky_pi_div_two]
  ring

/-- If the maximum is taken over one number, the growth rate is that of one summand. -/
theorem sixJGrowth_eq {θ : Fin 6 → ℝ} {Z : ℝ} (h : range θ = {Z}) :
    sixJGrowth θ = sixJPhase θ Z + trianglePhase (θ 0) (θ 1) (θ 2) +
      trianglePhase (θ 0) (θ 4) (θ 5) + trianglePhase (θ 1) (θ 3) (θ 5) +
      trianglePhase (θ 2) (θ 3) (θ 4) := by
  have h' : IsGreatest (sixJPhase θ '' range θ) (sixJPhase θ Z) := by
    rw [h, Set.image_singleton]
    exact isGreatest_singleton
  rw [sixJGrowth, h'.csSup_eq]

/-- **With all angles `4π / 3` the growth rate is the volume of the regular ideal tetrahedron.** -/
theorem sixJGrowth_four_pi_div_three :
    sixJGrowth (fun _ => 4 / 3 * π) = 3 * lobachevsky (π / 3) := by
  have hset : range (fun _ => 4 / 3 * π) = {2 * π} := by
    ext Z
    constructor
    · rintro ⟨h1, -, h2⟩
      exact le_antisymm h2 (by linarith [triangleHalfSum_const (4 / 3 * π) 0, h1 0])
    · rintro rfl
      exact ⟨fun i => by linarith [triangleHalfSum_const (4 / 3 * π) i],
        fun j => by linarith [quadrilateralHalfSum_const (4 / 3 * π) j, pi_pos], le_rfl⟩
  have h0 : lobachevsky (2 * π) = 0 := by
    rw [two_mul, lobachevsky_add_pi, lobachevsky_pi]
  have h1 : lobachevsky (4 / 3 * π / 2) = -lobachevsky (π / 3) := by
    rw [← lobachevsky_pi_sub]
    ring_nf
  have h2 : lobachevsky (2 * (4 / 3 * π) - 2 * π) = -lobachevsky (π / 3) := by
    rw [← lobachevsky_pi_sub]
    ring_nf
  rw [sixJGrowth_eq hset, trianglePhase_const, sixJPhase_const, h1, h2,
    show 3 / 2 * (4 / 3 * π) = 2 * π by ring, sub_self, lobachevsky_zero, h0]
  ring

/-- **The growth rate vanishes if one of the angles is zero.** -/
theorem sixJGrowth_zero {x y z : ℝ} (hx : x ≤ y + z) (hy : y ≤ x + z) (hz : z ≤ x + y)
    (h : x + y + z ≤ 4 * π) : sixJGrowth ![x, x, 0, y, y, z] = 0 := by
  have hset : range ![x, x, 0, y, y, z] = {(x + y + z) / 2} := by
    ext Z
    simp only [range, triangleHalfSum, quadrilateralHalfSum, Fin.forall_fin_succ,
      IsEmpty.forall_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val,
      Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨-, h1, -⟩, ⟨-, h2, -⟩, -⟩
      linarith
    · rintro rfl
      refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, trivial⟩, ?_⟩ <;> linarith
  rw [sixJGrowth_eq hset]
  simp only [sixJPhase, trianglePhase, triangleHalfSum, quadrilateralHalfSum, Fin.sum_univ_succ,
    Matrix.cons_val, Matrix.cons_val_succ]
  ring_nf
  rw [lobachevsky_zero, zero_mul]

/-- A permutation of the triangles and of the quadrilaterals does not change the growth rate of the
summands and the numbers over which the maximum is taken. -/
theorem sixJPhase_eq {θ θ' : Fin 6 → ℝ} (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, triangleHalfSum θ' i = triangleHalfSum θ (σ i))
    (hτ : ∀ j, quadrilateralHalfSum θ' j = quadrilateralHalfSum θ (τ j)) :
    sixJPhase θ' = sixJPhase θ ∧ range θ' = range θ := by
  constructor
  · funext Z
    simp only [sixJPhase, hσ, hτ]
    rw [Equiv.sum_comp σ fun i => lobachevsky (Z - triangleHalfSum θ i),
      Equiv.sum_comp τ fun j => lobachevsky (quadrilateralHalfSum θ j - Z)]
  · ext Z
    simp only [range, hσ, hτ, Set.mem_ofPred_eq]
    rw [σ.forall_congr_left, τ.forall_congr_left]
    simp

/-- **The growth rate has the symmetries of the tetrahedron.** Exchanging two vertices exchanges
the edges that join them to the other two. -/
theorem sixJGrowth_comm (a b c d e f : ℝ) :
    sixJGrowth ![b, a, c, e, d, f] = sixJGrowth ![a, b, c, d, e, f] := by
  obtain ⟨h1, h2⟩ := sixJPhase_eq (θ := ![a, b, c, d, e, f]) (θ' := ![b, a, c, e, d, f])
    (Equiv.swap 1 2) (Equiv.swap 1 2)
    (fun i => by fin_cases i <;> simp [triangleHalfSum, Equiv.swap_apply_def] <;> ring)
    (fun i => by fin_cases i <;> simp [quadrilateralHalfSum, Equiv.swap_apply_def]; ring)
  change sSup (_ '' range _) + _ + _ + _ + _ = sSup (_ '' range _) + _ + _ + _ + _
  rw [h1, h2]
  simp only [Matrix.cons_val]
  rw [trianglePhase_comm b a, trianglePhase_comm' c e d]
  ring

end Published3.SixJGrowthSanity
