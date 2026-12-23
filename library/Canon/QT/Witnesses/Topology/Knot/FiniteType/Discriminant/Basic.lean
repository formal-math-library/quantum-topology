import Canon.Topology.Knot.FiniteType.Discriminant.Basic
import Canon.Topology.Knot.FiniteType.Discriminant.Basic.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
open Filter Topology Polynomial
open scoped ContDiff

namespace QT.Witnesses.Topology.Knot.FiniteType.Discriminant.Basic

open LongCurve

/-- `q(t) / (1 + t²)ⁿ`. -/
def rat (n : ℕ) (q : ℝ[X]) (t : ℝ) : ℝ := q.eval t / (1 + t ^ 2) ^ n

/-- `q / (1 + t²)ⁿ = q (1 + t²)ᵏ / (1 + t²)ⁿ⁺ᵏ`. -/
theorem rat_lift (n k : ℕ) (q : ℝ[X]) (t : ℝ) :
    rat (n + k) (q * (1 + X ^ 2) ^ k) t = rat n q t := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  simp only [rat, eval_mul, eval_pow, eval_add, eval_one, eval_X, pow_add]
  field_simp

/-- `deg (1 + X²)ᵏ ≤ 2k`. -/
theorem natDegree_lift_le {R : Type*} [CommRing R] (k : ℕ) :
    ((1 + X ^ 2 : R[X]) ^ k).natDegree ≤ 2 * k := by
  have h : (1 + X ^ 2 : R[X]).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_X_pow_le 2))
  have h1 := Nat.mul_le_mul_left k h
  have h2 := natDegree_pow_le (p := (1 + X ^ 2 : R[X])) (n := k)
  omega

/-- `|t|ⁱ (1 + |t|) ≤ 2 (1 + t²)ⁿ` for `i < 2n`. -/
theorem pow_mul_le (t : ℝ) {i n : ℕ} (hi : i < 2 * n) :
    |t| ^ i * (1 + |t|) ≤ 2 * (1 + t ^ 2) ^ n := by
  have hA : (1 : ℝ) ≤ (1 + t ^ 2) ^ n := one_le_pow₀ (by nlinarith)
  rcases le_total |t| 1 with h | h
  · have h1 : |t| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg t) h
    nlinarith [pow_nonneg (abs_nonneg t) i]
  · have h1 : |t| ^ i ≤ |t| ^ (2 * n - 1) := pow_le_pow_right₀ h (by omega)
    have h2 : |t| ^ (2 * n - 1) * |t| = (t ^ 2) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul, sq_abs]
    have h3 : (t ^ 2) ^ n ≤ (1 + t ^ 2) ^ n :=
      pow_le_pow_left₀ (sq_nonneg t) (by linarith) n
    have h4 : 0 ≤ |t| ^ (2 * n - 1) := pow_nonneg (abs_nonneg t) _
    nlinarith [pow_nonneg (abs_nonneg t) i]

/-- `tⁱ / (1 + t²)ⁿ → 0` at `±∞` for `i < 2n`. -/
theorem tendsto_monomial {i n : ℕ} (hi : i < 2 * n) :
    Tendsto (fun t : ℝ => t ^ i / (1 + t ^ 2) ^ n) (cocompact ℝ) (𝓝 0) := by
  have hb : ∀ t : ℝ, ‖t ^ i / (1 + t ^ 2) ^ n‖ ≤ 2 / (1 + ‖t‖) := by
    intro t
    have h0 : (0 : ℝ) < (1 + t ^ 2) ^ n := by positivity
    have h1 : (0 : ℝ) < 1 + |t| := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos h0,
      div_le_div_iff₀ h0 h1]
    exact pow_mul_le t hi
  have h2 : Tendsto (fun t : ℝ => 1 + ‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ))
  exact squeeze_zero_norm hb (tendsto_const_nhds.div_atTop h2)

/-- `q / (1 + t²)ⁿ → 0` at `±∞` when `deg q < 2n`. -/
theorem tendsto_rat {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    Tendsto (rat n q) (cocompact ℝ) (𝓝 0) := by
  have e : rat n q = fun t =>
      ∑ i ∈ Finset.range (2 * n), q.coeff i * (t ^ i / (1 + t ^ 2) ^ n) := by
    funext t
    simp only [rat, eval_eq_sum_range' hq, Finset.sum_div, mul_div_assoc]
  rw [e]
  have := tendsto_finsetSum (Finset.range (2 * n)) fun i hi =>
    (tendsto_monomial (Finset.mem_range.1 hi)).const_mul (q.coeff i)
  simpa using this

/-- `q / (1 + t²)ⁿ` is smooth. -/
theorem contDiff_rat (n : ℕ) (q : ℝ[X]) : ContDiff ℝ ∞ (rat n q) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => q.eval t := by
    simpa [aeval_def, eval₂_eq_eval_map] using contDiff_aeval (𝕜 := ℝ) q ∞
  exact h.div (by fun_prop) fun t => by positivity

/-- The long curve `diagonal + (q₁, q₂, q₃) / (1 + t²)ⁿ`. -/
def curve (n : ℕ) (q₁ q₂ q₃ : ℝ[X]) (h₁ : q₁.natDegree < 2 * n) (h₂ : q₂.natDegree < 2 * n)
    (h₃ : q₃.natDegree < 2 * n) : LongCurve where
  toFun t := (t + rat n q₁ t, t + rat n q₂ t, t + rat n q₃ t)
  contDiff := by
    have hd : ContDiff ℝ ∞ fun t : ℝ => t := contDiff_id
    exact (hd.add (contDiff_rat n q₁)).prodMk
      ((hd.add (contDiff_rat n q₂)).prodMk (hd.add (contDiff_rat n q₃)))
  tendsto_diagonal := by
    have e : (fun t : ℝ => ((t + rat n q₁ t, t + rat n q₂ t, t + rat n q₃ t) : ℝ × ℝ × ℝ) -
        (t, t, t)) = fun t => (rat n q₁ t, rat n q₂ t, rat n q₃ t) := by
      funext t; ext <;> simp
    rw [e]
    exact (tendsto_rat h₁).prodMk_nhds ((tendsto_rat h₂).prodMk_nhds (tendsto_rat h₃))

/-- `curve` at `t`. -/
theorem curve_apply (n : ℕ) (q₁ q₂ q₃ : ℝ[X]) (h₁ h₂ h₃) (t : ℝ) :
    curve n q₁ q₂ q₃ h₁ h₂ h₃ t = (t + rat n q₁ t, t + rat n q₂ t, t + rat n q₃ t) := rfl

/-- The space of polynomials of degree `< m`, as a type. -/
abbrev Deg (m : ℕ) : Type := degreeLT ℝ m

/-- `deg < m` polynomials form a finite-dimensional space. -/
instance (m : ℕ) : FiniteDimensional ℝ (Deg m) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv ℝ m).symm

/-- `degree < m` from `natDegree < m`. -/
theorem mem_deg {m : ℕ} {p : ℝ[X]} (h : p.natDegree < m) : p ∈ degreeLT ℝ m :=
  mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast h))

/-- `natDegree < m` from `degree < m`, `m > 0`. -/
theorem natDegree_lt_of_mem {m : ℕ} (hm : 0 < m) {p : ℝ[X]} (h : p ∈ degreeLT ℝ m) :
    p.natDegree < m := by
  by_cases hp : p = 0
  · simp [hp, hm]
  · exact (natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.1 h)

/-- `(q₁, q₂, q₃) ↦ (q₁, q₂, q₃) / (1 + t²)ⁿ`. -/
def ratMap (n : ℕ) : Deg (2 * n) × Deg (2 * n) × Deg (2 * n) →ₗ[ℝ] (ℝ → ℝ × ℝ × ℝ) where
  toFun q t := (rat n q.1 t, rat n q.2.1 t, rat n q.2.2 t)
  map_add' q r := by funext t; ext <;> simp [rat, add_div]
  map_smul' c q := by funext t; ext <;> simp [rat, mul_div_assoc]

/-- The direction `D_n` of `V_n`. -/
def dir (n : ℕ) : Submodule ℝ (ℝ → ℝ × ℝ × ℝ) := LinearMap.range (ratMap n)

/-- `D_n ≤ D_{n+1}`. -/
theorem dir_le_succ {n : ℕ} (hn : 0 < n) : dir n ≤ dir (n + 1) := by
  rintro f ⟨q, rfl⟩
  have hl : ∀ p : Deg (2 * n), (p.1 * (1 + X ^ 2) ^ 1) ∈ degreeLT ℝ (2 * (n + 1)) := fun p => by
    have h1 := natDegree_lt_of_mem (by omega) p.2
    have h2 := natDegree_lift_le (R := ℝ) 1
    exact mem_deg ((natDegree_mul_le).trans_lt (by omega))
  refine ⟨(⟨_, hl q.1⟩, ⟨_, hl q.2.1⟩, ⟨_, hl q.2.2⟩), ?_⟩
  funext t
  simp only [ratMap, LinearMap.coe_mk, AddHom.coe_mk, rat_lift]

/-- `X (1 + X²)ⁿ - X²ⁿ⁺¹` has degree `< 2n`. -/
theorem natDegree_corr_lt {n : ℕ} (hn : 1 ≤ n) :
    (X * (1 + X ^ 2) ^ n - X ^ (2 * n + 1) : ℝ[X]).natDegree < 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show (X * (1 + X ^ 2) - X ^ 3 : ℝ[X]) = X by ring]
  | succ n hn ih =>
    have e : (X * (1 + X ^ 2) ^ (n + 1) - X ^ (2 * (n + 1) + 1) : ℝ[X]) =
        (X * (1 + X ^ 2) ^ n - X ^ (2 * n + 1)) * (1 + X ^ 2) ^ 1 + X ^ (2 * n + 1) := by ring
    rw [e]
    have h1 := natDegree_lift_le (R := ℝ) 1
    have h2 := natDegree_mul_le (p := (X * (1 + X ^ 2) ^ n - X ^ (2 * n + 1) : ℝ[X]))
      (q := (1 + X ^ 2) ^ 1)
    have h3 := natDegree_X_pow_le (R := ℝ) (2 * n + 1)
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))

/-- `∑_{i < m} tⁱ pᵢ = p(t)` for `deg p < m`. -/
theorem sum_fin_eq_eval {m : ℕ} {p : ℝ[X]} (hp : p.natDegree < m) (t : ℝ) :
    ∑ i : Fin m, t ^ (i : ℕ) * p.coeff i = p.eval t := by
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t ^ i)]
  simp [mul_comm]

/-- A curve `diagonal + (q₁, q₂, q₃) / (1 + t²)ⁿ` lies in `V_n`. -/
theorem curve_mem {n : ℕ} (hn : 1 ≤ n) (q₁ q₂ q₃ : ℝ[X]) (h₁ h₂ h₃) :
    curve n q₁ q₂ q₃ h₁ h₂ h₃ ∈ polynomialCurves n := by
  set c : ℝ[X] := X * (1 + X ^ 2) ^ n - X ^ (2 * n + 1)
  have hc := natDegree_corr_lt hn
  have hq : ∀ q : ℝ[X], q.natDegree < 2 * n → (q + c).natDegree < 2 * n := fun q hq =>
    (natDegree_add_le _ _).trans_lt (max_lt hq hc)
  refine ⟨fun i => ((q₁ + c).coeff i, (q₂ + c).coeff i, (q₃ + c).coeff i), fun t => ?_⟩
  have key : ∀ q : ℝ[X], q.natDegree < 2 * n → t + rat n q t = ((1 + t ^ 2) ^ n)⁻¹ *
      (t ^ (2 * n + 1) * 1 + ∑ i : Fin (2 * n), t ^ (i : ℕ) * (q + c).coeff i) := by
    intro q hq'
    rw [sum_fin_eq_eval (hq q hq')]
    have h : (1 + t ^ 2) ^ n ≠ 0 := by positivity
    simp only [c, rat, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one]
    field_simp
    ring
  rw [curve_apply]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_eq_mul]
    exact key q₁ h₁
  · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Prod.snd_sum,
      Prod.fst_sum, Prod.smul_mk, smul_eq_mul]
    exact key q₂ h₂
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
    exact key q₃ h₃

/-- `U_j = V_{j+1} = diagonal + D_{j+1}`. -/
def uSpace (j : ℕ) : AffineSubspace ℝ (ℝ → ℝ × ℝ × ℝ) := AffineSubspace.mk' ⇑diagonal (dir (j + 1))

/-- Lifting `q / (1 + t²)ⁿ` to a larger exponent. -/
theorem rat_lift' {n N : ℕ} (h : n ≤ N) (q : ℝ[X]) (t : ℝ) :
    rat N (q * (1 + X ^ 2) ^ (N - n)) t = rat n q t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using rat_lift n k q t

/-- The degree bound after lifting. -/
theorem natDegree_lift_lt {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) {q : R[X]}
    (hq : q.natDegree < 2 * n) : (q * (1 + X ^ 2) ^ (N - n)).natDegree < 2 * N := by
  have h1 := natDegree_lift_le (R := R) (N - n)
  exact natDegree_mul_le.trans_lt (by omega)

/-- A continuous `u : ℝ → E` vanishing at `±∞`, extended by `0` at `∞`. -/
theorem continuous_elim {E : Type*} [TopologicalSpace E] [Zero E] {u : ℝ → E}
    (hu : Continuous u) (h : Tendsto u (cocompact ℝ) (𝓝 0)) :
    Continuous fun p : OnePoint ℝ => p.elim 0 u := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact]
    exact h
  | coe t => exact OnePoint.continuousAt_coe.2 hu.continuousAt

/-- `f - diagonal` as a continuous map on `OnePoint ℝ`. -/
def toC (f : LongCurve) : C(OnePoint ℝ, ℝ × ℝ × ℝ) :=
  ⟨fun p => p.elim 0 fun t => f t - (t, t, t),
    continuous_elim (f.toZeroAtInfty.continuous) f.tendsto_diagonal⟩

/-- `toC` is `1`-Lipschitz. -/
theorem dist_toC_le (f g : LongCurve) : dist (toC f) (toC g) ≤ dist f g := by
  refine (ContinuousMap.dist_le dist_nonneg).2 fun p => ?_
  induction p using OnePoint.rec with
  | infty => simp [toC]
  | coe t =>
    change dist (f t - (t, t, t)) (g t - (t, t, t)) ≤ dist f g
    rw [dist_sub_right]
    exact dist_apply_le f g t

/-- `toC` is continuous. -/
theorem continuous_toC : Continuous toC :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by simpa using dist_toC_le f g).continuous

/-- `1 / (1 + t²)` on `OnePoint ℝ`. -/
def gFun : C(OnePoint ℝ, ℝ) :=
  ⟨fun p => p.elim 0 (rat 1 1), continuous_elim (contDiff_rat 1 1).continuous
    (tendsto_rat (by simp))⟩

/-- `t / (1 + t²)` on `OnePoint ℝ`. -/
def hFun : C(OnePoint ℝ, ℝ) :=
  ⟨fun p => p.elim 0 (rat 1 X), continuous_elim (contDiff_rat 1 X).continuous
    (tendsto_rat (by simp))⟩

variable {S : Type*} [MetricSpace S]

/-- Evaluation `C(S, ℝ) → ℝ` at `x`. -/
def evx (x : S) : C(S, ℝ) →+* ℝ := (Pi.evalRingHom (fun _ : S => ℝ) x).comp
  ContinuousMap.coeFnRingHom

/-- `evx x c = c x`. -/
@[simp] theorem evx_apply (x : S) (c : C(S, ℝ)) : evx x c = c x := rfl

/-- The functions `c(x) + Q_x(t) / (1 + t²)ⁿ` on `S × OnePoint ℝ`, `deg Q < 2n`. -/
def algCarrier : Set C(S × OnePoint ℝ, ℝ) :=
  {F | ∃ n : ℕ, ∃ c : C(S, ℝ), ∃ Q : C(S, ℝ)[X], Q.natDegree < 2 * n ∧
    (∀ x, F (x, OnePoint.infty) = c x) ∧
    ∀ x (t : ℝ), F (x, (t : OnePoint ℝ)) = c x + rat n (Q.map (evx x)) t}

/-- Constants lie in `algCarrier`. -/
theorem const_mem_algCarrier (r : ℝ) :
    (ContinuousMap.const _ r : C(S × OnePoint ℝ, ℝ)) ∈ algCarrier :=
  ⟨1, ContinuousMap.const _ r, 0, by simp, fun _ => rfl, fun _ _ => by simp [rat]⟩

/-- The subalgebra with carrier `algCarrier`. -/
def alg : Subalgebra ℝ C(S × OnePoint ℝ, ℝ) where
  carrier := algCarrier
  zero_mem' := const_mem_algCarrier 0
  one_mem' := const_mem_algCarrier 1
  algebraMap_mem' r := const_mem_algCarrier r
  add_mem' := by
    rintro F G ⟨n₁, c₁, Q₁, hQ₁, hFi, hF⟩ ⟨n₂, c₂, Q₂, hQ₂, hGi, hG⟩
    refine ⟨n₁ + n₂, c₁ + c₂, Q₁ * (1 + X ^ 2) ^ n₂ + Q₂ * (1 + X ^ 2) ^ n₁, ?_,
      fun x => by simp [hFi, hGi], fun x t => ?_⟩
    · have h1 := natDegree_lift_le (R := C(S, ℝ)) n₁
      have h2 := natDegree_lift_le (R := C(S, ℝ)) n₂
      have h3 := natDegree_mul_le (p := Q₁) (q := (1 + X ^ 2) ^ n₂)
      have h4 := natDegree_mul_le (p := Q₂) (q := (1 + X ^ 2) ^ n₁)
      exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    · have h : (1 + t ^ 2) ≠ 0 := by positivity
      simp only [ContinuousMap.add_apply, hF, hG, rat, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X, eval_add, eval_mul, eval_pow,
        eval_one, eval_X, pow_add]
      field_simp
      ring
  mul_mem' := by
    rintro F G ⟨n₁, c₁, Q₁, hQ₁, hFi, hF⟩ ⟨n₂, c₂, Q₂, hQ₂, hGi, hG⟩
    refine ⟨n₁ + n₂, c₁ * c₂, C c₁ * Q₂ * (1 + X ^ 2) ^ n₁ + C c₂ * Q₁ * (1 + X ^ 2) ^ n₂ +
      Q₁ * Q₂, ?_, fun x => by simp [hFi, hGi], fun x t => ?_⟩
    · have h1 := natDegree_lift_le (R := C(S, ℝ)) n₁
      have h2 := natDegree_lift_le (R := C(S, ℝ)) n₂
      have h3 := natDegree_mul_le (p := C c₁ * Q₂) (q := (1 + X ^ 2) ^ n₁)
      have h4 := natDegree_mul_le (p := C c₂ * Q₁) (q := (1 + X ^ 2) ^ n₂)
      have h5 := natDegree_mul_le (p := C c₁) (q := Q₂)
      have h6 := natDegree_mul_le (p := C c₂) (q := Q₁)
      have h7 := natDegree_mul_le (p := Q₁) (q := Q₂)
      simp only [natDegree_C, zero_add] at h5 h6
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
      exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    · have h : (1 + t ^ 2) ≠ 0 := by positivity
      simp only [ContinuousMap.mul_apply, hF, hG, rat, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, evx_apply,
        eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C, pow_add]
      field_simp
      ring

/-- `1 / (1 + t²)` lies in `alg`. -/
theorem gFun_mem : gFun.comp (ContinuousMap.snd : C(S × OnePoint ℝ, OnePoint ℝ)) ∈ alg :=
  ⟨1, 0, 1, by simp, fun _ => rfl, fun _ _ => by simp [gFun, rat]⟩

/-- `t / (1 + t²)` lies in `alg`. -/
theorem hFun_mem : hFun.comp (ContinuousMap.snd : C(S × OnePoint ℝ, OnePoint ℝ)) ∈ alg :=
  ⟨1, 0, X, by simpa using natDegree_X_le, fun _ => rfl, fun _ _ => by simp [hFun, rat]⟩

/-- Functions of `x` alone lie in `alg`. -/
theorem lift_mem (c : C(S, ℝ)) : c.comp (ContinuousMap.fst : C(S × OnePoint ℝ, S)) ∈ alg :=
  ⟨1, c, 0, by simp, fun _ => rfl, fun _ _ => by simp [rat]⟩

/-- `alg` separates the points of `S × OnePoint ℝ`. -/
theorem alg_separatesPoints : (alg (S := S)).SeparatesPoints := by
  rintro ⟨x, p⟩ ⟨y, q⟩ hne
  by_cases hxy : x = y
  · subst hxy
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have hg := gFun_mem (S := S)
    have hh := hFun_mem (S := S)
    have pos : ∀ t : ℝ, 0 < rat 1 1 t := fun t => by simp [rat]; positivity
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hpq
      | coe s => exact ⟨_, ⟨_, hg, rfl⟩, by simpa [gFun] using (pos s).ne⟩
    | coe t =>
      induction q using OnePoint.rec with
      | infty => exact ⟨_, ⟨_, hg, rfl⟩, by simpa [gFun] using (pos t).ne'⟩
      | coe s =>
        have hts : t ≠ s := fun h => hpq (by rw [h])
        by_cases h1 : rat 1 1 t = rat 1 1 s
        · refine ⟨_, ⟨_, hh, rfl⟩, fun h2 => hts ?_⟩
          have h2' : rat 1 X t = rat 1 X s := h2
          have e : ∀ u : ℝ, u = rat 1 X u / rat 1 1 u := fun u => by
            have : (1 + u ^ 2) ≠ 0 := by positivity
            simp [rat]; field_simp
          rw [e t, e s, h1, h2']
        · exact ⟨_, ⟨_, hg, rfl⟩, h1⟩
  · refine ⟨_, ⟨_, lift_mem ⟨fun z => dist z x, by fun_prop⟩, rfl⟩, ?_⟩
    simpa [eq_comm] using (dist_pos.2 (Ne.symm hxy)).ne

/-- `|A - C - B| ≤ 2δ` from `|A - B| < δ`, `|C| < δ`. -/
theorem abs_sub_sub_le {A B C δ : ℝ} (h1 : |A - B| < δ) (h2 : |C| < δ) :
    |A - C - B| ≤ 2 * δ := by
  rw [abs_lt] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- One coordinate of the approximation estimate. -/
theorem coord_le {ε : ℝ} (A : C(S × OnePoint ℝ, ℝ)) (c : C(S, ℝ)) (g : S × OnePoint ℝ → ℝ)
    (hA : ∀ z, ‖A z - g z‖ < ε / 3) (hc : ∀ x, A (x, OnePoint.infty) = c x)
    (hg : ∀ x, g (x, OnePoint.infty) = 0) (x : S) (t : ℝ) :
    |A (x, t) - c x - g (x, t)| ≤ 2 * (ε / 3) := by
  have h2 := hA (x, OnePoint.infty)
  rw [hc, hg, sub_zero, Real.norm_eq_abs] at h2
  have h1 := hA (x, t)
  rw [Real.norm_eq_abs] at h1
  exact abs_sub_sub_le h1 h2

/-- Every continuous compact family of long curves is uniformly approximated by a
continuous family in some `U_j`. -/
theorem approx [CompactSpace S] (φ : S → LongCurve) (hφ : Continuous φ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, ∃ ψ : S → LongCurve, Continuous ψ ∧ (∀ x, ⇑(ψ x) ∈ uSpace j) ∧
      ∀ x, dist (ψ x) (φ x) < ε := by
  let Φ : C(S, C(OnePoint ℝ, ℝ × ℝ × ℝ)) := ⟨fun x => toC (φ x), continuous_toC.comp hφ⟩
  let G : C(S × OnePoint ℝ, ℝ × ℝ × ℝ) := Φ.uncurry
  have hG : ∀ x (t : ℝ), G (x, t) = φ x t - (t, t, t) := fun _ _ => rfl
  have hGi : ∀ x, G (x, OnePoint.infty) = 0 := fun _ => rfl
  have sep := alg_separatesPoints (S := S)
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨⟨A₁, n₁, c₁, Q₁, hQ₁, h₁i, h₁⟩, ha₁⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints alg sep
      (fun z => (G z).1) (by fun_prop) (ε / 3) hδ
  obtain ⟨⟨A₂, n₂, c₂, Q₂, hQ₂, h₂i, h₂⟩, ha₂⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints alg sep
      (fun z => (G z).2.1) (by fun_prop) (ε / 3) hδ
  obtain ⟨⟨A₃, n₃, c₃, Q₃, hQ₃, h₃i, h₃⟩, ha₃⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints alg sep
      (fun z => (G z).2.2) (by fun_prop) (ε / 3) hδ
  let N := n₁ + n₂ + n₃ + 1
  have hn₁ : n₁ ≤ N := by omega
  have hn₂ : n₂ ≤ N := by omega
  have hn₃ : n₃ ≤ N := by omega
  let q : C(S, ℝ)[X] → ℕ → S → ℝ[X] := fun Q n x => Q.map (evx x) * (1 + X ^ 2) ^ (N - n)
  have hq : ∀ Q n, Q.natDegree < 2 * n → n ≤ N → ∀ x, (q Q n x).natDegree < 2 * N :=
    fun Q n hQ hn x => natDegree_lift_lt hn ((natDegree_map_le).trans_lt hQ)
  let ψ : S → LongCurve := fun x => curve N (q Q₁ n₁ x) (q Q₂ n₂ x) (q Q₃ n₃ x)
    (hq _ _ hQ₁ hn₁ x) (hq _ _ hQ₂ hn₂ x) (hq _ _ hQ₃ hn₃ x)
  have hψ : ∀ x (t : ℝ), ψ x t = (t + (A₁ (x, t) - c₁ x), t + (A₂ (x, t) - c₂ x),
      t + (A₃ (x, t) - c₃ x)) := by
    intro x t
    simp only [ψ, curve_apply, q, rat_lift' hn₁, rat_lift' hn₂, rat_lift' hn₃, h₁, h₂, h₃]
    ext <;> simp
  let e : C(S × OnePoint ℝ, S × OnePoint ℝ) := ⟨fun z => (z.1, OnePoint.infty), by fun_prop⟩
  let H : C(S × OnePoint ℝ, ℝ × ℝ × ℝ) :=
    ⟨fun z => (A₁ z - A₁ (e z), A₂ z - A₂ (e z), A₃ z - A₃ (e z)), by fun_prop⟩
  have key : ∀ x (t : ℝ), ψ x t = (t, t, t) + H (x, t) := by
    intro x t
    rw [hψ]
    simp only [H, e, ContinuousMap.coe_mk, h₁i, h₂i, h₃i]
    ext <;> simp
  refine ⟨n₁ + n₂ + n₃, ψ, ?_, fun x => ?_, fun x => ?_⟩
  · refine Metric.continuous_iff.2 fun b r hr => ?_
    obtain ⟨δ, hδ, hH⟩ := Metric.continuous_iff.1 H.curry.continuous b (r / 2) (by positivity)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have hle : dist (ψ a) (ψ b) ≤ dist (H.curry a) (H.curry b) := by
      refine (dist_le_iff _ _ dist_nonneg).2 fun t => ?_
      rw [key, key, dist_add_left]
      exact ContinuousMap.dist_apply_le_dist (f := H.curry a) (g := H.curry b) (t : OnePoint ℝ)
    linarith [hH a ha]
  · refine AffineSubspace.mem_mk'.2 ⟨(⟨q Q₁ n₁ x, mem_deg (hq _ _ hQ₁ hn₁ x)⟩,
      ⟨q Q₂ n₂ x, mem_deg (hq _ _ hQ₂ hn₂ x)⟩, ⟨q Q₃ n₃ x, mem_deg (hq _ _ hQ₃ hn₃ x)⟩), ?_⟩
    funext t
    simp only [ratMap, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, Pi.sub_apply,
      diagonal_apply, ψ, curve_apply]
    ext <;> simp <;> rfl
  · have h2 : dist (ψ x) (φ x) ≤ 2 * (ε / 3) := by
      refine (dist_le_iff _ _ (by positivity)).2 fun t => ?_
      have g₁ := coord_le A₁ c₁ _ ha₁ h₁i (fun x => by simp [hGi]) x t
      have g₂ := coord_le A₂ c₂ _ ha₂ h₂i (fun x => by simp [hGi]) x t
      have g₃ := coord_le A₃ c₃ _ ha₃ h₃i (fun x => by simp [hGi]) x t
      simp only [hG, Prod.fst_sub, Prod.snd_sub] at g₁ g₂ g₃
      rw [hψ, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ (max_le ?_ ?_)
      · exact le_trans (le_of_eq (by congr 1; dsimp only; ring)) g₁
      · exact le_trans (le_of_eq (by congr 1; dsimp only; ring)) g₂
      · exact le_trans (le_of_eq (by congr 1; dsimp only; ring)) g₃
    linarith

end QT.Witnesses.Topology.Knot.FiniteType.Discriminant.Basic
