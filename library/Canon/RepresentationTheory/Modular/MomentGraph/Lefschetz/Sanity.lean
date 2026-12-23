import Canon.RepresentationTheory.Modular.MomentGraph.Lefschetz
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Reflection

noncomputable section

open LaurentPolynomial

open scoped Polynomial Classical

namespace Polynomial.LefschetzSanity

open Polynomial

variable (K : Type*) [Field K]

lemma X_pow_mul_mem (k : ℕ) {m : ℤ} {a : K[X]} (h : a ∈ evenGrading K m) :
    X ^ k * a ∈ evenGrading K (m + 2 * k) := by
  intro j hj
  rw [coeff_X_pow_mul'] at hj
  split_ifs at hj with hkj
  · have := h _ hj
    push_cast [hkj] at this ⊢
    omega
  · exact absurd rfl hj

/-- The map `t^k · : K[t]^r{−g−2k} → K[t]^r{−g}`. -/
def tPowEmbedding (r : ℕ) (g : ℤ) (k : ℕ) :
    GradedFreeEmbedding K (freeGrading K fun _ : Fin r => g + 2 * k)
      (freeGrading K fun _ : Fin r => g) where
  toLinearMap := (X ^ k : K[X]) • LinearMap.id
  free_source := ⟨r, ⟨⟨Pi.basisFun K[X] (Fin r), fun _ => g + 2 * k, fun n x => by
    simp [freeGrading, AddSubgroup.mem_pi]⟩⟩⟩
  free_target := ⟨r, ⟨⟨Pi.basisFun K[X] (Fin r), fun _ => g, fun n x => by
    simp [freeGrading, AddSubgroup.mem_pi]⟩⟩⟩
  map_mem n a ha := by
    simp only [freeGrading, AddSubgroup.mem_pi, Set.mem_univ, forall_const] at ha ⊢
    intro i
    have h := X_pow_mul_mem K k (ha i)
    rw [show n - (g + 2 * (k : ℤ)) + 2 * k = n - g by ring] at h
    simpa using h
  injective a b h := by
    funext i
    have := congrFun h i
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  torsion := ⟨k, fun b => ⟨b, rfl⟩⟩

variable {K}

/-- The generator `e = [1]` of the cokernel of `t · : K[t]{−g−2} → K[t]{−g}`. -/
abbrev gen (g : ℤ) : (Fin 1 → K[X]) ⧸ LinearMap.range (tPowEmbedding K 1 g 1).toLinearMap :=
  Submodule.Quotient.mk fun _ => 1

lemma mem_range_iff (g : ℤ) (v : Fin 1 → K[X]) :
    v ∈ LinearMap.range (tPowEmbedding K 1 g 1).toLinearMap ↔ X ∣ v 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a 0, by simp [tPowEmbedding]⟩
  · rintro ⟨q, hq⟩
    refine ⟨fun _ => q, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    simp [tPowEmbedding, hq]

lemma smul_gen_eq_zero_iff (g : ℤ) (p : K[X]) : p • gen (K := K) g = 0 ↔ X ∣ p := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_range_iff]
  simp

lemma gen_ne_zero (g : ℤ) : gen (K := K) g ≠ 0 := by
  intro h
  have := (smul_gen_eq_zero_iff (K := K) g 1).1 (by simpa using h)
  rw [X_dvd_iff] at this
  simp at this

lemma eq_smul_gen (g : ℤ)
    (y : (Fin 1 → K[X]) ⧸ LinearMap.range (tPowEmbedding K 1 g 1).toLinearMap) :
    ∃ p : K[X], p • gen g = y := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    refine ⟨v 0, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp

lemma X_smul_eq_zero (g : ℤ)
    (y : (Fin 1 → K[X]) ⧸ LinearMap.range (tPowEmbedding K 1 g 1).toLinearMap) :
    (X : K[X]) • y = 0 := by
  obtain ⟨p, rfl⟩ := eq_smul_gen g y
  rw [smul_smul, smul_gen_eq_zero_iff]
  exact dvd_mul_right X p

lemma X_pow_smul_eq_zero (g : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (y : (Fin 1 → K[X]) ⧸ LinearMap.range (tPowEmbedding K 1 g 1).toLinearMap) :
    (X ^ n : K[X]) • y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_smul, X_smul_eq_zero, smul_zero]

lemma gen_mem (g : ℤ) : gen (K := K) g ∈ (tPowEmbedding K 1 g 1).cokernelPiece g := by
  refine ⟨fun _ => 1, ?_, rfl⟩
  simp only [freeGrading, SetLike.mem_coe, AddSubgroup.mem_pi,
    Set.mem_univ, forall_const, mem_evenGrading, sub_self]
  intro k hk
  rw [coeff_one] at hk
  split_ifs at hk with h
  · simp [h]
  · exact absurd rfl hk

lemma cokernelPiece_eq_bot (g m : ℤ) (hm : m ≠ g) :
    (tPowEmbedding K 1 g 1).cokernelPiece m = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  simp only [freeGrading, SetLike.mem_coe, AddSubgroup.mem_pi,
    Set.mem_univ, forall_const, mem_evenGrading] at hv
  rw [AddSubgroup.mem_bot]
  change Submodule.Quotient.mk v = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_range_iff, X_dvd_iff]
  by_contra h
  have := hv 0 0 h
  omega

/-- Test (Proposition 4.3(1), Theorem 4.7, `w = s`, `l(w) = 1`): the cokernel `K[t]/⟨t⟩{−g}`
of `t ·` satisfies the Lefschetz condition exactly for the centre `g + 1` (for `g = 0`: `l(w)`).
Catalogue: rt-def-lefschetz-condition-center-l. -/
theorem lefschetzCondition_tPowEmbedding_iff (g l : ℤ) :
    (tPowEmbedding K 1 g 1).LefschetzCondition l ↔ l = g + 1 := by
  constructor
  · intro h
    by_contra hl
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hl) with hneg | hpos
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ g + 1 - l)
      have hn1 : 1 ≤ n := by omega
      obtain ⟨c₀, hc₀, hc⟩ := (h n hn1).2 (gen g) (by
        have : l - 1 + (n : ℤ) = g := by omega
        rw [this]; exact gen_mem g)
      rw [cokernelPiece_eq_bot g _ (by omega), AddSubgroup.mem_bot] at hc₀
      rw [hc₀, smul_zero] at hc
      exact gen_ne_zero g hc.symm
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ l - (g + 1))
      have hn1 : 1 ≤ n := by omega
      have := (h n hn1).1 (gen g) (by
        have : l - 1 - (n : ℤ) = g := by omega
        rw [this]; exact gen_mem g) (X_pow_smul_eq_zero g hn1 _)
      exact gen_ne_zero g this
  · rintro rfl n hn
    refine ⟨fun c hc _ => ?_, fun c hc => ?_⟩
    · rwa [cokernelPiece_eq_bot g _ (by omega), AddSubgroup.mem_bot] at hc
    · rw [cokernelPiece_eq_bot g _ (by omega), AddSubgroup.mem_bot] at hc
      exact ⟨0, zero_mem _, by rw [hc, smul_zero]⟩

/-- Degenerate: an isomorphism (`k = 0`, cokernel `0`; Proposition 4.3(1) for `w = e`) satisfies
the Lefschetz condition with every centre.
Catalogue: rt-def-lefschetz-condition-center-l. -/
theorem lefschetzCondition_tPowEmbedding_zero (r : ℕ) (g l : ℤ) :
    (tPowEmbedding K r g 0).LefschetzCondition l := by
  have hall : ∀ y : (Fin r → K[X]) ⧸ LinearMap.range (tPowEmbedding K r g 0).toLinearMap,
      y = 0 := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, by simp [tPowEmbedding]⟩
  intro n _
  exact ⟨fun c _ _ => hall c, fun c _ => ⟨0, zero_mem _, by rw [hall c, smul_zero]⟩⟩

/-- Test (Proposition 4.3(1), `w = s`; Lemma 5.2): the cokernel of `t · : K[t]{−g−2} → K[t]{−g}`
is `K[t]/⟨t⟩{−g}`, Lefschetz datum `{(1, −g)}`.
Catalogue: rt-def-lefschetz-datum-map-f-b. -/
theorem isLefschetzDatum_tPowEmbedding (g : ℤ) :
    (tPowEmbedding K 1 g 1).IsLefschetzDatum {(1, -g)} := by
  refine ⟨1, fun _ => 1, fun _ => -g, fun _ => gen g, by simp [Finset.univ_unique],
    fun _ => ⟨one_pos, by rw [neg_neg]; exact gen_mem g, fun p => ?_⟩, ?_⟩
  · rw [pow_one, smul_gen_eq_zero_iff]
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_subsingleton _, ?_⟩
    rw [iSup_const, eq_top_iff]
    intro y _
    obtain ⟨p, rfl⟩ := eq_smul_gen g y
    exact Submodule.smul_mem _ p (Submodule.subset_span rfl)

/-- Non-instance (sign of the shift): for `g ≠ 0`, `{(1, g)}` is not the Lefschetz datum of
`t ·`; the summand `K[t]/⟨t⟩{b}` is generated in degree `−b`, not `b`.
Catalogue: rt-def-lefschetz-datum-map-f-b. -/
theorem not_isLefschetzDatum_tPowEmbedding_neg (g : ℤ) (hg : g ≠ 0) :
    ¬ (tPowEmbedding K 1 g 1).IsLefschetzDatum {(1, g)} := by
  rintro ⟨r, a, b, c, hD, hc, -⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (hD ▸ Multiset.mem_singleton_self (1, g))
  simp only [Prod.mk.injEq] at hi
  obtain ⟨-, hmem, hann⟩ := hc i
  rw [hi.2, cokernelPiece_eq_bot g _ (by omega), AddSubgroup.mem_bot] at hmem
  have := (hann 1).1 (by rw [hmem, smul_zero])
  rw [hi.1, pow_one, X_dvd_iff] at this
  simp at this

/-- Non-instance (the annihilator): `{(2, −g)}` is not the Lefschetz datum of `t ·`, since `t`
kills the cokernel.
Catalogue: rt-def-lefschetz-datum-map-f-b. -/
theorem not_isLefschetzDatum_tPowEmbedding_two (g : ℤ) :
    ¬ (tPowEmbedding K 1 g 1).IsLefschetzDatum {(2, -g)} := by
  rintro ⟨r, a, b, c, hD, hc, -⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (hD ▸ Multiset.mem_singleton_self (2, -g))
  simp only [Prod.mk.injEq] at hi
  have := ((hc i).2.2 X).1 (X_smul_eq_zero g _)
  rw [hi.1, X_pow_dvd_iff] at this
  simpa using this 1 (by norm_num)

/-- Non-instance (degenerate): the empty multiset is not the Lefschetz datum of `t ·`, whose
cokernel is nonzero.
Catalogue: rt-def-lefschetz-datum-map-f-b. -/
theorem not_isLefschetzDatum_tPowEmbedding_zero (g : ℤ) :
    ¬ (tPowEmbedding K 1 g 1).IsLefschetzDatum 0 := by
  rintro ⟨r, a, b, c, hD, -, hint⟩
  have hr : r = 0 := by
    have := congrArg Multiset.card hD
    simp at this
    omega
  subst hr
  obtain ⟨x, hx⟩ := hint.2 (gen g)
  have : x = 0 := DFinsupp.ext fun i => i.elim0
  rw [this, map_zero] at hx
  exact gen_ne_zero g hx.symm

/-- Example: Fiebig's map for `w = s` (Proposition 4.3(1)), `t · : ℚ[t]{−2} → ℚ[t]`, injective
of degree zero with cokernel `ℚ[t]/⟨t⟩`, killed by `t`; Lefschetz datum `{(1, 0)}`, centre `1`.
Catalogue: rt-def-lefschetz-condition-center-l. -/
def tEmbeddingRat :
    GradedFreeEmbedding ℚ (freeGrading ℚ fun _ : Fin 1 => (0 : ℤ) + 2 * (1 : ℕ))
      (freeGrading ℚ fun _ : Fin 1 => (0 : ℤ)) :=
  tPowEmbedding ℚ 1 0 1

/-- The model `tEmbeddingRat` is not an isomorphism: its Lefschetz datum is `{(1, 0)}`. -/
theorem isLefschetzDatum_tEmbeddingRat : tEmbeddingRat.IsLefschetzDatum {(1, 0)} := by
  unfold tEmbeddingRat
  simpa using isLefschetzDatum_tPowEmbedding (K := ℚ) 0

end Polynomial.LefschetzSanity

namespace CoxeterSystem.LefschetzSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

lemma klGenerator_single_one (i : B) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single 1 (T 1) + Finsupp.single (cs.simple i) 1 := by
  simp [klGenerator, heckeGenerator, heckeOperator, cs.not_isLeftDescent_one i,
    Finsupp.smul_single, add_comm]

lemma coeff_nil (x : W) : cs.bottSamelsonCoeff [] x = if x = 1 then 1 else 0 := by
  simp [bottSamelsonCoeff, standardCoeff, klMonomial, Finsupp.single_apply, eq_comm]

lemma coeff_singleton (i : B) (x : W) : cs.bottSamelsonCoeff [i] x =
    if x = 1 then T 1 else if x = cs.simple i then 1 else 0 := by
  simp only [bottSamelsonCoeff, standardCoeff, klMonomial, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, klGenerator_single_one, Finsupp.add_apply,
    Finsupp.single_apply]
  have hs := simple_ne_one cs i
  by_cases h1 : x = 1
  · subst h1; simp [hs]
  · by_cases h2 : x = cs.simple i
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma iSup_eq_of_max {f : W → ℤ} {c : ℤ} (x₀ : W) (h : ∀ x, f x ≤ c) (h₀ : f x₀ = c) :
    ⨆ x, f x = c :=
  le_antisymm (ciSup_le h) (h₀ ▸ le_ciSup ⟨c, Set.forall_mem_range.2 h⟩ x₀)

/-- `d(v^n) = n = (d/dv v^n)(1)`: the exponent, with its sign.
Catalogue: rt-def-number-d. -/
theorem exponentSum_T (n : ℤ) : (T n : ℤ[T;T⁻¹]).exponentSum = n := by
  rw [exponentSum, T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (mul_zero _), mul_one]

lemma exponentSum_zero : (0 : ℤ[T;T⁻¹]).exponentSum = 0 := by
  simp [exponentSum]

lemma exponentSum_one : (1 : ℤ[T;T⁻¹]).exponentSum = 0 := by
  rw [← T_zero, exponentSum_T]

lemma exponentSum_add (p q : ℤ[T;T⁻¹]) :
    (p + q).exponentSum = p.exponentSum + q.exponentSum := by
  simp only [exponentSum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _

/-- `H(∅) = H_e`: `r(∅) = 1`.
Catalogue: rt-def-number-r. -/
theorem bottSamelsonMaxRank_nil : cs.bottSamelsonMaxRank [] = 1 := by
  unfold bottSamelsonMaxRank
  refine iSup_eq_of_max 1 (fun x => ?_) ?_ <;> simp only [coeff_nil]
  · split_ifs <;> simp
  · simp

/-- `H(s) = H_s + v H_e`: `r_e = r_s = 1`, so `r((s)) = 1` (not `2 = Σ_x r_x`, nor the number
of `x` with `a_x ≠ 0`).
Catalogue: rt-def-number-r. -/
theorem bottSamelsonMaxRank_singleton (i : B) : cs.bottSamelsonMaxRank [i] = 1 := by
  unfold bottSamelsonMaxRank
  refine iSup_eq_of_max 1 (fun x => ?_) ?_ <;> simp only [coeff_singleton]
  · split_ifs <;> simp
  · simp

/-- `d_x` is the sum of the exponents: `d(v + v⁻¹) = 0` (not the degree, nor `Σ |n|`).
Catalogue: rt-def-number-d. -/
theorem exponentSum_T_add_T_neg : (T 1 + T (-1) : ℤ[T;T⁻¹]).exponentSum = 0 := by
  rw [exponentSum_add, exponentSum_T, exponentSum_T]; norm_num

/-- `H(s) = H_s + v H_e`: `d_e = 1`, `d_s = 0`, so `d((s)) = 1`.
Catalogue: rt-def-number-d. -/
theorem bottSamelsonMaxExponentSum_singleton (i : B) :
    cs.bottSamelsonMaxExponentSum [i] = 1 := by
  unfold bottSamelsonMaxExponentSum
  refine iSup_eq_of_max 1 (fun x => ?_) ?_ <;> simp only [coeff_singleton]
  · split_ifs <;> simp [exponentSum_T, exponentSum_zero, exponentSum_one]
  · simp [exponentSum_T]

/-- Degenerate: `d(∅) = 0`.
Catalogue: rt-def-number-d. -/
theorem bottSamelsonMaxExponentSum_nil : cs.bottSamelsonMaxExponentSum [] = 0 := by
  unfold bottSamelsonMaxExponentSum
  refine iSup_eq_of_max 1 (fun x => ?_) ?_ <;> simp only [coeff_nil]
  · split_ifs <;> simp [exponentSum_zero, exponentSum_one]
  · simp [exponentSum_one]

/-- Degenerate: `U(∅) = 1!(1! 0! N⁰)¹ = 1`.
Catalogue: rt-def-number-u. -/
theorem characteristicBound_nil (N : ℕ) : cs.characteristicBound N [] = 1 := by
  simp [characteristicBound, bottSamelsonMaxRank_nil, bottSamelsonMaxExponentSum_nil]

/-- `U((s)) = 1!(1! 0! N^{1 + 2·1})¹ = N³` (`l = 1`, `r = 1`, `d = 1`).
Catalogue: rt-def-number-u. -/
theorem characteristicBound_singleton (N : ℕ) (i : B) : cs.characteristicBound N [i] = N ^ 3 := by
  simp [characteristicBound, bottSamelsonMaxRank_singleton, bottSamelsonMaxExponentSum_singleton]

/-- `U(e) = U(∅) = 1` for every `N`: `∅` is the only reduced expression of `e` (with `N = 0` a
non-reduced `(s, s)` would give `U = 0`).
Catalogue: rt-def-number-u-2. -/
theorem reducedCharacteristicBound_one (N : List B → ℕ) :
    cs.reducedCharacteristicBound N 1 = 1 := by
  have : {U | ∃ s, cs.IsReduced s ∧ cs.wordProd s = 1 ∧ U = cs.characteristicBound (N s) s} =
      {1} := by
    ext U
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hw, rfl⟩
      have : s.length = 0 := by rw [← hs, hw, length_one]
      rw [List.length_eq_zero_iff] at this
      subst this
      exact characteristicBound_nil cs _
    · rintro rfl
      exact ⟨[], by simp [IsReduced], wordProd_nil cs, (characteristicBound_nil cs _).symm⟩
  rw [reducedCharacteristicBound, this, csInf_singleton]

open Polynomial.Chebyshev in
/-- For `m ≥ 3` and `t = 2 cos(2π/m)`, the Chebyshev coefficients in Mathlib's formula for
`(σ_a σ_b)^m` vanish. -/
lemma chebyshev_coeffs_eq_zero (m : ℕ) (hm : 3 ≤ m) :
    let t := (S ℝ 1).eval (2 * Real.cos (2 * Real.pi / m))
    (S ℝ ((m - 2 : ℤ) / 2)).eval t * ((S ℝ ((m - 1 : ℤ) / 2)).eval t +
        (S ℝ ((m - 3 : ℤ) / 2)).eval t) = 0 ∧
      (S ℝ ((m - 1 : ℤ) / 2)).eval t * ((S ℝ ((m : ℤ) / 2)).eval t +
        (S ℝ ((m - 2 : ℤ) / 2)).eval t) = 0 := by
  intro t
  set θ := 2 * Real.pi / m with hθ
  have ht : t = 2 * Real.cos θ := by simp only [t, θ, S_one, Polynomial.eval_X]
  have hm0 : (0 : ℝ) < m := by positivity
  have hsin : Real.sin θ ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [hθ, div_lt_iff₀ hm0]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have key : ∀ n : ℤ, (S ℝ n).eval t = Real.sin ((n + 1) * θ) / Real.sin θ := fun n => by
    rw [ht, eq_div_iff hsin, S_two_mul_real_cos]
  have hmθ : (m : ℝ) * θ = 2 * Real.pi := by rw [hθ]; field_simp
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : ((2 * k : ℕ) - 2 : ℤ) / 2 = k - 1 := by push_cast; omega
    have h2 : ((2 * k : ℕ) - 1 : ℤ) / 2 = k - 1 := by push_cast; omega
    have hz : (S ℝ (k - 1)).eval t = 0 := by
      rw [key, div_eq_zero_iff]; left
      have : (((k - 1 : ℤ) : ℝ) + 1) * θ = Real.pi := by
        push_cast at hmθ ⊢; linarith
      rw [this, Real.sin_pi]
    rw [h1, h2, hz]; simp
  · have h1 : ((2 * k + 1 : ℕ) - 1 : ℤ) / 2 = k := by push_cast; omega
    have h2 : ((2 * k + 1 : ℕ) - 3 : ℤ) / 2 = k - 1 := by push_cast; omega
    have h3 : ((2 * k + 1 : ℕ) : ℤ) / 2 = k := by push_cast; omega
    have h4 : ((2 * k + 1 : ℕ) - 2 : ℤ) / 2 = k - 1 := by push_cast; omega
    have hz : (S ℝ k).eval t + (S ℝ (k - 1)).eval t = 0 := by
      rw [key, key, ← add_div, div_eq_zero_iff]; left
      have : (((k - 1 : ℤ) : ℝ) + 1) * θ = 2 * Real.pi - ((k : ℝ) + 1) * θ := by
        push_cast at hmθ ⊢; linarith
      rw [this, Real.sin_two_pi_sub]; push_cast; ring
    rw [h1, h2, h3, h4, hz]; simp

/-- The coroot `v ↦ 2 Σ_b (−cos(π / M a b)) v_b` of the geometric representation. -/
def geometricCoroot (M : CoxeterMatrix B) (a : B) : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun b => 2 * -Real.cos (Real.pi / (M a b : ℝ))

lemma geometricCoroot_single (a b : B) :
    geometricCoroot M a (Finsupp.single b 1) = 2 * -Real.cos (Real.pi / (M a b : ℝ)) := by
  simp [geometricCoroot]

lemma geometricCoroot_self (a : B) : geometricCoroot M a (Finsupp.single a 1) = 2 := by
  simp [geometricCoroot]

/-- The reflection `σ_a` of the geometric representation. -/
def geometricReflection (M : CoxeterMatrix B) (a : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  Module.reflection (geometricCoroot_self (M := M) a)

lemma geometricReflection_inv (a : B) : (geometricReflection M a)⁻¹ = geometricReflection M a :=
  Module.reflection_inv _

open Polynomial.Chebyshev in
lemma isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [M.diagonal, pow_one]
    nth_rw 2 [← geometricReflection_inv]
    exact mul_inv_cancel _
  by_cases h0 : M a b = 0
  · rw [h0, pow_zero]
  have hm2 : 2 ≤ M a b := by
    have := M.off_diagonal a b hab; omega
  have hba : M b a = M a b := M.symmetric b a
  refine LinearEquiv.ext fun z => ?_
  show _ = z
  unfold geometricReflection
  rw [Module.reflection_mul_reflection_pow_apply (geometricCoroot_self a)
    (geometricCoroot_self b) (M a b) z]
  rw [geometricCoroot_single, geometricCoroot_single, hba]
  set m := M a b
  rcases hm2.eq_or_lt with h2 | h3
  · rw [← h2]
    simp only [Nat.cast_ofNat]
    norm_num [S_zero, S_one, S_neg_one, Real.cos_pi_div_two]
    module
  · have hc : 2 * -Real.cos (Real.pi / m) * (2 * -Real.cos (Real.pi / m)) - 2 =
        (S ℝ 1).eval (2 * Real.cos (2 * Real.pi / m)) := by
      rw [S_one, Polynomial.eval_X, mul_div_assoc, Real.cos_two_mul]; ring
    obtain ⟨e1, e2⟩ := chebyshev_coeffs_eq_zero m h3
    rw [hc, e1, e2]; simp

/-- Distinct indices give distinct simple reflections (`σ_i e_i = −e_i ≠ σ_j e_i`). -/
theorem simple_injective : Function.Injective cs.simple := by
  intro i j h
  by_contra hij
  have h' := congrArg
    (fun w => (cs.lift ⟨geometricReflection M, isLiftable_geometricReflection⟩ w)
      (Finsupp.single i 1) i) h
  simp only [CoxeterSystem.lift_apply_simple, geometricReflection, Module.reflection_apply,
    geometricCoroot_self, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same] at h'
  have h0 : (Finsupp.single j (1 : ℝ)) i = 0 := by simp [Ne.symm hij]
  rw [h0] at h'
  norm_num at h'

/-- `U(s) = U((s)) = N((s))³` for a simple reflection `s`: `(s)` is the only reduced expression
of `s` (not merely an admissible one).
Catalogue: rt-def-number-u-2. -/
theorem reducedCharacteristicBound_simple (N : List B → ℕ) (i : B) :
    cs.reducedCharacteristicBound N (cs.simple i) = N [i] ^ 3 := by
  have : {U | ∃ s, cs.IsReduced s ∧ cs.wordProd s = cs.simple i ∧
      U = cs.characteristicBound (N s) s} = {N [i] ^ 3} := by
    ext U
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hw, rfl⟩
      have hl : s.length = 1 := by rw [← hs, hw, length_simple]
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [wordProd_singleton] at hw
      obtain rfl := simple_injective cs hw
      exact characteristicBound_singleton cs _ j
    · rintro rfl
      exact ⟨[i], by simp [IsReduced, wordProd, length_simple], by simp [wordProd],
        (characteristicBound_singleton cs _ i).symm⟩
  rw [reducedCharacteristicBound, this, csInf_singleton]

end CoxeterSystem.LefschetzSanity
