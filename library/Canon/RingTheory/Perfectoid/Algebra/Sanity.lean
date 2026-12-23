import Canon.RingTheory.Perfectoid.Algebra
import Canon.NT.Witnesses.RingTheory.Perfectoid.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.Integral

open Filter Topology TensorProduct CategoryTheory

universe u v w

noncomputable section

section Helpers

/-- The zero ring is ultrametric. -/
instance : IsUltrametricDist PUnit.{u + 1} :=
  ⟨fun x y z => by
    simp only [Subsingleton.elim x y, Subsingleton.elim y z, dist_self, max_self, le_refl]⟩

/-- The zero ring is complete. -/
instance : CompleteSpace PUnit.{u + 1} :=
  ⟨fun {f} _ => ⟨PUnit.unit, Filter.le_def.2 fun s hs => by
    have : s = Set.univ := Set.eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y PUnit.unit]; exact mem_of_mem_nhds hs
    rw [this]; exact Filter.univ_mem⟩⟩

/-- In a zero ring every set is bounded. -/
theorem isBounded_of_subsingleton {A : Type*} [CommRing A] [TopologicalSpace A] [Subsingleton A]
    (S : Set A) : TopologicalRing.IsBounded S := fun U hU =>
  ⟨U, hU, fun v _ s _ => by rw [Subsingleton.elim (v * s) 0]; exact mem_of_mem_nhds hU⟩

/-- The zero module is almost flat. -/
theorem almostFlat_punit {A : Type u} [CommRing A] (I : Ideal A) :
    Module.AlmostFlat I PUnit.{v + 1} := by
  intro X Y _ _ _ _ f _ t _ ε _
  have key : ∀ u : PUnit.{v + 1} ⊗[A] X, u = 0 := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => rfl
    | tmul a x => rw [Subsingleton.elim a 0, zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [key t, smul_zero]

/-- The closed unit ball of a normed ring is bounded. -/
theorem isBounded_closedBall {A : Type*} [NormedCommRing A] :
    TopologicalRing.IsBounded (Metric.closedBall (0 : A) 1) := by
  intro U hU
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun v hv s hs => hU' ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [mem_closedBall_zero_iff] at hs
  calc ‖v * s‖ ≤ ‖v‖ * ‖s‖ := norm_mul_le _ _
    _ ≤ ‖v‖ * 1 := by gcongr
    _ < ε := by rwa [mul_one]

/-- In a nontrivially normed field, `K° = {x | ‖x‖ ≤ 1}`. -/
theorem powerBounded_eq_closedBall {F : Type*} [NontriviallyNormedField F] :
    powerBounded F = Metric.closedBall (0 : F) 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro (hx : TopologicalRing.IsBounded _)
    by_contra h
    obtain ⟨V, hV, hVU⟩ := hx (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨v, hv0, hvδ⟩ := NormedField.exists_norm_lt F hδ
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖v‖) (not_le.1 h)
    have := hVU v (hδV (mem_ball_zero_iff.2 hvδ)) (x ^ n) ⟨n, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ hv0] at hn
    linarith [mul_comm ‖v‖ (‖x‖ ^ n)]
  · intro hx
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isBounded_closedBall U hU
    refine ⟨V, hV, fun v hv s hs => hVU v hv s ?_⟩
    obtain ⟨n, rfl⟩ := hs
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx

end Helpers

section Moved

namespace PerfectoidField.PseudoUniformizerRoots

variable {K : Type u} [NormedField K] {p : ℕ} (ϖ : PerfectoidField.PseudoUniformizerRoots K p)

/-- Every root `ϖ^{1/pⁿ}` has `|ϖ^{1/pⁿ}| < 1`. -/
theorem norm_root_lt_one (n : ℕ) : ‖ϖ.root n‖ < 1 := by
  have hp : p ≠ 0 := by
    rintro rfl
    have h := ϖ.norm_root_zero_lt_one
    rw [← ϖ.root_succ_pow 0, pow_zero, norm_one] at h
    exact lt_irrefl _ h
  induction n with
  | zero => exact ϖ.norm_root_zero_lt_one
  | succ n ih =>
    rw [← ϖ.root_succ_pow n, norm_pow] at ih
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp).1 ih

end PerfectoidField.PseudoUniformizerRoots

namespace PerfectoidAlgebra

variable {K : Type u} [NormedField K] {p : ℕ} (R : Type v) [NormedCommRing R] [NormedAlgebra K R]
  (ϖ : PerfectoidField.PseudoUniformizerRoots K p)
  (hϖ : ∀ n, algebraMap K R (ϖ.root n) ∈ powerBounded R)

/-- In a Banach `K`-algebra the image of `c ∈ K°` (`|c| ≤ 1`) is power-bounded. -/
theorem algebraMap_mem_powerBounded {c : K} (hc : ‖c‖ ≤ 1) : algebraMap K R c ∈ powerBounded R := by
  show TopologicalRing.IsBounded _
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball 0 (ε / (‖(1 : R)‖ + 1)), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  apply hεU
  rw [mem_ball_zero_iff] at hv ⊢
  have h1 : ‖algebraMap K R c ^ n‖ ≤ ‖(1 : R)‖ := by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
  calc ‖v * algebraMap K R c ^ n‖ ≤ ‖v‖ * ‖algebraMap K R c ^ n‖ := norm_mul_le _ _
    _ ≤ ‖v‖ * (‖(1 : R)‖ + 1) := by gcongr; linarith
    _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hv

/-- The roots `ϖ^{1/pⁿ}` lie in `R°` for every Banach `K`-algebra `R` (the hypothesis
`hϖ` of the tilt). -/
theorem root_mem_powerBounded (n : ℕ) : algebraMap K R (ϖ.root n) ∈ powerBounded R :=
  algebraMap_mem_powerBounded R (ϖ.norm_root_lt_one n).le

include ϖ in
/-- A power-bounded element of a Banach `K`-algebra has norm-bounded powers. -/
theorem exists_norm_pow_le_of_mem_powerBounded {x : R} (hx : x ∈ powerBounded R) :
    ∃ M, ∀ n, ‖x ^ n‖ ≤ M := by
  obtain ⟨V, hV, hVU⟩ := hx (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have h0 : 0 < ‖ϖ.root 0‖ := norm_pos_iff.2 ϖ.root_zero_ne_zero
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (‖(1 : R)‖ + 1) by positivity)
    ϖ.norm_root_zero_lt_one
  have hpos : 0 < ‖ϖ.root 0‖ ^ m := by positivity
  refine ⟨(‖ϖ.root 0‖ ^ m)⁻¹, fun n => ?_⟩
  have hv : algebraMap K R (ϖ.root 0 ^ m) ∈ V := hδV (by
    rw [mem_ball_zero_iff, Algebra.algebraMap_eq_smul_one, norm_smul, norm_pow]
    calc ‖ϖ.root 0‖ ^ m * ‖(1 : R)‖ ≤ ‖ϖ.root 0‖ ^ m * (‖(1 : R)‖ + 1) := by gcongr; linarith
      _ < δ := by rwa [lt_div_iff₀ (by positivity)] at hm)
  have h := hVU _ hv _ ⟨n, rfl⟩
  rw [mem_ball_zero_iff, ← Algebra.smul_def, norm_smul, norm_pow] at h
  rw [← one_div, le_div_iff₀ hpos, mul_comm]
  exact h.le

include ϖ in
/-- In an ultrametric Banach `K`-algebra every element of `R°` has norm-bounded powers. -/
theorem exists_norm_pow_le_of_mem_integers [IsUltrametricDist R] {x : R} (hx : x ∈ integers R) :
    ∃ M, ∀ n, ‖x ^ n‖ ≤ M := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact exists_norm_pow_le_of_mem_powerBounded R ϖ hx
  | zero => exact ⟨‖(1 : R)‖, fun n => by
      cases n with
      | zero => rw [pow_zero]
      | succ n => rw [zero_pow n.succ_ne_zero, norm_zero]; exact norm_nonneg _⟩
  | one => exact ⟨‖(1 : R)‖, fun n => by rw [one_pow]⟩
  | neg x _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M, fun n => ?_⟩
    rw [neg_pow]
    rcases neg_one_pow_eq_or R n with h | h <;> rw [h] <;>
      simp only [one_mul, neg_one_mul, norm_neg] <;> exact hM n
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
    refine ⟨M * N, fun n => ?_⟩
    rw [add_pow]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans
      ((norm_mul_le _ _).trans (mul_le_mul (hM m) (hN _) (norm_nonneg _) hM0))
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M * N, fun n => ?_⟩
    rw [mul_pow]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hM n) (hN n) (norm_nonneg _) ((norm_nonneg _).trans (hM 0)))

/-- `CharP (R°/ϖ) p` for every nonzero ultrametric Banach `K`-algebra `R`: `p ∈ ϖR°` as
`|p| ≤ |ϖ|`, and `ϖ` is not a unit of `R°` as `|ϖ| < 1`. -/
theorem charP_quotient [Fact p.Prime] [IsUltrametricDist R] [Nontrivial R] :
    CharP (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) p := by
  have hϖ0 : ϖ.root 0 ≠ 0 := ϖ.root_zero_ne_zero
  have : Nontrivial (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have h1 : algebraMap K R (ϖ.root 0) * ((u⁻¹ : (integers R)ˣ) : integers R) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rwa [hu] at this
    obtain ⟨M, hM⟩ := exists_norm_pow_le_of_mem_integers R ϖ
      ((u⁻¹ : (integers R)ˣ) : integers R).2
    have h1pos : 0 < ‖(1 : R)‖ := norm_pos_iff.2 one_ne_zero
    have hM0 : 0 < M := h1pos.trans_le (by simpa only [pow_zero] using hM 0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hM0) ϖ.norm_root_zero_lt_one
    have h2 : (1 : R) =
        algebraMap K R (ϖ.root 0 ^ n) * (((u⁻¹ : (integers R)ˣ) : integers R) : R) ^ n := by
      rw [map_pow, ← mul_pow, h1, one_pow]
    have h3 := norm_mul_le (algebraMap K R (ϖ.root 0 ^ n))
      ((((u⁻¹ : (integers R)ˣ) : integers R) : R) ^ n)
    rw [← h2, Algebra.algebraMap_eq_smul_one, norm_smul, norm_pow] at h3
    have h4 : ‖ϖ.root 0‖ ^ n * ‖(((u⁻¹ : (integers R)ˣ) : integers R) : R) ^ n‖ < 1 :=
      calc _ ≤ ‖ϖ.root 0‖ ^ n * M := by gcongr; exact hM n
        _ < M⁻¹ * M := by gcongr
        _ = 1 := inv_mul_cancel₀ hM0.ne'
    nlinarith
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  refine ⟨⟨algebraMap K R ((p : K) / ϖ.root 0),
    Subring.subset_closure (algebraMap_mem_powerBounded R ?_)⟩, Subtype.ext ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 hϖ0)]
    exact ϖ.norm_natCast_le
  · change algebraMap K R ((p : K) / ϖ.root 0) * algebraMap K R (ϖ.root 0) = _
    rw [← map_mul, div_mul_cancel₀ _ hϖ0, map_natCast]
    norm_cast

end PerfectoidAlgebra

end Moved

section FieldIntegers

namespace NormedField

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- `c ∈ K°` iff `|c| ≤ 1`. -/
theorem mem_valuation_integer_iff {x : K} :
    x ∈ (NormedField.valuation (K := K)).integer ↔ ‖x‖ ≤ 1 := by
  change ‖x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- An element of `K°` with `|a| < 1` is not a unit of `K°`. -/
theorem not_isUnit_of_norm_lt_one {a : (NormedField.valuation (K := K)).integer}
    (ha : ‖(a : K)‖ < 1) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  set b : (NormedField.valuation (K := K)).integer := ↑u⁻¹
  have h1 : ((u : (NormedField.valuation (K := K)).integer) : K) * (b : K) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h2 : ‖(b : K)‖ ≤ 1 := mem_valuation_integer_iff.1 b.2
  have h3 := congrArg norm h1
  rw [norm_mul, norm_one] at h3
  nlinarith [norm_nonneg ((u : (NormedField.valuation (K := K)).integer) : K), norm_nonneg (b : K)]

/-- In `K°`, `x ∈ (a)ⁿ` iff `|x| ≤ |a|ⁿ` (for `a ≠ 0`). -/
theorem valuation_integer_mem_span_singleton_pow_iff
    {a : (NormedField.valuation (K := K)).integer} (ha : (a : K) ≠ 0) (n : ℕ)
    (x : (NormedField.valuation (K := K)).integer) :
    x ∈ Ideal.span {a} ^ n ↔ ‖(x : K)‖ ≤ ‖(a : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have han : ((a ^ n : (NormedField.valuation (K := K)).integer) : K) ≠ 0 := by
    rw [SubmonoidClass.coe_pow]; exact pow_ne_zero n ha
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (mem_valuation_integer_iff.1 c.2)
  · intro h
    refine ⟨⟨(x : K) / ((a ^ n : (NormedField.valuation (K := K)).integer) : K),
      mem_valuation_integer_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, SubmonoidClass.coe_pow, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · change (x : K) / ((a ^ n : (NormedField.valuation (K := K)).integer) : K) *
        ((a ^ n : (NormedField.valuation (K := K)).integer) : K) = x
      rw [div_mul_cancel₀ _ han]

/-- `x ≡ y mod (a)ⁿ` in `K°` iff `|x - y| ≤ |a|ⁿ`. -/
theorem valuation_integer_smodEq_iff {a : (NormedField.valuation (K := K)).integer}
    (ha : (a : K) ≠ 0) (n : ℕ) (x y : (NormedField.valuation (K := K)).integer) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule (NormedField.valuation (K := K)).integer
      (NormedField.valuation (K := K)).integer)] ↔ ‖(x : K) - y‖ ≤ ‖(a : K)‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
    valuation_integer_mem_span_singleton_pow_iff ha, AddSubgroupClass.coe_sub]

/-- For `K` complete, `K°` is `a`-adically complete for `0 < |a| < 1`. -/
theorem isAdicComplete_valuation_integer [CompleteSpace K]
    {a : (NormedField.valuation (K := K)).integer} (ha : (a : K) ≠ 0) (ha1 : ‖(a : K)‖ < 1) :
    IsAdicComplete (Ideal.span {a}) (NormedField.valuation (K := K)).integer := by
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · simp_rw [valuation_integer_smodEq_iff ha, ZeroMemClass.coe_zero, sub_zero] at hx
    refine Subtype.ext (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    simpa using (hx n).trans_lt hn
  · simp_rw [valuation_integer_smodEq_iff ha] at hf
    have hc : CauchySeq fun n => (f n : K) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
      exact ⟨N, fun n hn => by rw [dist_eq_norm, norm_sub_rev]; exact (hf hn).trans_lt hN⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : K) - L‖ ≤ ‖(a : K)‖ ^ n := fun n =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (eventually_atTop.2 ⟨n, fun m hm => hf hm⟩)
    have hL1 : L ∈ (NormedField.valuation (K := K)).integer := by
      rw [mem_valuation_integer_iff]
      have := hLn 0
      rw [pow_zero] at this
      calc ‖L‖ = ‖(L - f 0) + (f 0 : K)‖ := by rw [sub_add_cancel]
        _ ≤ max ‖L - f 0‖ ‖(f 0 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact this)
          (mem_valuation_integer_iff.1 (f 0).2)
    exact ⟨⟨L, hL1⟩, fun n => (valuation_integer_smodEq_iff ha n _ _).2 (hLn n)⟩

end NormedField

namespace PerfectoidField.PseudoUniformizerRoots

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {p : ℕ}
  (ϖ : PerfectoidField.PseudoUniformizerRoots K p)

/-- `CharP (K°/ϖ) p`: `p ∈ ϖK°` as `|p| ≤ |ϖ|`, and `ϖ` is not a unit as `|ϖ| < 1`. -/
theorem charP_quotient [Fact p.Prime] :
    CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p := by
  have : Nontrivial ((NormedField.valuation (K := K)).integer ⧸
      Ideal.span {ϖ.rootInteger 0}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact NormedField.not_isUnit_of_norm_lt_one ϖ.norm_root_zero_lt_one
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  refine ⟨⟨(p : K) / ϖ.root 0, NormedField.mem_valuation_integer_iff.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 ϖ.root_zero_ne_zero)]
    exact ϖ.norm_natCast_le
  · change (p : K) / ϖ.root 0 * ϖ.root 0 = _
    rw [div_mul_cancel₀ _ ϖ.root_zero_ne_zero]
    norm_cast

/-- `(ϖ^{1/pⁿ})^{pⁿ} = ϖ` in `K°`. -/
theorem rootInteger_pow_pow (n : ℕ) : ϖ.rootInteger n ^ p ^ n = ϖ.rootInteger 0 := by
  refine Subtype.ext ?_
  rw [SubmonoidClass.coe_pow]
  change ϖ.root n ^ p ^ n = ϖ.root 0
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ', pow_mul, ϖ.root_succ_pow n, ih]

/-- `(ϖ♭)♯ = ϖ` (the lifts `ϖ^{1/pⁿ}` have `pⁿ`-th power exactly `ϖ`). -/
theorem sharp_flat [Fact p.Prime]
    [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
    [IsAdicComplete (Ideal.span {ϖ.rootInteger 0}) (NormedField.valuation (K := K)).integer] :
    PerfectoidField.TiltIntegers.sharp NormedField.valuation p (ϖ.rootInteger 0) ϖ.flat =
      ϖ.rootInteger 0 :=
  Perfection.teichmuller_spec fun n =>
    ⟨ϖ.rootInteger n, rfl, by rw [ϖ.rootInteger_pow_pow n]; exact SModEq.refl _⟩

/-- `ϖ♭` is admissible (`|(ϖ♭)♯| = |ϖ|`), the hypothesis of `PerfectoidField.Tilt`. -/
theorem isAdmissible_flat [Fact p.Prime]
    [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
    [IsAdicComplete (Ideal.span {ϖ.rootInteger 0}) (NormedField.valuation (K := K)).integer] :
    PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p (ϖ.rootInteger 0) ϖ.flat :=
  ⟨ϖ.root_zero_ne_zero, by rw [ϖ.sharp_flat]⟩

end PerfectoidField.PseudoUniformizerRoots

end FieldIntegers

section Categories

/-- Characterisation: in `K-Perf` every object maps to a zero algebra, the map built here (so the
zero algebra is weakly terminal). Catches `K-Perf` with the morphisms reversed (the map
`X → 0` is not a morphism `X ⟶ 0`). -/
theorem PerfectoidAlgebraCat.nonempty_hom_of_subsingleton {K : Type u} [NormedField K] {p : ℕ}
    [IsPerfectoidField K p] (X Y : PerfectoidAlgebraCat.{u, v} K p) [Subsingleton Y.carrier] :
    Nonempty (X ⟶ Y) :=
  ⟨(show X.carrier →A[K] Y.carrier from
    { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
      map_mul' := fun _ _ => Subsingleton.elim _ _, map_zero' := rfl,
      map_add' := fun _ _ => Subsingleton.elim _ _,
      commutes' := fun _ => Subsingleton.elim _ _, cont := continuous_const })⟩

end Categories

section PerfectoidAlgebra

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance] NT.Witnesses.RingTheory.Perfectoid.Field.isPerfectoidField_padicComplex

/-- The perfectoid field `ℂ_p`, as a Banach algebra over itself, is a perfectoid
`ℂ_p`-algebra (`ℂ_p° = {‖x‖ ≤ 1}` open and bounded; `p`-th roots exist). Catches a Frobenius
clause requiring `Φ` bijective (`ϖ^{1/p}` is in its kernel mod `ϖ`). -/
theorem isPerfectoidAlgebra_padicComplex : IsPerfectoidAlgebra ℂ_[p] p ℂ_[p] := by
  have hpb := powerBounded_eq_closedBall (F := ℂ_[p])
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_, ⟨(p : ℂ_[p]), hp0, ?_, le_rfl, fun x hx => ?_⟩⟩
  · rw [hpb]; exact IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) one_ne_zero
  · rw [hpb]; exact isBounded_closedBall
  · have := NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_natCast_lt_one p
    rwa [NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_apply] at this
  · rw [hpb, mem_closedBall_zero_iff] at hx
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
    refine ⟨y, ?_, 0, by rw [hpb]; exact Metric.mem_closedBall_self zero_le_one,
      by rw [hy, mul_zero, add_zero]⟩
    rw [hpb, mem_closedBall_zero_iff]
    have h : ‖y‖ ^ p ≤ 1 := by rwa [← norm_pow, hy]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 h

/-- Degenerate case: the zero algebra is a perfectoid `ℂ_p`-algebra (the terminal object of
`ℂ_p-Perf`). Catches a definition requiring `R ≠ 0`. -/
theorem isPerfectoidAlgebra_punit : IsPerfectoidAlgebra ℂ_[p] p PUnit := by
  have huniv : powerBounded PUnit = Set.univ :=
    Set.eq_univ_of_forall fun _ => isBounded_of_subsingleton _
  refine ⟨by rw [huniv]; exact isOpen_univ, isBounded_of_subsingleton _,
    ⟨(p : ℂ_[p]), Nat.cast_ne_zero.2 hp.out.ne_zero, ?_, le_rfl, fun x _ => ⟨x, ?_, x, ?_, ?_⟩⟩⟩
  · have := NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_natCast_lt_one p
    rwa [NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_apply] at this
  · rw [huniv]; trivial
  · rw [huniv]; trivial
  · exact Subsingleton.elim _ _

/-- The zero algebra as an object of `ℂ_p-Perf`. -/
def perfectoidAlgebraCatPunit : PerfectoidAlgebraCat.{0, 0} ℂ_[p] p :=
  ⟨PUnit, isPerfectoidAlgebra_punit p⟩

/-- Characterisation: the zero algebra is a terminal object of `ℂ_p-Perf`. Catches `K-Perf` with
the morphisms reversed (no map `0 → ℂ_p`). -/
def PerfectoidAlgebraCat.isTerminalPunit : Limits.IsTerminal (perfectoidAlgebraCatPunit p) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X => (show X.carrier →A[ℂ_[p]] PUnit from
      { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl,
        cont := continuous_const }))
    (fun X f => ContinuousAlgHom.ext (f := (show X.carrier →A[ℂ_[p]] PUnit from f))
      fun _ => Subsingleton.elim _ _)

/-- Characterisation (as a proposition): the zero algebra is a terminal object of `ℂ_p-Perf`.
Catches `K-Perf` with the morphisms reversed (no map `0 → ℂ_p`). -/
theorem PerfectoidAlgebraCat.nonempty_isTerminal_punit :
    Nonempty (Limits.IsTerminal (perfectoidAlgebraCatPunit p)) :=
  ⟨PerfectoidAlgebraCat.isTerminalPunit p⟩

/-- Characterisation: every object of `ℂ_p-Perf` maps to the zero algebra, the map built here.
Catches `K-Perf` with the morphisms reversed (there is no map `0 → ℂ_p`). -/
theorem PerfectoidAlgebraCat.nonempty_hom_punit (X : PerfectoidAlgebraCat.{0, 0} ℂ_[p] p) :
    Nonempty (X ⟶ perfectoidAlgebraCatPunit p) :=
  ⟨(show X.carrier →A[ℂ_[p]] PUnit from
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl,
      cont := continuous_const })⟩

/-- Test in `K-Perf`: `ℂ_p` is an object of `ℂ_p-Perf`. -/
theorem nonempty_perfectoidAlgebraCat_padicComplex :
    Nonempty (PerfectoidAlgebraCat.{0, 0} ℂ_[p] p) :=
  ⟨⟨ℂ_[p], isPerfectoidAlgebra_padicComplex p⟩⟩

/-- Standard example: the perfectoid field `ℂ₂`, as a Banach algebra over itself, is a perfectoid
`ℂ₂`-algebra (Scholze, *Perfectoid spaces*, §5: every perfectoid field `K` is a perfectoid
`K`-algebra; here `K = ℂ₂`, every parameter concrete). -/
theorem isPerfectoidAlgebra_padicComplexTwo : IsPerfectoidAlgebra ℂ_[2] 2 ℂ_[2] :=
  isPerfectoidAlgebra_padicComplex 2

/-- Standard example: `ℂ₂` as an object of `ℂ₂-Perf` (Scholze, *Perfectoid spaces*, §5, p. 22). -/
def perfectoidAlgebraCatPadicComplexTwo : PerfectoidAlgebraCat.{0, 0} ℂ_[2] 2 :=
  ⟨ℂ_[2], isPerfectoidAlgebra_padicComplexTwo⟩

end PerfectoidAlgebra

section Almost

/-- Non-instance: `ℤ/4` (`= ℤ₂/ϖ`, `ϖ^{1/2} = 2`, `𝔪 = (2)`) is not a perfectoid almost
algebra: `2 · 1` is not a square mod `4`. Catches a definition without Frobenius surjectivity (`ℤ/4` is flat, complete and satisfies the kernel clause). -/
theorem not_isPerfectoidAlmost_zmod_four :
    ¬ Algebra.IsPerfectoidAlmost 2 (Ideal.span {(2 : ZMod 4)}) 2 (ZMod 4) := by
  rintro ⟨-, -, hs, -⟩
  obtain ⟨y, c, h⟩ := hs 1 2 (Ideal.mem_span_singleton_self 2)
  have h4 : algebraMap (ZMod 4) (ZMod 4) (2 ^ 2) = 0 := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]; decide
  rw [h4, zero_mul, add_zero, smul_eq_mul, mul_one] at h
  revert h; revert y; decide

/-- Degenerate case: the zero algebra is a perfectoid almost algebra (terminal in `K°ᵃ-Perf`). -/
theorem isPerfectoidAlmost_punit {V : Type u} [CommRing V] (p : ℕ) (𝔪 : Ideal V) (ϖ' : V) :
    Algebra.IsPerfectoidAlmost p 𝔪 ϖ' PUnit.{v + 1} :=
  ⟨almostFlat_punit 𝔪, inferInstance, fun _ _ _ => ⟨0, 0, Subsingleton.elim _ _⟩,
    fun _ _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-instance: `ℤ/4` over `V = ℤ`, `ϖ' = 2`, `𝔪 = (2)` is not a perfectoid almost `ℤ/4`-algebra:
`2` is not a square mod `4`. Catches a definition without Frobenius surjectivity. -/
theorem not_isPerfectoidAlmostQuotient_int :
    ¬ Algebra.IsPerfectoidAlmostQuotient 2 (Ideal.span {(2 : ℤ)}) 2
      (ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2}) := by
  rintro ⟨-, hs, -⟩
  obtain ⟨y, hy⟩ := hs 1 2 (Ideal.mem_span_singleton_self 2)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [smul_eq_mul, mul_one, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  have h4 : ((4 : ℕ) : ℤ) = 2 ^ 2 := by norm_num
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - z ^ 2) 4).2 (by rw [h4]; exact hy)
  push_cast at h
  generalize (z : ZMod 4) = w at h
  revert w; decide

/-- Degenerate case: the zero algebra is a perfectoid almost `K°/ϖ`-algebra. -/
theorem isPerfectoidAlmostQuotient_punit {V : Type u} [CommRing V] (p : ℕ) (𝔪 : Ideal V)
    (ϖ' : V) : Algebra.IsPerfectoidAlmostQuotient p 𝔪 ϖ' PUnit.{v + 1} :=
  ⟨almostFlat_punit _, fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩,
    fun _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Degenerate object: the almostification of the zero algebra is an object of `K°ᵃ-Perf`. -/
theorem PerfectoidAlmostCat.punit {V : Type u} [CommRing V] (p : ℕ) (𝔪 : Ideal V) (ϖ' : V) :
    (fun X : Ideal.AlmostAlgebraCat.{u, u} 𝔪 => ∃ B : CommAlgCat.{u} V,
      Algebra.IsPerfectoidAlmost p 𝔪 ϖ' B ∧ Nonempty ((Ideal.almostificationAlgebra 𝔪).obj B ≅ X))
      ((Ideal.almostificationAlgebra 𝔪).obj (CommAlgCat.of V PUnit.{u + 1})) :=
  ⟨CommAlgCat.of V PUnit.{u + 1}, isPerfectoidAlmost_punit p 𝔪 ϖ', ⟨Iso.refl _⟩⟩

/-- Degenerate object: the zero almost algebra as an object of `K°ᵃ-Perf`. -/
def perfectoidAlmostCatPunit {V : Type u} [CommRing V] (p : ℕ) (𝔪 : Ideal V) (ϖ' : V) :
    Ideal.PerfectoidAlmostCat.{u, u} p 𝔪 ϖ' :=
  ⟨_, PerfectoidAlmostCat.punit p 𝔪 ϖ'⟩

/-- Degenerate object: the almostification of the zero algebra is an object of `(K°ᵃ/ϖ)-Perf`. -/
def perfectoidAlmostQuotientCatPunit {V : Type u} [CommRing V] (p : ℕ) (𝔪 : Ideal V) (ϖ' : V) :
    Ideal.PerfectoidAlmostQuotientCat.{u, u} p 𝔪 ϖ' :=
  ⟨(Ideal.almostificationAlgebra _).obj (CommAlgCat.of _ PUnit.{u + 1}),
    CommAlgCat.of _ PUnit.{u + 1}, isPerfectoidAlmostQuotient_punit p 𝔪 ϖ', ⟨Iso.refl _⟩⟩

/-- Degenerate object (as a proposition): the almostification of the zero algebra is an object of
`(K°ᵃ/ϖ)-Perf`. -/
theorem PerfectoidAlmostQuotientCat.exists_obj_punit {V : Type u} [CommRing V] (p : ℕ)
    (𝔪 : Ideal V) (ϖ' : V) :
    ∃ X : Ideal.PerfectoidAlmostQuotientCat.{u, u} p 𝔪 ϖ',
      X.obj = (Ideal.almostificationAlgebra _).obj
        (CommAlgCat.of (V ⧸ Ideal.span {ϖ' ^ p}) PUnit.{u + 1}) :=
  ⟨perfectoidAlmostQuotientCatPunit p 𝔪 ϖ', rfl⟩

end Almost

section Tilt

variable {K : Type u} [NormedField K] {p : ℕ} (R : Type v) [NormedCommRing R] [NormedAlgebra K R]
  (ϖ : PerfectoidField.PseudoUniformizerRoots K p)
  (hϖ : ∀ n, algebraMap K R (ϖ.root n) ∈ powerBounded R)

/-- Characterisation: `ϖ♭` has zeroth coordinate `ϖ ≡ 0 mod ϖ`, i.e. `(ϖ♭)♯ ≡ ϖ`. Catches
`ϖ♭` replaced by `(ϖ♭)^{1/p}`. -/
theorem PerfectoidAlgebra.ϖflat_val_zero : Subtype.val (PerfectoidAlgebra.ϖflat R ϖ hϖ) 0 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- Characterisation: `ϖ♭` becomes a unit in the tilt `R♭`. Catches a tilt that does not invert
`ϖ♭` (for instance `R♭ = A♭`). -/
theorem PerfectoidAlgebra.isUnit_algebraMap_ϖflat [Fact p.Prime]
    [CharP (PerfectoidAlgebra.integers R ⧸ Ideal.span {PerfectoidAlgebra.rootInt R ϖ hϖ 0}) p] :
    IsUnit (algebraMap (PerfectoidAlgebra.tiltIntegers R ϖ hϖ) (PerfectoidAlgebra.tilt R ϖ hϖ)
      (PerfectoidAlgebra.ϖflat R ϖ hϖ)) :=
  IsLocalization.Away.algebraMap_isUnit _

variable [IsUltrametricDist K]

/-- Characterisation: `K° → R°` is the restriction of the structure map `K → R`. Catches an
`integersMap` other than `algebraMap` on `K°` (a Frobenius twist `c ↦ cᵖ`, or `0 ↦ …`). -/
theorem PerfectoidAlgebra.coe_integersMap (c : (NormedField.valuation (K := K)).integer) :
    (PerfectoidAlgebra.integersMap R c : R) = algebraMap K R c :=
  rfl

variable [Fact p.Prime]
  [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
  [CharP (PerfectoidAlgebra.integers R ⧸ Ideal.span {PerfectoidAlgebra.rootInt R ϖ hϖ 0}) p]

/-- Characterisation: `K♭° → A♭` sends `ϖ♭ = (ϖ^{1/pⁿ} mod ϖ)ₙ ∈ K♭°` to `ϖ♭ ∈ A♭`. Catches a
`tiltIntegersMap` through a Frobenius twist (`ϖ♭ ↦ (ϖ♭)ᵖ`) or a shifted index. -/
theorem PerfectoidAlgebra.tiltIntegersMap_flat :
    PerfectoidAlgebra.tiltIntegersMap R ϖ hϖ ϖ.flat = PerfectoidAlgebra.ϖflat R ϖ hϖ :=
  rfl

/-- Characterisation: `K♭ → R♭` extends `K♭° → A♭`: on `x ∈ K♭°` it is `tiltIntegersMap x`.
Catches a `tiltMap` not induced by `tiltIntegersMap` (true of no arbitrary ring map). -/
theorem PerfectoidAlgebra.tiltMap_algebraMap
    [IsAdicComplete (Ideal.span {ϖ.rootInteger 0}) (NormedField.valuation (K := K)).integer]
    [hadm : Fact (PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p
      (ϖ.rootInteger 0) ϖ.flat)]
    (x : PerfectoidField.TiltIntegers NormedField.valuation p (ϖ.rootInteger 0)) :
    PerfectoidAlgebra.tiltMap R ϖ hϖ (algebraMap _ (PerfectoidField.Tilt NormedField.valuation p
      (ϖ.rootInteger 0) ϖ.flat hadm.out) x) =
      algebraMap (PerfectoidAlgebra.tiltIntegers R ϖ hϖ) (Localization.Away
        (PerfectoidAlgebra.ϖflat R ϖ hϖ)) (PerfectoidAlgebra.tiltIntegersMap R ϖ hϖ x) := by
  unfold PerfectoidAlgebra.tiltMap Localization.awayLift
  exact IsLocalization.Away.lift_eq _ _ _

end Tilt

section PreTiltComparison

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]
  (ϖ : PerfectoidField.PseudoUniformizerRoots K p)

/-- `(ϖ^{1/pⁿ} mod p)ₙ ∈ PreTilt K° p = lim_Φ K°/p`. -/
def PerfectoidField.PseudoUniformizerRoots.preTiltFlat :
    PreTilt (NormedField.valuation (K := K)).integer p :=
  ⟨fun n => Ideal.Quotient.mk _ (ϖ.rootInteger n), fun n => by
    rw [← map_pow]; congr 1; ext
    simp only [PerfectoidField.PseudoUniformizerRoots.rootInteger, SubmonoidClass.coe_pow,
      ϖ.root_succ_pow]⟩

variable [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
  [Fact ¬IsUnit (p : (NormedField.valuation (K := K)).integer)]

/-- Characterisation: `PreTilt K° p → K♭°` sends `(ϖ^{1/pⁿ} mod p)ₙ` to `ϖ♭ = (ϖ^{1/pⁿ} mod ϖ)ₙ`
(for `ϖ = p`: `(p^{1/pⁿ} mod p)ₙ ↦ ϖ♭`). Catches a `preTiltMap` through a Frobenius twist or an
index shift, under which the untilt `W(R♭°) ⊗ K ≅ R` fails. -/
theorem PerfectoidAlgebra.preTiltMap_preTiltFlat :
    PerfectoidAlgebra.preTiltMap ϖ ϖ.preTiltFlat = ϖ.flat :=
  rfl

end PreTiltComparison

section TiltModel

variable (p : ℕ) [hp : Fact p.Prime]

/-- The roots `p^{1/pⁿ} ∈ ℂ_p`. -/
def padicRoot : ℕ → ℂ_[p]
  | 0 => p
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (padicRoot n) hp.out.pos)

/-- `ϖ = p ∈ ℂ_p` with the roots `p^{1/pⁿ}`. -/
def padicRoots : PerfectoidField.PseudoUniformizerRoots ℂ_[p] p where
  root := padicRoot p
  root_succ_pow n :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (padicRoot p n) hp.out.pos)
  root_zero_ne_zero := Nat.cast_ne_zero.2 hp.out.ne_zero
  norm_root_zero_lt_one := by
    have := NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_natCast_lt_one p
    rwa [NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_apply] at this
  norm_natCast_le := le_rfl

/-- Model: `CharP (ℂ_p°/p) p` (from `charP_quotient`), so the tilt `ℂ_p♭` is formed. Catches a
quotient `R°/ϖ` of the wrong characteristic (`ϖ` a unit, or `p ∉ ϖR°`). -/
instance charP_padicComplex :
    CharP (PerfectoidAlgebra.integers ℂ_[p] ⧸ Ideal.span {PerfectoidAlgebra.rootInt ℂ_[p]
      (padicRoots p) (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p)) 0}) p :=
  PerfectoidAlgebra.charP_quotient ℂ_[p] (padicRoots p) _

/-- Model: the tilt `ℂ_p♭` is not the zero ring: `(ϖ♭)ᵏ ≠ 0` in `A♭`, as its coordinate `k` is
`p^{k/pᵏ} mod p` and `|p^{k/pᵏ}| > |p|`. Catches a collapsed tilt (`ϖ♭` nilpotent, `R♭ = 0`). -/
theorem nontrivial_tilt_padicComplex :
    Nontrivial (PerfectoidAlgebra.tilt ℂ_[p] (padicRoots p)
      (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p))) := by
  set hϖ := PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p)
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hpow : ∀ n, (padicRoots p).root n ^ p ^ n = p := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ n ih => rw [pow_succ', pow_mul, (padicRoots p).root_succ_pow n, ih]
  have key : ∀ k, PerfectoidAlgebra.ϖflat ℂ_[p] (padicRoots p) hϖ ^ k ≠ 0 := by
    intro k hk
    have h1 : Perfection.coeff _ p k (PerfectoidAlgebra.ϖflat ℂ_[p] (padicRoots p) hϖ) ^ k = 0 :=
      (map_pow _ _ _).symm.trans ((congrArg (Perfection.coeff _ p k) hk).trans (map_zero _))
    change (Ideal.Quotient.mk _ (PerfectoidAlgebra.rootInt ℂ_[p] (padicRoots p) hϖ k)) ^ k = 0
      at h1
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
    obtain ⟨c, hc⟩ := h1
    have hc' := congrArg Subtype.val hc
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, PerfectoidAlgebra.rootInt,
      Algebra.algebraMap_self, RingHom.id_apply] at hc'
    have hc'' : (c : ℂ_[p]) * p = (padicRoots p).root k ^ k := hc'
    obtain ⟨M, hM⟩ := PerfectoidAlgebra.exists_norm_pow_le_of_mem_integers ℂ_[p] (padicRoots p) c.2
    have hc1 : ‖(c : ℂ_[p])‖ ≤ 1 := not_lt.1 fun h => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
      exact absurd (hM n) (by rw [norm_pow]; exact not_le.2 hn)
    have hr1 : ‖(padicRoots p).root k‖ < 1 := (padicRoots p).norm_root_lt_one k
    have hr0 : 0 < ‖(padicRoots p).root k‖ := norm_pos_iff.2 fun h => hp0 (by
      rw [← hpow k, h, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
    have hlt : ‖(padicRoots p).root k‖ ^ p ^ k < ‖(padicRoots p).root k‖ ^ k :=
      pow_lt_pow_right_of_lt_one₀ hr0 hr1 (Nat.lt_pow_self hp.out.one_lt)
    rw [← norm_pow, ← norm_pow, hpow, ← hc'', norm_mul] at hlt
    exact absurd hlt (not_lt.2 (mul_le_of_le_one_left (norm_nonneg _) hc1))
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' : algebraMap (PerfectoidAlgebra.tiltIntegers ℂ_[p] (padicRoots p) hϖ)
      (PerfectoidAlgebra.tilt ℂ_[p] (padicRoots p) hϖ) 0 =
        algebraMap (PerfectoidAlgebra.tiltIntegers ℂ_[p] (padicRoots p) hϖ) _ 1 := by
    rw [map_zero, map_one]; exact h
  obtain ⟨⟨c, k, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers
    (PerfectoidAlgebra.ϖflat ℂ_[p] (padicRoots p) hϖ)) _).1 h'
  simp only [mul_zero, mul_one] at hc
  exact key k hc.symm

/-- Model: `ϖ♭ ∈ ℂ_p♭°` maps to a unit of the tilt `ℂ_p♭`, for the `K♭`-algebra structure over the
library's tilt `PerfectoidField.Tilt` of `ℂ_p` (its hypotheses taken as instance arguments). -/
theorem isUnit_tiltMap_ϖflat_padicComplex
    [CharP ((NormedField.valuation (K := ℂ_[p])).integer ⧸
      Ideal.span {(padicRoots p).rootInteger 0}) p]
    [IsAdicComplete (Ideal.span {(padicRoots p).rootInteger 0})
      (NormedField.valuation (K := ℂ_[p])).integer]
    [hadm : Fact (PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p
      ((padicRoots p).rootInteger 0) (padicRoots p).flat)] :
    IsUnit (PerfectoidAlgebra.tiltMap ℂ_[p] (padicRoots p)
      (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p))
      (algebraMap _ (PerfectoidField.Tilt NormedField.valuation p ((padicRoots p).rootInteger 0)
        (padicRoots p).flat hadm.out) (padicRoots p).flat)) :=
  (IsLocalization.Away.algebraMap_isUnit _).map _

/-- Model: `CharP (ℂ_p°/p) p` for `K° = {c | |c| ≤ 1}`, a hypothesis of `K♭ = ℂ_p♭`. -/
instance charP_valuation_integer_padicComplex :
    CharP ((NormedField.valuation (K := ℂ_[p])).integer ⧸
      Ideal.span {(padicRoots p).rootInteger 0}) p :=
  (padicRoots p).charP_quotient

/-- Model: `ℂ_p°` is `p`-adically complete, a hypothesis of `K♭ = ℂ_p♭`. -/
instance isAdicComplete_valuation_integer_padicComplex :
    IsAdicComplete (Ideal.span {(padicRoots p).rootInteger 0})
      (NormedField.valuation (K := ℂ_[p])).integer :=
  NormedField.isAdicComplete_valuation_integer (padicRoots p).root_zero_ne_zero
    (padicRoots p).norm_root_zero_lt_one

/-- Model: `ϖ♭ = (p^{1/pⁿ})ₙ` is admissible (`(ϖ♭)♯ = p`), a hypothesis of `K♭ = ℂ_p♭`. -/
instance fact_isAdmissible_padicComplex :
    Fact (PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p
      ((padicRoots p).rootInteger 0) (padicRoots p).flat) :=
  ⟨(padicRoots p).isAdmissible_flat⟩

/-- Model: `p` is not a unit of `ℂ_p°`, the hypothesis of `PreTilt ℂ_p° p`. -/
instance fact_not_isUnit_natCast_padicComplex :
    Fact ¬IsUnit (p : (NormedField.valuation (K := ℂ_[p])).integer) :=
  ⟨NormedField.not_isUnit_of_norm_lt_one (by
    rw [SubringClass.coe_natCast]; exact (padicRoots p).norm_root_zero_lt_one)⟩

/-- Every element of `ℂ_p°` (as `PerfectoidAlgebra.integers ℂ_p`) has `|x| ≤ 1`. -/
theorem norm_le_one_of_mem_integers_padicComplex {x : ℂ_[p]}
    (hx : x ∈ PerfectoidAlgebra.integers ℂ_[p]) : ‖x‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := PerfectoidAlgebra.exists_norm_pow_le_of_mem_integers ℂ_[p] (padicRoots p) hx
  exact not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    exact absurd (hM n) (by rw [norm_pow]; exact not_le.2 hn)

/-- Model: for `R = K = ℂ_p`, `K° → R°` is bijective (`R° = K°`). Catches an `integersMap` that
is not injective, or whose image misses `R°`. -/
theorem PerfectoidAlgebra.integersMap_bijective_padicComplex :
    Function.Bijective (PerfectoidAlgebra.integersMap (K := ℂ_[p]) ℂ_[p]) := by
  refine ⟨fun x y h => Subtype.ext (congrArg Subtype.val h : _), fun y => ?_⟩
  exact ⟨⟨y, NormedField.mem_valuation_integer_iff.2
    (norm_le_one_of_mem_integers_padicComplex p y.2)⟩, rfl⟩

/-- Model: for `R = ℂ_p` (`ϖ = p`), `K♭° → A♭ = (ℂ_p)♭°` is injective: `K°/ϖ → R°/ϖ` is, as
`ϖR° ∩ K° = ϖK°`. Catches a `tiltIntegersMap` through a wrong quotient (killing more than `ϖ`). -/
theorem PerfectoidAlgebra.tiltIntegersMap_injective_padicComplex :
    Function.Injective (PerfectoidAlgebra.tiltIntegersMap ℂ_[p] (padicRoots p)
      (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p))) := by
  have hle : Ideal.comap (PerfectoidAlgebra.integersMap ℂ_[p]) (Ideal.span
      {PerfectoidAlgebra.rootInt ℂ_[p] (padicRoots p)
        (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p)) 0}) ≤
      Ideal.span {(padicRoots p).rootInteger 0} := fun c hc => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hc
    obtain ⟨r, hr⟩ := hc
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨r, NormedField.mem_valuation_integer_iff.2
      (norm_le_one_of_mem_integers_padicComplex p r.2)⟩, Subtype.ext (congrArg Subtype.val hr : _)⟩
  have H : Ideal.span {(padicRoots p).rootInteger 0} ≤ Ideal.comap
      (PerfectoidAlgebra.integersMap ℂ_[p]) (Ideal.span {PerfectoidAlgebra.rootInt ℂ_[p]
        (padicRoots p) (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p)) 0}) :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.mem_comap.2 (Ideal.subset_span rfl)))
  intro x y h
  refine Perfection.ext fun n => Ideal.quotientMap_injective' (H := H) hle ?_
  have key := fun z => (Perfection.coeff_map p (Ideal.quotientMap _ _ H) z n).symm
  exact (key x).trans ((congrArg (Perfection.coeff _ p n) h).trans (key y).symm)

/-- Model: at `ℂ_p` the hypotheses of `tiltMap` are discharged (the instances above), and
`K♭ → R♭` extends `K♭° → A♭` on `x ∈ K♭°`. Catches a `tiltMap` not induced by `tiltIntegersMap`. -/
theorem PerfectoidAlgebra.tiltMap_algebraMap_padicComplex
    (x : PerfectoidField.TiltIntegers NormedField.valuation p ((padicRoots p).rootInteger 0)) :
    PerfectoidAlgebra.tiltMap ℂ_[p] (padicRoots p)
      (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p))
      (algebraMap _ (PerfectoidField.Tilt NormedField.valuation p ((padicRoots p).rootInteger 0)
        (padicRoots p).flat (padicRoots p).isAdmissible_flat) x) =
      algebraMap _ _ (PerfectoidAlgebra.tiltIntegersMap ℂ_[p] (padicRoots p)
        (PerfectoidAlgebra.root_mem_powerBounded ℂ_[p] (padicRoots p)) x) :=
  PerfectoidAlgebra.tiltMap_algebraMap _ _ _ x

/-- Model (Lemma 3.4(i) at `ℂ_p`, `ϖ = p`): `PreTilt ℂ_p° p → ℂ_p♭°` is bijective, since the
ideals `(p)` and `(ϖ)` coincide. Catches a `preTiltMap` that is not an isomorphism (a Frobenius
twist is one too, but is caught by `preTiltMap_preTiltFlat`; a wrong quotient is caught here). -/
theorem PerfectoidAlgebra.preTiltMap_bijective_padicComplex :
    Function.Bijective (PerfectoidAlgebra.preTiltMap (padicRoots p)) := by
  have hle : Ideal.span {(padicRoots p).rootInteger 0} ≤
      Ideal.span {(p : (NormedField.valuation (K := ℂ_[p])).integer)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_of_eq (Subtype.ext (by rw [SubringClass.coe_natCast]; rfl))
  have hge : Ideal.span {(p : (NormedField.valuation (K := ℂ_[p])).integer)} ≤
      Ideal.span {(padicRoots p).rootInteger 0} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_of_eq (Subtype.ext (by rw [SubringClass.coe_natCast]; rfl))
  have hinj : Function.Injective (Ideal.Quotient.factor hle) := fun a b hab => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hab
    exact Ideal.Quotient.eq.2 (hge hab)
  let e := RingEquiv.ofBijective _ ⟨hinj, Ideal.Quotient.factor_surjective hle⟩
  refine ⟨fun x y h => Perfection.ext fun n => hinj (congrArg (Perfection.coeff _ p n) h),
    fun y => ⟨⟨fun n => e.symm (Perfection.coeff ((NormedField.valuation (K := ℂ_[p])).integer ⧸
      Ideal.span {(padicRoots p).rootInteger 0}) p n y), fun n => by
      exact (map_pow e.symm _ p).symm.trans (congrArg e.symm (Perfection.coeff_pow_p' (y :
        Perfection ((NormedField.valuation (K := ℂ_[p])).integer ⧸
          Ideal.span {(padicRoots p).rootInteger 0}) p) n))⟩,
      Perfection.ext fun n => e.apply_symm_apply _⟩⟩

end TiltModel

section AlmostModel

variable (p : ℕ) [hp : Fact p.Prime]

/-- `𝒪_{ℂ_p} = {x | ‖x‖ ≤ 1}`, as a subring of `ℂ_p`. -/
abbrev padicComplexIntegers : Subring ℂ_[p] := (Valued.v : Valuation ℂ_[p] NNReal).integer

theorem mem_padicComplexIntegers_iff {x : ℂ_[p]} : x ∈ padicComplexIntegers p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (val := PadicComplex.valued p)).symm

theorem padicComplex_norm_natCast_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  have := NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_natCast_lt_one p
  rwa [NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_apply] at this

theorem padicComplex_natCast_ne_zero : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

/-- In `𝒪_{ℂ_p}`, `a ∣ x` iff `‖x‖ ≤ ‖a‖` (for `a ≠ 0`). -/
theorem padicComplexIntegers_mem_span_singleton_iff {a : padicComplexIntegers p}
    (ha : (a : ℂ_[p]) ≠ 0) (x : padicComplexIntegers p) :
    x ∈ Ideal.span {a} ↔ ‖(x : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mem_padicComplexIntegers_iff p).1 c.2)
  · intro h
    refine ⟨⟨(x : ℂ_[p]) / a, (mem_padicComplexIntegers_iff p).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp [div_mul_cancel₀ _ ha]

theorem padicComplexIntegers_mem_span_singleton_pow_iff {a : padicComplexIntegers p}
    (ha : (a : ℂ_[p]) ≠ 0) (n : ℕ) (x : padicComplexIntegers p) :
    x ∈ Ideal.span {a} ^ n ↔ ‖(x : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ ^ n := by
  rw [Ideal.span_singleton_pow,
    padicComplexIntegers_mem_span_singleton_iff p (by simpa using pow_ne_zero n ha),
    Subring.coe_pow, norm_pow]

theorem padicComplexIntegers_smodEq_iff {a : padicComplexIntegers p} (ha : (a : ℂ_[p]) ≠ 0)
    (n : ℕ) (x y : padicComplexIntegers p) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule (padicComplexIntegers p)
      (padicComplexIntegers p))] ↔ ‖(x : ℂ_[p]) - y‖ ≤ ‖(a : ℂ_[p])‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
    padicComplexIntegers_mem_span_singleton_pow_iff p ha, AddSubgroupClass.coe_sub]

/-- `𝒪_{ℂ_p}` is `a`-adically complete for `0 < ‖a‖ < 1`. -/
theorem padicComplexIntegers_isAdicComplete {a : padicComplexIntegers p} (ha : (a : ℂ_[p]) ≠ 0)
    (ha1 : ‖(a : ℂ_[p])‖ < 1) : IsAdicComplete (Ideal.span {a}) (padicComplexIntegers p) := by
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · simp_rw [padicComplexIntegers_smodEq_iff p ha, ZeroMemClass.coe_zero, sub_zero] at hx
    refine Subtype.ext (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    simpa using (hx n).trans_lt hn
  · simp_rw [padicComplexIntegers_smodEq_iff p ha] at hf
    have hc : CauchySeq fun n => (f n : ℂ_[p]) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
      exact ⟨N, fun n hn => by rw [dist_eq_norm, norm_sub_rev]; exact (hf hn).trans_lt hN⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : ℂ_[p]) - L‖ ≤ ‖(a : ℂ_[p])‖ ^ n := fun n =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (eventually_atTop.2 ⟨n, fun m hm => hf hm⟩)
    have hL1 : L ∈ padicComplexIntegers p := by
      rw [mem_padicComplexIntegers_iff]
      have := hLn 0
      rw [pow_zero] at this
      calc ‖L‖ = ‖(L - f 0) + (f 0 : ℂ_[p])‖ := by rw [sub_add_cancel]
        _ ≤ max ‖L - f 0‖ ‖(f 0 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact this)
          ((mem_padicComplexIntegers_iff p).1 (f 0).2)
    exact ⟨⟨L, hL1⟩, fun n => (padicComplexIntegers_smodEq_iff p ha n _ _).2 (hLn n)⟩

theorem padicComplexIntegers_exists_pow_eq (x : padicComplexIntegers p) :
    ∃ y : padicComplexIntegers p, y ^ p = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) hp.out.pos
  have h : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy]; exact (mem_padicComplexIntegers_iff p).1 x.2
  exact ⟨⟨y, (mem_padicComplexIntegers_iff p).2 ((pow_le_one_iff_of_nonneg (norm_nonneg y)
    hp.out.ne_zero).1 h)⟩, Subtype.ext (by simpa using hy)⟩

/-- `ϖ' = p^{1/p}` as an element of `𝒪_{ℂ_p}`. -/
def padicComplexRootOne : padicComplexIntegers p :=
  ⟨padicRoot p 1, (mem_padicComplexIntegers_iff p).2 (by
    have h : ‖padicRoot p 1‖ ^ p ≤ 1 := by
      rw [← norm_pow, show padicRoot p 1 ^ p = padicRoot p 0 from (padicRoots p).root_succ_pow 0]
      exact (padicComplex_norm_natCast_lt_one p).le
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h)⟩

theorem coe_padicComplexRootOne_pow :
    ((padicComplexRootOne p ^ p : padicComplexIntegers p) : ℂ_[p]) = p := by
  rw [SubmonoidClass.coe_pow]; exact (padicRoots p).root_succ_pow 0

theorem coe_padicComplexRootOne_ne_zero : ((padicComplexRootOne p : padicComplexIntegers p) :
    ℂ_[p]) ≠ 0 := fun h => by
  have := coe_padicComplexRootOne_pow p
  rw [SubmonoidClass.coe_pow, h, zero_pow hp.out.ne_zero] at this
  exact padicComplex_natCast_ne_zero p this.symm

theorem coe_padicComplexRootOne_pow_ne_zero :
    ((padicComplexRootOne p ^ p : padicComplexIntegers p) : ℂ_[p]) ≠ 0 := by
  rw [coe_padicComplexRootOne_pow]; exact padicComplex_natCast_ne_zero p

/-- `y ∈ 𝒪_{ℂ_p}` with `yᵖ ∈ p 𝒪_{ℂ_p}` lies in `p^{1/p} 𝒪_{ℂ_p}`. -/
theorem mem_span_padicComplexRootOne {y : padicComplexIntegers p}
    (h : ‖(y : ℂ_[p])‖ ^ p ≤ ‖((padicComplexRootOne p ^ p : padicComplexIntegers p) : ℂ_[p])‖) :
    ∃ d : padicComplexIntegers p, y = padicComplexRootOne p * d := by
  rw [SubmonoidClass.coe_pow, norm_pow] at h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1
    ((padicComplexIntegers_mem_span_singleton_iff p (coe_padicComplexRootOne_ne_zero p) y).2
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.out.ne_zero).1 h))
  exact ⟨d, by rw [← hd, mul_comm]⟩

/-- `𝔪 = ℂ_p°° = {x | ‖x‖ < 1}`, an ideal of `𝒪_{ℂ_p}`. -/
def padicComplexMaxIdeal : Ideal (padicComplexIntegers p) where
  carrier := {x | ‖(x : ℂ_[p])‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at hx ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mem_padicComplexIntegers_iff p).1 c.2)).trans_lt hx

omit hp in
/-- A ring is almost flat over itself. -/
theorem almostFlat_ring_self {A : Type} [CommRing A] (I : Ideal A) : Module.AlmostFlat I A := by
  intro X Y _ _ _ _ f hf t ht ε _
  have := Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf
  rw [this (ht.trans (map_zero _).symm), smul_zero]

/-- `𝒪_{ℂ_p}` is a perfectoid `𝒪_{ℂ_p}ᵃ`-algebra (`𝔪 = ℂ_p°°`, `ϖ' = p^{1/p}`). -/
theorem isPerfectoidAlmost_padicComplexIntegers :
    Algebra.IsPerfectoidAlmost p (padicComplexMaxIdeal p) (padicComplexRootOne p)
      (padicComplexIntegers p) where
  almostFlat := almostFlat_ring_self _
  isAdicComplete := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact padicComplexIntegers_isAdicComplete p (coe_padicComplexRootOne_pow_ne_zero p)
      (by rw [coe_padicComplexRootOne_pow]; exact padicComplex_norm_natCast_lt_one p)
  frobenius_surjective x ε _ := by
    obtain ⟨y, hy⟩ := padicComplexIntegers_exists_pow_eq p (ε • x)
    exact ⟨y, 0, by rw [mul_zero, add_zero, hy]⟩
  frobenius_injective y c h ε _ := by
    rw [Algebra.algebraMap_self, RingHom.id_apply] at h
    obtain ⟨d, rfl⟩ := mem_span_padicComplexRootOne p (y := y) (by
      rw [← norm_pow, ← SubmonoidClass.coe_pow, h, Subring.coe_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((mem_padicComplexIntegers_iff p).1 c.2))
    exact ⟨ε * d, by rw [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩

/-- `𝒪_{ℂ_p}/p` is a perfectoid `(𝒪_{ℂ_p}ᵃ/p)`-algebra. -/
theorem isPerfectoidAlmostQuotient_padicComplexIntegers :
    Algebra.IsPerfectoidAlmostQuotient p (padicComplexMaxIdeal p) (padicComplexRootOne p)
      (padicComplexIntegers p ⧸ Ideal.span {padicComplexRootOne p ^ p}) where
  almostFlat := almostFlat_ring_self _
  frobenius_surjective x ε _ := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, hw⟩ := padicComplexIntegers_exists_pow_eq p (ε * z)
    exact ⟨Ideal.Quotient.mk _ w, by rw [← map_pow, hw, map_mul, smul_eq_mul]⟩
  frobenius_injective y hy ε _ := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      padicComplexIntegers_mem_span_singleton_iff p (coe_padicComplexRootOne_pow_ne_zero p)] at hy
    obtain ⟨d, rfl⟩ := mem_span_padicComplexRootOne p (y := z)
      (by rwa [← norm_pow, ← SubmonoidClass.coe_pow])
    refine ⟨Ideal.Quotient.mk _ (ε * d), ?_⟩
    rw [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, ← map_mul, ← map_mul]
    congr 1; ring

/-- Model (non-degenerate object of `K°ᵃ-Perf`): `𝒪_{ℂ_p}ᵃ` is an object of `𝒪_{ℂ_p}ᵃ-Perf`
(`𝔪 = ℂ_p°°`, `ϖ' = p^{1/p}`). -/
theorem PerfectoidAlmostCat.exists_obj_padicComplexIntegers :
    ∃ X : Ideal.PerfectoidAlmostCat.{0, 0} p (padicComplexMaxIdeal p) (padicComplexRootOne p),
      X.obj = (Ideal.almostificationAlgebra (padicComplexMaxIdeal p)).obj
        (CommAlgCat.of (padicComplexIntegers p) (padicComplexIntegers p)) :=
  ⟨⟨_, _, isPerfectoidAlmost_padicComplexIntegers p, ⟨Iso.refl _⟩⟩, rfl⟩

/-- Model (non-degenerate object of `(K°ᵃ/ϖ)-Perf`): `(𝒪_{ℂ_p}/p)ᵃ` is an object of
`(𝒪_{ℂ_p}ᵃ/p)-Perf`. -/
theorem PerfectoidAlmostQuotientCat.exists_obj_padicComplexIntegers :
    ∃ X : Ideal.PerfectoidAlmostQuotientCat.{0, 0} p (padicComplexMaxIdeal p)
        (padicComplexRootOne p),
      X.obj = (Ideal.almostificationAlgebra _).obj
        (CommAlgCat.of (padicComplexIntegers p ⧸ Ideal.span {padicComplexRootOne p ^ p})
          (padicComplexIntegers p ⧸ Ideal.span {padicComplexRootOne p ^ p})) :=
  ⟨⟨_, _, isPerfectoidAlmostQuotient_padicComplexIntegers p, ⟨Iso.refl _⟩⟩, rfl⟩

end AlmostModel

section Untilt

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] (L : Type v) [CommRing L] [Algebra O L]
  (S : Type w) [CommRing S] [Algebra (PreTilt O p) S]

open scoped PerfectoidAlgebra

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- The structure map `W(O♭) → W(S)` is `W(O♭ → S)` (moved out of the module). -/
theorem PerfectoidAlgebra.algebraMap_wittAlgebra (w : WittVector p (PreTilt O p)) :
    algebraMap (WittVector p (PreTilt O p)) (WittVector p S) w =
      WittVector.map (algebraMap (PreTilt O p) S) w :=
  rfl

/-- Characterisation: the structure map `W(O♭) → L` of the untilt is `θ` followed by `O → L`.
Catches a structure map other than `θ`. -/
theorem algebraMap_thetaAlgebra (w : WittVector p (PreTilt O p)) :
    algebraMap (WittVector p (PreTilt O p)) L w = algebraMap O L (WittVector.fontaineTheta O p w) :=
  rfl

/-- `w ⊗ 1 = 1 ⊗ θ(w)` in the untilt, for `w ∈ W(O♭)`. -/
theorem wittUntilt_algebraMap_tmul (w : WittVector p (PreTilt O p)) :
    ((algebraMap _ (WittVector p S) w ⊗ₜ[WittVector p (PreTilt O p)] (1 : L) :
      PerfectoidAlgebra.wittUntilt p O L S)) =
      (1 : WittVector p S) ⊗ₜ algebraMap O L (WittVector.fontaineTheta O p w) := by
  rw [Algebra.algebraMap_eq_smul_one (A := WittVector p S) w, TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]
  all_goals rfl

/-- Characterisation (the untilt of a Teichmüller lift): `[x] ⊗ 1 = 1 ⊗ x♯` for `x ∈ O♭`, as
`θ([x]) = x♯`. Catches a structure map other than `θ` (such as `θ ∘ F`, giving `(x♯)ᵖ`). -/
theorem wittUntilt_teichmuller_tmul (x : PreTilt O p) :
    ((WittVector.teichmuller p (algebraMap (PreTilt O p) S x) ⊗ₜ[WittVector p (PreTilt O p)]
      (1 : L) : PerfectoidAlgebra.wittUntilt p O L S)) =
      (1 : WittVector p S) ⊗ₜ algebraMap O L (PreTilt.untilt x) := by
  rw [← WittVector.map_teichmuller]
  exact (wittUntilt_algebraMap_tmul O p L S _).trans (by rw [WittVector.fontaineTheta_teichmuller])

/-- Characterisation: `ker θ` dies in the untilt: `w ⊗ 1 = 0` when `θ(w) = 0`. Catches a
structure map other than `θ`. -/
theorem wittUntilt_tmul_eq_zero (w : WittVector p (PreTilt O p))
    (hw : WittVector.fontaineTheta O p w = 0) :
    ((algebraMap _ (WittVector p S) w ⊗ₜ[WittVector p (PreTilt O p)] (1 : L) :
      PerfectoidAlgebra.wittUntilt p O L S)) = 0 := by
  rw [wittUntilt_algebraMap_tmul, hw, map_zero, tmul_zero]

/-- Functoriality: the untilt of the identity of `S` is the identity. Catches a morphism action
other than `W(f) ⊗ id` that moves `W(S)`. -/
theorem untiltMap_id :
    PerfectoidAlgebra.untiltMap p O L (AlgHom.id (PreTilt O p) S) = AlgHom.id L _ := by
  refine AlgHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b =>
    have ha : PerfectoidAlgebra.wittMap p O (AlgHom.id (PreTilt O p) S) a = a := by
      ext n
      exact WittVector.map_coeff _ a n
    change Algebra.TensorProduct.map (PerfectoidAlgebra.wittMap p O (AlgHom.id (PreTilt O p) S))
      (AlgHom.id _ L) (a ⊗ₜ b) = _
    rw [Algebra.TensorProduct.map_tmul, ha, AlgHom.id_apply, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Degenerate case: the untilt of the zero ring is zero. -/
theorem subsingleton_wittUntilt [Subsingleton S] :
    Subsingleton (PerfectoidAlgebra.wittUntilt p O L S) := by
  have hW : ∀ a : WittVector p S, a = 0 := fun a => WittVector.ext fun _ => Subsingleton.elim _ _
  have h : ∀ z : PerfectoidAlgebra.wittUntilt p O L S, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [hW a, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [h x, h y]⟩

end Untilt

section UntiltOfTilt

open scoped PerfectoidAlgebra

/-- The untilt `W(R♭°) ⊗_{W(K♭°)} K` of `R♭° = A♭` is defined (`PerfectoidAlgebra.preTiltAlgebra`,
through `PreTilt K° p → K♭° → A♭`), so the characterisation `W(R♭°) ⊗ K ≅ R` is statable. -/
example {K : Type u} [NormedField K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : (NormedField.valuation (K := K)).integer)]
    [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := K)).integer)})
      (NormedField.valuation (K := K)).integer]
    (R : Type v) [NormedCommRing R] [NormedAlgebra K R]
    (ϖ : PerfectoidField.PseudoUniformizerRoots K p)
    (hϖ : ∀ n, algebraMap K R (ϖ.root n) ∈ powerBounded R)
    [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
    [CharP (PerfectoidAlgebra.integers R ⧸
      Ideal.span {PerfectoidAlgebra.rootInt R ϖ hϖ 0}) p] : Type (max u v) :=
  PerfectoidAlgebra.wittUntilt p (NormedField.valuation (K := K)).integer K
    (PerfectoidAlgebra.tiltIntegers R ϖ hϖ)

end UntiltOfTilt

section Affinoid

variable {K : Type u} [NormedField K] {p : ℕ} [IsPerfectoidField K p] [IsNonarchimedeanField K]
  {R : Type v}
  [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R] [IsUltrametricDist R]

/-- Characterisation (remark after Definition 6.1): `R⁺` contains every topologically nilpotent
element. Catches `R⁺` an arbitrary open subring of `R°`, not integrally closed. -/
theorem PerfectoidAffinoidAlgebra.mem_plus_of_isTopologicallyNilpotent
    (P : PerfectoidAffinoidAlgebra K p R) {x : R} (hx : IsTopologicallyNilpotent x) :
    x ∈ P.plus := by
  obtain ⟨hopen, hic, -⟩ := P.isRingOfIntegralElements
  have := hic
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (Filter.Tendsto.eventually_mem hx (hopen.mem_nhds P.plus.zero_mem))
  have h1 : x ^ (N + 1) ∈ P.plus := hN (N + 1) (Nat.le_succ N)
  have hint : IsIntegral P.plus x :=
    IsIntegral.of_pow (Nat.succ_pos N) (isIntegral_algebraMap (x := (⟨_, h1⟩ : P.plus)))
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 hint
  rw [← hy]
  exact y.2

variable [Fact p.Prime] [CharP K p] [IsUltrametricDist K]

/-- Degenerate case: the zero algebra is `p`-finite (completed perfection of `S = 0`). Catches a
definition without the zero case, which Mathlib's perfect closure (`CharP` only) excludes. -/
theorem PerfectoidAffinoidAlgebra.isPFinite_of_subsingleton [Subsingleton R]
    (P : PerfectoidAffinoidAlgebra K p R) : P.IsPFinite :=
  Or.inl ‹_›

omit [CharP K p] in
/-- Characterisation: a `p`-finite presentation exhibits `R⁺` as the `ϖ`-adic completion of a
perfect ring. Catches a completion of `S⁺` itself, without perfection. -/
theorem PerfectoidAffinoidAlgebra.PFinitePresentation.exists_perfectRing
    {P : PerfectoidAffinoidAlgebra K p R} (h : P.PFinitePresentation) :
    ∃ (T : Type v) (_ : CommRing T) (_ : PerfectRing T p) (I : Ideal T),
      Nonempty (P.plus ≃+* AdicCompletion I T) := by
  have := h.charP
  exact ⟨PerfectClosure h.affinoid.plus p, inferInstance, inferInstance, _, ⟨h.equiv⟩⟩

omit [CharP K p] in
/-- Characterisation (tft clause `S⁺ = S°` with the `K°`-compatibility of the isomorphism): an
element of `K` whose image in `S` is power-bounded lands in `R⁺`. Catches a presentation with an
arbitrary ring of integral elements `S⁺ ⊊ S°`, or an isomorphism ignoring `K°`. -/
theorem PerfectoidAffinoidAlgebra.PFinitePresentation.algebraMap_mem_plus
    {P : PerfectoidAffinoidAlgebra K p R} (h : P.PFinitePresentation) {c : K}
    (hc : algebraMap K h.S c ∈ powerBounded h.S) : algebraMap K R c ∈ P.plus := by
  have hc' : algebraMap K h.S c ∈ h.affinoid.plus := by
    rw [← SetLike.mem_coe, h.isTopologicallyFiniteType.2]
    exact hc
  rw [← h.equiv_symm_algebraMap c ⟨_, hc'⟩ rfl]
  exact (h.equiv.symm _).2

end Affinoid

section AffinoidModel

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance] NT.Witnesses.RingTheory.Perfectoid.Field.isPerfectoidField_padicComplex

/-- `ℂ_p` is a nonarchimedean field. -/
instance isNonarchimedeanField_padicComplex : IsNonarchimedeanField ℂ_[p] :=
  ⟨⟨_, NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_definesNonarchimedeanField p⟩⟩

/-- Degenerate case: the zero algebra, with `R⁺ = ⊤`, is a perfectoid affinoid `ℂ_p`-algebra.
Catches a definition requiring `R ≠ 0` or `R⁺ ≠ R`. -/
def perfectoidAffinoidAlgebraPunit : PerfectoidAffinoidAlgebra ℂ_[p] p PUnit.{1} where
  isHuberRing := { exists_isRingOfDefinition := ⟨⊤, isOpen_univ, ⊥, Submodule.fg_bot,
    Subsingleton.elim _ _⟩ }
  plus := ⊤
  isRingOfIntegralElements := ⟨isOpen_univ, by
    rw [isIntegrallyClosedIn_iff]
    exact ⟨fun _ _ _ => Subtype.val_injective (Subsingleton.elim _ _),
      fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩, fun _ _ => isBounded_of_subsingleton _⟩
  continuous_algebraMap := continuous_of_const fun _ _ => Subsingleton.elim _ _
  isPerfectoidAlgebra := isPerfectoidAlgebra_punit p

/-- Degenerate case (as a proposition): the zero algebra carries a perfectoid affinoid
`ℂ_p`-algebra structure. Catches a definition requiring `R ≠ 0` or `R⁺ ≠ R`. -/
theorem nonempty_perfectoidAffinoidAlgebra_punit :
    Nonempty (PerfectoidAffinoidAlgebra ℂ_[p] p PUnit.{1}) :=
  ⟨perfectoidAffinoidAlgebraPunit p⟩

end AffinoidModel

section AffinoidProdModel

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance] NT.Witnesses.RingTheory.Perfectoid.Field.isPerfectoidField_padicComplex

/-- `ℂ_p × ℂ_p` with the sup norm is ultrametric. -/
instance isUltrametricDist_padicComplexProd : IsUltrametricDist (ℂ_[p] × ℂ_[p]) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
    exact max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- `(ℂ_p × ℂ_p)° = {x | ‖x‖ ≤ 1}`. -/
theorem powerBounded_padicComplexProd :
    powerBounded (ℂ_[p] × ℂ_[p]) = Metric.closedBall 0 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hx
    obtain ⟨M, hM⟩ :=
      PerfectoidAlgebra.exists_norm_pow_le_of_mem_powerBounded _ (padicRoots p) hx
    have h1 : ∀ z : ℂ_[p], (∀ n, ‖z‖ ^ n ≤ M) → ‖z‖ ≤ 1 := fun z hz => not_lt.1 fun h => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
      exact absurd (hz n) (not_le.2 hn)
    refine norm_prod_le_iff.2 ⟨h1 _ fun n => ?_, h1 _ fun n => ?_⟩
    · rw [← norm_pow, ← Prod.pow_fst]; exact (norm_fst_le _).trans (hM n)
    · rw [← norm_pow, ← Prod.pow_snd]; exact (norm_snd_le _).trans (hM n)
  · intro hx
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isBounded_closedBall U hU
    refine ⟨V, hV, fun v hv s hs => hVU v hv s ?_⟩
    obtain ⟨n, rfl⟩ := hs
    rw [mem_closedBall_zero_iff]
    exact (norm_pow_le _ n).trans (pow_le_one₀ (norm_nonneg _) hx)

/-- `𝒪_{ℂ_p} × 𝒪_{ℂ_p}`, a subring of `ℂ_p × ℂ_p`. -/
def padicComplexProdIntegers : Subring (ℂ_[p] × ℂ_[p]) :=
  (padicComplexIntegers p).prod (padicComplexIntegers p)

theorem coe_padicComplexProdIntegers :
    (padicComplexProdIntegers p : Set (ℂ_[p] × ℂ_[p])) = Metric.closedBall 0 1 := by
  ext x
  rw [SetLike.mem_coe, padicComplexProdIntegers, Subring.mem_prod, mem_padicComplexIntegers_iff,
    mem_padicComplexIntegers_iff, mem_closedBall_zero_iff, norm_prod_le_iff]

theorem padicComplexProdIntegers_mem_span_pow_iff (n : ℕ) (x : padicComplexProdIntegers p) :
    x ∈ Ideal.span {(p : padicComplexProdIntegers p)} ^ n ↔
      ‖(x : ℂ_[p] × ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (padicComplex_natCast_ne_zero p)
  have hpos : 0 < ‖(p : ℂ_[p])‖ ^ n :=
    pow_pos (norm_pos_iff.2 (padicComplex_natCast_ne_zero p)) n
  have hcoe : ∀ c : padicComplexProdIntegers p,
      ((c * (p : padicComplexProdIntegers p) ^ n : padicComplexProdIntegers p) :
        ℂ_[p] × ℂ_[p]) = ((p : ℂ_[p]) ^ n) • (c : ℂ_[p] × ℂ_[p]) := fun c => by
    ext <;> simp [mul_comm]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [hcoe, norm_smul, norm_pow]
    have hc := c.2
    rw [← SetLike.mem_coe, coe_padicComplexProdIntegers, mem_closedBall_zero_iff] at hc
    exact mul_le_of_le_one_right hpos.le hc
  · intro h
    refine ⟨⟨((p : ℂ_[p]) ^ n)⁻¹ • (x : ℂ_[p] × ℂ_[p]), ?_⟩, Subtype.ext ?_⟩
    · rw [← SetLike.mem_coe, coe_padicComplexProdIntegers, mem_closedBall_zero_iff, norm_smul,
        norm_inv, norm_pow, inv_mul_le_iff₀ hpos, mul_one]
      exact h
    · rw [hcoe, smul_smul, mul_inv_cancel₀ hp0, one_smul]

/-- The subspace topology of `𝒪 × 𝒪` is the `p`-adic one. -/
theorem isAdic_padicComplexProdIntegers :
    IsAdic (Ideal.span {(p : padicComplexProdIntegers p)}) := by
  have hpos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (padicComplex_natCast_ne_zero p)
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {(p : padicComplexProdIntegers p)} ^ n : Ideal _) :
        Set (padicComplexProdIntegers p)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖(p : ℂ_[p])‖ ^ n) := by
      ext x; simp [padicComplexProdIntegers_mem_span_pow_iff p]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (padicComplex_norm_natCast_lt_one p)
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, padicComplexProdIntegers_mem_span_pow_iff p] at hx
    simpa using hx.trans_lt hn

theorem isOpen_padicComplexProdIntegers :
    IsOpen (padicComplexProdIntegers p : Set (ℂ_[p] × ℂ_[p])) := by
  rw [coe_padicComplexProdIntegers]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-- `ℂ_p × ℂ_p` is a Huber ring, with the open ring of definition
`padicComplexProdIntegers` (`𝒪 × 𝒪`) and ideal `(p)`. -/
theorem isHuberRing_padicComplexProd : IsHuberRing (ℂ_[p] × ℂ_[p]) where
  exists_isRingOfDefinition := ⟨padicComplexProdIntegers p, isOpen_padicComplexProdIntegers p, _,
    Submodule.fg_span_singleton _, isAdic_padicComplexProdIntegers p⟩

/-- `𝒪 × 𝒪` is integrally closed in `ℂ_p × ℂ_p` (componentwise). -/
theorem isIntegrallyClosedIn_padicComplexProdIntegers :
    IsIntegrallyClosedIn (padicComplexProdIntegers p) (ℂ_[p] × ℂ_[p]) := by
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  have h1 : IsIntegral (padicComplexIntegers p) x.1 :=
    hx.map_of_comp_eq ((RingHom.fst ℂ_[p] ℂ_[p]).restrict _ (padicComplexIntegers p)
      fun y hy => (Subring.mem_prod.1 hy).1) (RingHom.fst ℂ_[p] ℂ_[p]) (RingHom.ext fun _ => rfl)
  have h2 : IsIntegral (padicComplexIntegers p) x.2 :=
    hx.map_of_comp_eq ((RingHom.snd ℂ_[p] ℂ_[p]).restrict _ (padicComplexIntegers p)
      fun y hy => (Subring.mem_prod.1 hy).2) (RingHom.snd ℂ_[p] ℂ_[p]) (RingHom.ext fun _ => rfl)
  exact ⟨⟨x, Subring.mem_prod.2
    ⟨(Valuation.integer.integers _).isIntegral_iff_v_le_one.1 h1,
      (Valuation.integer.integers _).isIntegral_iff_v_le_one.1 h2⟩⟩, rfl⟩

/-- `ℂ_p × ℂ_p` is a perfectoid `ℂ_p`-algebra (`p`-th roots componentwise). -/
theorem isPerfectoidAlgebra_padicComplexProd :
    IsPerfectoidAlgebra ℂ_[p] p (ℂ_[p] × ℂ_[p]) := by
  have hpb := powerBounded_padicComplexProd p
  refine ⟨?_, ?_, ⟨(p : ℂ_[p]), padicComplex_natCast_ne_zero p,
    padicComplex_norm_natCast_lt_one p, le_rfl, fun x hx => ?_⟩⟩
  · rw [hpb]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [hpb]; exact isBounded_closedBall
  · rw [hpb, mem_closedBall_zero_iff, norm_prod_le_iff] at hx
    obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq x.1 hp.out.pos
    obtain ⟨y₂, hy₂⟩ := IsAlgClosed.exists_pow_nat_eq x.2 hp.out.pos
    have hroot : ∀ {y z : ℂ_[p]}, y ^ p = z → ‖z‖ ≤ 1 → ‖y‖ ≤ 1 := fun hy hz =>
      (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, hy]; exact hz)
    refine ⟨(y₁, y₂), ?_, 0, by rw [hpb]; exact Metric.mem_closedBall_self zero_le_one, ?_⟩
    · rw [hpb, mem_closedBall_zero_iff, norm_prod_le_iff]
      exact ⟨hroot hy₁ hx.1, hroot hy₂ hx.2⟩
    · rw [mul_zero, add_zero]
      exact Prod.ext (by simp [hy₁]) (by simp [hy₂])

/-- Model (not the point `Spa(K, K°)`): `(ℂ_p × ℂ_p, 𝒪_{ℂ_p} × 𝒪_{ℂ_p})`, the sup norm, is a
perfectoid affinoid `ℂ_p`-algebra (Scholze, *Perfectoid spaces*, Definition 6.1). -/
def perfectoidAffinoidAlgebraProd : PerfectoidAffinoidAlgebra ℂ_[p] p (ℂ_[p] × ℂ_[p]) where
  isHuberRing := isHuberRing_padicComplexProd p
  plus := padicComplexProdIntegers p
  isRingOfIntegralElements := ⟨isOpen_padicComplexProdIntegers p,
    isIntegrallyClosedIn_padicComplexProdIntegers p,
    by rw [coe_padicComplexProdIntegers, powerBounded_padicComplexProd]⟩
  continuous_algebraMap := by
    have h : (algebraMap ℂ_[p] (ℂ_[p] × ℂ_[p]) : ℂ_[p] → ℂ_[p] × ℂ_[p]) = fun c => (c, c) :=
      funext fun _ => rfl
    rw [h]; exact continuous_id.prodMk continuous_id
  isPerfectoidAlgebra := isPerfectoidAlgebra_padicComplexProd p

/-- Model: `(ℂ_p × ℂ_p)⁺` contains an idempotent `e = (1, 0)` other than `0` and `1`, so
`Spa(ℂ_p × ℂ_p, 𝒪 × 𝒪)` is not connected, unlike the point `Spa(K, K°)`. Catches a model (or a
definition) admitting only fields. -/
theorem PerfectoidAffinoidAlgebra.exists_idempotent_mem_plus_padicComplexProd :
    ∃ e ∈ (perfectoidAffinoidAlgebraProd p).plus, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 :=
  ⟨(1, 0), Subring.mem_prod.2 ⟨one_mem _, zero_mem _⟩, by simp, by simp [Prod.ext_iff],
    by simp [Prod.ext_iff]⟩

/-- Standard example at `p = 2`: `(ℂ₂ × ℂ₂, 𝒪_{ℂ₂} × 𝒪_{ℂ₂})`, a perfectoid affinoid
`ℂ₂`-algebra (Scholze, *Perfectoid spaces*, Definition 6.1; `Spa` has two points). -/
def perfectoidAffinoidAlgebraProdTwo : PerfectoidAffinoidAlgebra ℂ_[2] 2 (ℂ_[2] × ℂ_[2]) :=
  perfectoidAffinoidAlgebraProd 2

end AffinoidProdModel

