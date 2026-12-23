import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Canon.NumberTheory.Automorphic.FunctionField.Satake.Sanity
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.AdjoinRoot

open scoped WithZero Valued
open Polynomial

noncomputable section

namespace RT.Witnesses.NumberTheory.Automorphic.FunctionField.Satake

open _root_.FunctionField

section Criterion

variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Two valuations agree up to equivalence when every element is a quotient `a / b` of elements
of a set on which both are `≤ 1` with the same elements of value `< 1`, `a, b` not both small. -/
theorem isEquiv_of_fraction (v : Valuation F Γ) (w : Valuation F ℤᵐ⁰) (R : Set F)
    (hv : ∀ r ∈ R, v r ≤ 1) (hw : ∀ r ∈ R, w r ≤ 1) (hlt : ∀ r ∈ R, v r < 1 ↔ w r < 1)
    (hfrac : ∀ f, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b ∧ ¬ (v a < 1 ∧ v b < 1)) :
    v.IsEquiv w := by
  refine Valuation.isEquiv_of_val_le_one fun f => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl, hab⟩ := hfrac f
  have hvb : 0 < v b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0)
  have hwb : 0 < w b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0)
  rw [map_div₀, map_div₀, div_le_one₀ hvb, div_le_one₀ hwb]
  by_cases hb1 : v b < 1
  · have hwb1 := (hlt b hb).1 hb1
    constructor
    · intro h; exact absurd ⟨h.trans_lt hb1, hb1⟩ hab
    · intro h; exact absurd ⟨(hlt a ha).2 (h.trans_lt hwb1), hb1⟩ hab
  · have hv1 : v b = 1 := le_antisymm (hv b hb) (not_lt.1 hb1)
    have hw1 : w b = 1 := le_antisymm (hw b hb) (not_lt.1 fun h => hb1 ((hlt b hb).2 h))
    rw [hv1, hw1]
    exact iff_of_true (hv a ha) (hw a ha)

end Criterion

section Completion

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The valuation of `K_x` restricts to that of the place on `F`. -/
lemma valued_coe (x : Place k F) (r : F) : Valued.v (r : x.Completion) = x.valuation r := by
  rw [Valued.valuedCompletion_apply]
  rfl

/-- The embedding `F → K_x` commutes with subtraction. -/
lemma coe_sub (x : Place k F) (r s : F) :
    ((r - s : F) : x.Completion) = (r : x.Completion) - s :=
  (congrArg _ (map_sub _ r s)).trans (UniformSpace.Completion.coe_sub _ _)

/-- `F` is dense in `K_x`: every element of `K_x` is within `< 1` of an element of `F`. -/
lemma exists_sub_lt_one (x : Place k F) (a : x.Completion) :
    ∃ r : F, Valued.v (a - r) < 1 := by
  have hs : {y : x.Completion | Valued.v (y - a) < 1} ∈ nhds a := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy => (Valuation.restrict_lt_one_iff _).1 hy⟩
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty hs
  refine ⟨(WithVal.equiv _) r, ?_⟩
  rw [← Valuation.map_neg, neg_sub]
  exact hr

variable (x : Place k F) {w : Valuation F ℤᵐ⁰} (h : x.valuation.IsEquiv w)

/-- The value group of `x` mapped to `ℤᵐ⁰` through an equivalent valuation `w`. -/
def valueHom : x.1.ValueGroup →*₀ ℤᵐ⁰ where
  toFun γ := w (Classical.choose (x.1.valuation_surjective γ))
  map_zero' := by
    rw [← map_zero w]
    exact h.eq_iff.1 ((Classical.choose_spec (x.1.valuation_surjective 0)).trans (map_zero _).symm)
  map_one' := by
    rw [← map_one w]
    exact h.eq_iff.1 ((Classical.choose_spec (x.1.valuation_surjective 1)).trans (map_one _).symm)
  map_mul' γ δ := by
    rw [← map_mul w]
    refine h.eq_iff.1 ?_
    change x.1.valuation _ = x.1.valuation _
    rw [map_mul, Classical.choose_spec (x.1.valuation_surjective _),
      Classical.choose_spec (x.1.valuation_surjective γ),
      Classical.choose_spec (x.1.valuation_surjective δ)]

lemma valueHom_valuation (r : F) : valueHom x h (x.valuation r) = w r :=
  h.eq_iff.1 (Classical.choose_spec (x.1.valuation_surjective (x.valuation r)))

lemma valueHom_strictMono : StrictMono (valueHom x h) := by
  intro γ δ hγδ
  obtain ⟨r, rfl⟩ := x.1.valuation_surjective γ
  obtain ⟨s, rfl⟩ := x.1.valuation_surjective δ
  exact (valueHom_valuation x h r).symm ▸ (valueHom_valuation x h s).symm ▸ h.lt_iff_lt.1 hγδ

/-- The normalised `ℤᵐ⁰`-valuation of `K_x` obtained from `w`. -/
def normVal : Valuation x.Completion ℤᵐ⁰ :=
  (Valued.v : Valuation x.Completion x.1.ValueGroup).map (valueHom x h)
    (valueHom_strictMono x h).monotone

lemma normVal_isEquiv :
    (normVal x h).IsEquiv (Valued.v : Valuation x.Completion x.1.ValueGroup) :=
  Valuation.isEquiv_map_self_of_strictMono _ (valueHom_strictMono x h)

lemma normVal_coe (r : F) : normVal x h (r : x.Completion) = w r := by
  change valueHom x h (Valued.v (r : x.Completion)) = w r
  rw [valued_coe, valueHom_valuation]

include h in
/-- A finite set of residues of `w` makes the residue field of `K_x` finite. -/
theorem finite_residueField (S : Set F) (hS : S.Finite) (hS1 : ∀ s ∈ S, w s ≤ 1)
    (hcov : ∀ g, w g ≤ 1 → ∃ s ∈ S, w (g - s) < 1) : Finite x.ResidueField := by
  have hS1' : ∀ s ∈ S, (s : x.Completion) ∈ x.integers := fun s hs => by
    change Valued.v (s : x.Completion) ≤ 1
    rw [valued_coe]
    exact h.le_one_iff_le_one.2 (hS1 s hs)
  have := hS.to_subtype
  refine Finite.of_surjective
    (fun s : S => IsLocalRing.residue x.integers ⟨(s : F), hS1' s s.2⟩) fun r => ?_
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨a, ha⟩ := exists_sub_lt_one x c
  have hca : Valued.v (a : x.Completion) ≤ 1 := by
    rw [show (a : x.Completion) = c - (c - a) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le c.2 ha.le)
  rw [valued_coe] at hca
  obtain ⟨s, hs, hsa⟩ := hcov a (h.le_one_iff_le_one.1 hca)
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change Valued.v ((s : x.Completion) - c) < 1
  rw [show (s : x.Completion) - c = ((s - a : F) : x.Completion) - (c - a) by
    rw [coe_sub]; ring]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ha)
  rw [valued_coe, Valuation.map_sub_swap]
  exact h.lt_one_iff_lt_one.2 hsa

end Completion

section Good

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A place is *good* when its valuation is equivalent to a `ℤᵐ⁰`-valuation `w` with a uniformizer
and a finite set of residues. -/
def IsGood (x : Place k F) : Prop :=
  ∃ w : Valuation F ℤᵐ⁰, x.valuation.IsEquiv w ∧ (∃ ϖ, w ϖ = WithZero.exp (-1)) ∧
    ∃ S : Set F, S.Finite ∧ (∀ s ∈ S, w s ≤ 1) ∧ ∀ g, w g ≤ 1 → ∃ s ∈ S, w (g - s) < 1

lemma IsGood.finite {x : Place k F} (hx : IsGood x) : Finite x.ResidueField := by
  obtain ⟨w, h, -, S, hS, hS1, hcov⟩ := hx
  exact finite_residueField x h S hS hS1 hcov

lemma IsGood.residueCard_pos {x : Place k F} (hx : IsGood x) : 0 < x.residueCard := by
  have := hx.finite
  exact Nat.card_pos

/-- Place normalisations with `E = ℂ` from good places: `√q_x` is the positive real root. -/
def normalizationOfGood (hx : ∀ x : Place k F, IsGood x) : PlaceNormalization ℂ k F where
  val x := normVal x (Classical.choose_spec (hx x)).1
  isEquiv x := normVal_isEquiv x _
  exists_uniformizer x := by
    obtain ⟨ϖ, hϖ⟩ := (Classical.choose_spec (hx x)).2.1
    exact ⟨(ϖ : x.Completion), (normVal_coe x _ ϖ).trans hϖ⟩
  sqrtq x := Units.mk0 ((Real.sqrt (x.residueCard : ℝ) : ℝ) : ℂ) (by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (Nat.cast_pos.2 (hx x).residueCard_pos)).ne')
  sqrtq_sq x := by
    rw [Units.val_mk0, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp

end Good

section RatFuncPlaces

open IsDedekindDomain

variable {Fq : Type*} [Field Fq]

/-- At a place containing `t`, every polynomial is integral. -/
lemma algebraMap_mem_of_X_mem (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) (p : Fq[X]) :
    algebraMap Fq[X] (RatFunc Fq) p ∈ x.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact mul_mem (by rw [← RatFunc.algebraMap_eq_C]; exact x.2.2 a) (pow_mem hX n)

/-- The prime `P = 𝔪_x ∩ 𝔽_q[t]` below a place containing `t`. -/
def placeIdeal (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) : Ideal Fq[X] :=
  Ideal.comap ((algebraMap Fq[X] (RatFunc Fq)).codRestrict x.1 (algebraMap_mem_of_X_mem x hX))
    (IsLocalRing.maximalIdeal x.1)

lemma mem_placeIdeal (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) (p : Fq[X]) :
    p ∈ placeIdeal x hX ↔ x.valuation (algebraMap Fq[X] (RatFunc Fq) p) < 1 := by
  rw [placeIdeal, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

lemma placeIdeal_ne_bot (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) :
    placeIdeal x hX ≠ ⊥ := by
  intro hP
  refine x.2.1 (eq_top_iff.2 fun f _ => ?_)
  have hd : x.valuation (algebraMap Fq[X] (RatFunc Fq) f.denom) = 1 := by
    refine le_antisymm ((x.1.valuation_le_one_iff _).2 (algebraMap_mem_of_X_mem x hX _))
      (not_lt.1 fun h => RatFunc.denom_ne_zero f ?_)
    rw [← Ideal.mem_bot, ← hP, mem_placeIdeal]
    exact h
  rw [← x.1.valuation_le_one_iff, ← RatFunc.num_div_denom f]
  change x.valuation _ ≤ 1
  rw [map_div₀, hd, div_one]
  exact (x.1.valuation_le_one_iff _).2 (algebraMap_mem_of_X_mem x hX _)

/-- The height-one prime of `𝔽_q[t]` attached to a place containing `t`. -/
def placePrime (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) :
    HeightOneSpectrum Fq[X] where
  asIdeal := placeIdeal x hX
  isPrime := Ideal.IsPrime.comap _
  ne_bot := placeIdeal_ne_bot x hX

/-- A place containing `t` is the `P`-adic place of `P = 𝔪_x ∩ 𝔽_q[t]`. -/
theorem isEquiv_placePrime (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) :
    x.valuation.IsEquiv ((placePrime x hX).valuation (RatFunc Fq)) := by
  refine isEquiv_of_fraction _ _ (Set.range (algebraMap Fq[X] (RatFunc Fq)))
    (by rintro _ ⟨p, rfl⟩; exact (x.1.valuation_le_one_iff _).2 (algebraMap_mem_of_X_mem x hX p))
    (by rintro _ ⟨p, rfl⟩; exact HeightOneSpectrum.valuation_le_one _ p)
    (by
      rintro _ ⟨p, rfl⟩
      rw [HeightOneSpectrum.valuation_lt_one_iff_mem, ← mem_placeIdeal x hX]
      rfl) fun f => ⟨_, ⟨f.num, rfl⟩, _, ⟨f.denom, rfl⟩,
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f), (RatFunc.num_div_denom f).symm, ?_⟩
  rintro ⟨ha, hb⟩
  obtain ⟨u, u', huu⟩ := RatFunc.isCoprime_num_denom f
  rw [← mem_placeIdeal x hX] at ha hb
  have h1 : (1 : Fq[X]) ∈ placeIdeal x hX :=
    huu ▸ add_mem (Ideal.mul_mem_left _ u ha) (Ideal.mul_mem_left _ u' hb)
  exact (placePrime x hX).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- `𝔽_q[t] / P` is finite for `P ≠ 0`. -/
lemma finite_quotient [Finite Fq] (P : Ideal Fq[X]) (hP : P ≠ ⊥) : Finite (Fq[X] ⧸ P) := by
  obtain ⟨g, rfl⟩ : ∃ g, P = Ideal.span {g} := ⟨_, (Ideal.span_singleton_generator P).symm⟩
  have hg : g ≠ 0 := fun h => hP (by rw [h, Ideal.span_singleton_eq_bot])
  have := (AdjoinRoot.powerBasis hg).finite
  exact Module.finite_of_finite Fq (M := AdjoinRoot g)

/-- The places containing `t` are good. -/
theorem isGood_of_X_mem [Finite Fq] (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) :
    IsGood x := by
  set P := placePrime x hX
  have : P.asIdeal.IsMaximal := P.isMaximal
  letI := Ideal.Quotient.field P.asIdeal
  have := finite_quotient P.asIdeal P.ne_bot
  let sec : Fq[X] ⧸ P.asIdeal → Fq[X] := Function.surjInv Ideal.Quotient.mk_surjective
  refine ⟨P.valuation (RatFunc Fq), isEquiv_placePrime x hX,
    HeightOneSpectrum.valuation_exists_uniformizer _ P,
    Set.range fun q => algebraMap Fq[X] (RatFunc Fq) (sec q), Set.finite_range _,
    by rintro _ ⟨q, rfl⟩; exact HeightOneSpectrum.valuation_le_one _ _, fun g hg => ?_⟩
  have hd : g.denom ∉ P.asIdeal := by
    rw [← RatFunc.num_div_denom g] at hg
    refine (P.valuation_div_le_one_iff (RatFunc Fq) g.num (RatFunc.denom_ne_zero g) ?_).1 hg
    intro hb ha
    obtain ⟨u, u', huu⟩ := RatFunc.isCoprime_num_denom g
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huu ▸ add_mem (Ideal.mul_mem_left _ u ha) (Ideal.mul_mem_left _ u' hb)))
  have hne : Ideal.Quotient.mk P.asIdeal g.denom ≠ 0 := fun h =>
    hd (Ideal.Quotient.eq_zero_iff_mem.1 h)
  refine ⟨_, ⟨Ideal.Quotient.mk P.asIdeal g.num * (Ideal.Quotient.mk P.asIdeal g.denom)⁻¹, rfl⟩, ?_⟩
  set o := sec (Ideal.Quotient.mk P.asIdeal g.num * (Ideal.Quotient.mk P.asIdeal g.denom)⁻¹)
  have hd0 : algebraMap Fq[X] (RatFunc Fq) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have he : g - algebraMap Fq[X] (RatFunc Fq) o =
      algebraMap Fq[X] (RatFunc Fq) (g.num - g.denom * o) /
        algebraMap Fq[X] (RatFunc Fq) g.denom := by
    rw [map_sub, map_mul, sub_div, mul_div_cancel_left₀ _ hd0, RatFunc.num_div_denom]
  rw [he, map_div₀, (P.valuation_eq_one_iff_notMem (K := RatFunc Fq)).2 hd, div_one,
    HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    map_mul, Function.surjInv_eq Ideal.Quotient.mk_surjective, mul_comm (Ideal.Quotient.mk _ _),
    inv_mul_cancel_right₀ hne, sub_self]

/-- The expansion of `p(t) · t^{-d}` in powers of `t⁻¹`: constant term `p_d`, the rest small. -/
lemma inftyClaim {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation (RatFunc Fq) Γ)
    (hC : ∀ c : Fq, c ≠ 0 → u (RatFunc.C c) = 1) (hT : u (1 / RatFunc.X) < 1)
    (p : Fq[X]) (d : ℕ) (hp : p.natDegree ≤ d) :
    u (algebraMap Fq[X] (RatFunc Fq) p * (1 / RatFunc.X) ^ d) ≤ 1 ∧
      (u (algebraMap Fq[X] (RatFunc Fq) p * (1 / RatFunc.X) ^ d) < 1 ↔ p.coeff d = 0) := by
  set T : RatFunc Fq := 1 / RatFunc.X with hTdef
  have hXT : RatFunc.X * T = 1 := mul_one_div_cancel RatFunc.X_ne_zero
  have hCle : ∀ c : Fq, u (RatFunc.C c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hC c hc).le
  have hdecomp : algebraMap Fq[X] (RatFunc Fq) p * T ^ d =
      RatFunc.C (p.coeff d) + ∑ i ∈ Finset.range d, RatFunc.C (p.coeff i) * T ^ (d - i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    rw [map_sum, Finset.sum_mul, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_assoc, ← mul_pow,
        hXT, one_pow, mul_one]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := (Finset.mem_range.1 hi).le
      have hpow : T ^ d = T ^ (d - i) * T ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hpow]
      rw [show RatFunc.C (p.coeff i) * RatFunc.X ^ i * (T ^ (d - i) * T ^ i) =
        RatFunc.C (p.coeff i) * T ^ (d - i) * (RatFunc.X * T) ^ i by ring, hXT, one_pow, mul_one]
  have hrest : u (∑ i ∈ Finset.range d, RatFunc.C (p.coeff i) * T ^ (d - i)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    have hne : d - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hCle _)).trans_lt (pow_lt_one' hT hne)
  rw [hdecomp]
  refine ⟨(Valuation.map_add _ _ _).trans (max_le (hCle _) hrest.le), ?_⟩
  by_cases hc : p.coeff d = 0
  · simp only [hc, map_zero, zero_add, iff_true]
    exact hrest
  · rw [Valuation.map_add_eq_of_lt_left u (by rw [hC _ hc]; exact hrest), hC _ hc]
    simp [hc]

/-- At a place not containing `t`, nonzero constants are units. -/
lemma valuation_C_of_place (x : Place Fq (RatFunc Fq)) (c : Fq) (hc : c ≠ 0) :
    x.valuation (RatFunc.C c) = 1 := by
  have h1 : x.valuation (RatFunc.C c) ≤ 1 :=
    (x.1.valuation_le_one_iff _).2 (by rw [← RatFunc.algebraMap_eq_C]; exact x.2.2 c)
  have h2 : x.valuation (RatFunc.C c⁻¹) ≤ 1 :=
    (x.1.valuation_le_one_iff _).2 (by rw [← RatFunc.algebraMap_eq_C]; exact x.2.2 _)
  have h3 : x.valuation (RatFunc.C c) * x.valuation (RatFunc.C c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : x.1.ValueGroup) = _ := h3.symm
    _ ≤ x.valuation (RatFunc.C c) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

/-- Two polynomials `n`, `d ≠ 0` do not both vanish in degree `max (deg n) (deg d)`. -/
lemma coeff_max_ne_zero (n d : Fq[X]) (hd : d ≠ 0) :
    ¬ (n.coeff (max n.natDegree d.natDegree) = 0 ∧ d.coeff (max n.natDegree d.natDegree) = 0) := by
  rintro ⟨hn, hd'⟩
  rcases le_total n.natDegree d.natDegree with h | h
  · rw [max_eq_right h] at hd'
    exact hd (leadingCoeff_eq_zero.1 hd')
  · rw [max_eq_left h] at hn
    have hn0 : n = 0 := leadingCoeff_eq_zero.1 hn
    have hm : max n.natDegree d.natDegree = d.natDegree := by
      rw [hn0, natDegree_zero] at h ⊢; omega
    rw [hm] at hd'
    exact hd (leadingCoeff_eq_zero.1 hd')

open Classical in
/-- A place not containing `t` is the place at infinity. -/
theorem isEquiv_infty (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∉ x.1) :
    x.valuation.IsEquiv (RatFunc.inftyValuation Fq) := by
  have hTv : x.valuation (1 / RatFunc.X) < 1 := by
    rw [one_div, map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun h => hX ((x.1.valuation_le_one_iff _).1 h))
  have hTw : RatFunc.inftyValuation Fq (1 / RatFunc.X) < 1 := by
    rw [RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have cv := inftyClaim x.valuation (valuation_C_of_place x) hTv
  have cw := inftyClaim (RatFunc.inftyValuation Fq) (fun c hc => RatFunc.inftyValuation.C _ hc) hTw
  refine isEquiv_of_fraction _ _
    {r | x.valuation r ≤ 1 ∧ RatFunc.inftyValuation Fq r ≤ 1 ∧
      (x.valuation r < 1 ↔ RatFunc.inftyValuation Fq r < 1)}
    (fun r hr => hr.1) (fun r hr => hr.2.1) (fun r hr => hr.2.2) fun f => ?_
  set D := max f.num.natDegree f.denom.natDegree
  have hn := cv f.num D (le_max_left _ _)
  have hn' := cw f.num D (le_max_left _ _)
  have hd := cv f.denom D (le_max_right _ _)
  have hd' := cw f.denom D (le_max_right _ _)
  refine ⟨_, ⟨hn.1, hn'.1, hn.2.trans hn'.2.symm⟩, _, ⟨hd.1, hd'.1, hd.2.trans hd'.2.symm⟩,
    mul_ne_zero (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
      (pow_ne_zero _ (one_div_ne_zero RatFunc.X_ne_zero)), ?_, ?_⟩
  · rw [mul_div_mul_right _ _ (pow_ne_zero _ (one_div_ne_zero RatFunc.X_ne_zero)),
      RatFunc.num_div_denom]
  · rintro ⟨ha, hb⟩
    exact coeff_max_ne_zero _ _ (RatFunc.denom_ne_zero f) ⟨hn.2.1 ha, hd.2.1 hb⟩

open Classical in
/-- The place at infinity is good. -/
theorem isGood_of_X_notMem [Finite Fq] (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∉ x.1) :
    IsGood x := by
  have hTw : RatFunc.inftyValuation Fq (1 / RatFunc.X) < 1 := by
    rw [RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have cw := inftyClaim (RatFunc.inftyValuation Fq) (fun c hc => RatFunc.inftyValuation.C _ hc) hTw
  refine ⟨_, isEquiv_infty x hX, ⟨_, RatFunc.inftyValuation.X_inv Fq⟩,
    Set.range RatFunc.C, Set.finite_range _, ?_, fun g hg => ?_⟩
  · rintro _ ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact (RatFunc.inftyValuation.C _ hc).le
  set D := max g.num.natDegree g.denom.natDegree
  set T : RatFunc Fq := 1 / RatFunc.X
  have hT0 : T ^ D ≠ 0 := pow_ne_zero _ (one_div_ne_zero RatFunc.X_ne_zero)
  have hg' : g = algebraMap Fq[X] (RatFunc Fq) g.num * T ^ D /
      (algebraMap Fq[X] (RatFunc Fq) g.denom * T ^ D) := by
    rw [mul_div_mul_right _ _ hT0, RatFunc.num_div_denom]
  have hd := cw g.denom D (le_max_right _ _)
  have hb : g.denom.coeff D ≠ 0 := by
    intro hb
    have ha : g.num.coeff D ≠ 0 := fun ha =>
      coeff_max_ne_zero _ _ (RatFunc.denom_ne_zero g) ⟨ha, hb⟩
    have hwa := le_antisymm (cw g.num D (le_max_left _ _)).1
      (not_lt.1 fun h => ha ((cw g.num D (le_max_left _ _)).2.1 h))
    have hwb := hd.2.2 hb
    rw [hg', map_div₀, hwa, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)) hT0)))] at hg
    exact absurd hwb (not_lt.2 hg)
  have hwb : RatFunc.inftyValuation Fq (algebraMap Fq[X] (RatFunc Fq) g.denom * T ^ D) = 1 :=
    le_antisymm hd.1 (not_lt.1 fun h => hb (hd.2.1 h))
  set q : Fq := g.num.coeff D / g.denom.coeff D
  refine ⟨RatFunc.C q, ⟨q, rfl⟩, ?_⟩
  have he : g - RatFunc.C q =
      algebraMap Fq[X] (RatFunc Fq) (g.num - Polynomial.C q * g.denom) * T ^ D /
        (algebraMap Fq[X] (RatFunc Fq) g.denom * T ^ D) := by
    have hb0 : algebraMap Fq[X] (RatFunc Fq) g.denom * T ^ D ≠ 0 :=
      mul_ne_zero (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)) hT0
    have hnd : g * algebraMap Fq[X] (RatFunc Fq) g.denom = algebraMap Fq[X] (RatFunc Fq) g.num :=
      (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g))).1
        (RatFunc.num_div_denom g).symm
    rw [eq_div_iff hb0, map_sub, map_mul, RatFunc.algebraMap_C, ← hnd]
    ring
  have hdeg : (g.num - Polynomial.C q * g.denom).natDegree ≤ D :=
    (natDegree_sub_le _ _).trans (max_le (le_max_left _ _)
      ((natDegree_C_mul_le _ _).trans (le_max_right _ _)))
  rw [he, map_div₀, hwb, div_one]
  refine (cw _ D hdeg).2.2 ?_
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hb, sub_self]

/-- Every place of `𝔽_q(t)/𝔽_q` is good. -/
theorem isGood [Finite Fq] (x : Place Fq (RatFunc Fq)) : IsGood x := by
  by_cases hX : RatFunc.X ∈ x.1
  · exact isGood_of_X_mem x hX
  · exact isGood_of_X_notMem x hX

end RatFuncPlaces

/-- **Place normalisations of `𝔽₂(t)`**, `E = ℂ`: at every place `x` of the projective line over
`𝔽₂` the valuation `ord_x` normalised by a uniformizer, and `√q_x ∈ ℝ_{>0} ⊆ ℂ`. -/
def placeNormalizationF2 : PlaceNormalization ℂ (ZMod 2) (RatFunc (ZMod 2)) :=
  normalizationOfGood isGood

section Diagonal

open IsDedekindDomain

variable {Fq : Type*} [Field Fq]

/-- A place is determined by any valuation equivalent to its own. -/
lemma val_eq_of_isEquiv (x : Place Fq (RatFunc Fq)) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation (RatFunc Fq) Γ)
    (h : x.valuation.IsEquiv w) : x.1 = w.valuationSubring :=
  (ValuationSubring.valuationSubring_valuation x.1).symm.trans
    ((Valuation.isEquiv_iff_valuationSubring _ _).1 h)

open Classical in
/-- Every `c ∈ 𝔽_q(t)` is integral at all but finitely many places (its poles). -/
theorem finite_setOf_notMem (c : RatFunc Fq) :
    {x : Place Fq (RatFunc Fq) | c ∉ x.1}.Finite := by
  let φ : Place Fq (RatFunc Fq) → Option (HeightOneSpectrum Fq[X]) := fun x =>
    if hX : RatFunc.X ∈ x.1 then some (placePrime x hX) else none
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : RatFunc.X ∈ x.1 <;> by_cases hy : RatFunc.X ∈ y.1 <;>
      simp only [φ, hx, hy, dite_true, dite_false, Option.some.injEq, reduceCtorEq] at hxy
    · rw [val_eq_of_isEquiv x _ (isEquiv_placePrime x hx),
        val_eq_of_isEquiv y _ (isEquiv_placePrime y hy), hxy]
    · rw [val_eq_of_isEquiv x _ (isEquiv_infty x hx), val_eq_of_isEquiv y _ (isEquiv_infty y hy)]
  refine (((Set.finite_singleton none).union
    ((HeightOneSpectrum.Support.finite Fq[X] c).image some)).preimage hφ.injOn).subset ?_
  intro x hx
  by_cases hX : RatFunc.X ∈ x.1
  · refine Or.inr ⟨placePrime x hX, ?_, by simp only [φ, dif_pos hX]⟩
    exact not_le.1 fun h =>
      hx ((x.1.valuation_le_one_iff c).1 ((isEquiv_placePrime x hX).le_one_iff_le_one.2 h))
  · exact Or.inl (by simp only [φ, dif_neg hX]; rfl)

/-- `F → K_x` as a ring map. -/
def toCompletion (x : Place Fq (RatFunc Fq)) : RatFunc Fq →+* x.Completion :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv x.valuation).symm.toRingHom

/-- The diagonal embedding `F → A`, `c ↦ (c)_x`, of `𝔽_q(t)` into its adeles. -/
def diag : RatFunc Fq →+* AdeleRing Fq (RatFunc Fq) where
  toFun c := ⟨fun x => (c : x.Completion), Filter.eventually_cofinite.2
    ((finite_setOf_notMem c).subset fun x hx hc => hx (by
      change Valued.v (c : x.Completion) ≤ 1
      rw [valued_coe]
      exact (x.1.valuation_le_one_iff c).2 hc))⟩
  map_one' := RestrictedProduct.ext _ _ fun x => (toCompletion x).map_one
  map_mul' a b := RestrictedProduct.ext _ _ fun x => (toCompletion x).map_mul a b
  map_zero' := RestrictedProduct.ext _ _ fun x => (toCompletion x).map_zero
  map_add' a b := RestrictedProduct.ext _ _ fun x => (toCompletion x).map_add a b

end Diagonal

/-- The constant functions on `G`. -/
def constants (G : Type*) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∃ c : ℂ, f = fun _ => c}
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by rintro r _ ⟨a, rfl⟩; exact ⟨r * a, rfl⟩

/-- **The trivial Hecke character of `𝔽₂(t)`** as an unramified cuspidal automorphic
representation of `GL_1(A)`: the constant functions on `GL_1(F) \ GL_1(A) / GL_1(O)`, with the
diagonal embedding `F → A` of the projective line over `𝔽₂`; `f_π = 1`. -/
def trivialHeckeRepF2 : UnramifiedCuspidalAutomorphicRep ℂ (ZMod 2) (RatFunc (ZMod 2)) 1 where
  diag := diag
  diag_apply _ _ := rfl
  carrier := constants _
  automorphic := by rintro _ ⟨c, rfl⟩ _ _; rfl
  smooth := by rintro _ ⟨c, rfl⟩; exact IsLocallyConstant.const c
  cuspidal f _ := Matrix.GeneralLinearGroup.isCuspidal_glOne _ f
  stable := by rintro h _ ⟨c, rfl⟩; exact ⟨c, rfl⟩
  irreducible := by
    have h1 : (fun _ => (1 : ℂ)) ∈
        constants (GL (Fin 1) (AdeleRing (ZMod 2) (RatFunc (ZMod 2)))) := ⟨1, rfl⟩
    refine ⟨fun h => ?_, fun U hU _ => ?_⟩
    · have h2 : (fun _ => (1 : ℂ)) ∈
          (⊥ : Submodule ℂ (GL (Fin 1) (AdeleRing (ZMod 2) (RatFunc (ZMod 2))) → ℂ)) := h ▸ h1
      exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).1 h2) 1)
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    right
    obtain ⟨f, hfU, hf0⟩ := (Submodule.ne_bot_iff U).1 h0
    obtain ⟨c, rfl⟩ := hU hfU
    have hc : c ≠ 0 := fun hc => hf0 (by subst hc; rfl)
    refine le_antisymm hU ?_
    rintro _ ⟨c', rfl⟩
    have : (fun _ => c') = (c' / c) •
        (fun _ : GL (Fin 1) (AdeleRing (ZMod 2) (RatFunc (ZMod 2))) => c) := by
      funext
      simp [div_mul_cancel₀ _ hc]
    rw [this]
    exact U.smul_mem _ hfU
  unramified := ⟨fun _ => 1, ⟨1, rfl⟩, fun h => one_ne_zero (congrFun h 1), fun _ _ _ => rfl⟩

section HeckeCharacter

open IsDedekindDomain Classical

variable {Fq : Type*} [Field Fq]

/-- The `ℤᵐ⁰`-valuation of `F` at a place: the `P`-adic one at a place containing `t`, else the
valuation at infinity. -/
def baseVal (x : Place Fq (RatFunc Fq)) : Valuation (RatFunc Fq) ℤᵐ⁰ :=
  if hX : RatFunc.X ∈ x.1 then (placePrime x hX).valuation (RatFunc Fq)
  else RatFunc.inftyValuation Fq

lemma isEquiv_baseVal (x : Place Fq (RatFunc Fq)) : x.valuation.IsEquiv (baseVal x) := by
  unfold baseVal
  split_ifs with hX
  · exact isEquiv_placePrime x hX
  · exact isEquiv_infty x hX

/-- The normalised `ℤᵐ⁰`-valuation `exp (-ord_x)` of `K_x`, extending `baseVal x`: it sends a
uniformizer to `exp (-1)`. -/
def ordVal (x : Place Fq (RatFunc Fq)) : Valuation x.Completion ℤᵐ⁰ :=
  normVal x (isEquiv_baseVal x)

lemma ordVal_coe (x : Place Fq (RatFunc Fq)) (r : RatFunc Fq) :
    ordVal x (r : x.Completion) = baseVal x r :=
  normVal_coe x _ r

lemma ordVal_le_one_iff (x : Place Fq (RatFunc Fq)) (a : x.Completion) :
    ordVal x a ≤ 1 ↔ a ∈ x.integers :=
  (normVal_isEquiv x _).le_one_iff_le_one

lemma eq_one_of_le_one {u v : ℤᵐ⁰} (hu : u ≤ 1) (hv : v ≤ 1) (h : u * v = 1) : u = 1 :=
  le_antisymm hu (h ▸ mul_le_of_le_one_right' hv)

/-- The degree of a place: `deg p` at the place of a prime `(p)` of `𝔽_q[t]`, `1` at infinity. -/
def placeDeg (x : Place Fq (RatFunc Fq)) : ℤ :=
  if hX : RatFunc.X ∈ x.1 then
    ((Submodule.IsPrincipal.generator (placePrime x hX).asIdeal).natDegree : ℤ)
  else 1

/-- `deg (c) = Σ_x deg x · ord_x c` for `c ∈ F`. -/
def degF (c : RatFunc Fq) : ℤ :=
  ∑ᶠ x : Place Fq (RatFunc Fq), placeDeg x * -WithZero.log (baseVal x c)

lemma baseVal_eq_one (x : Place Fq (RatFunc Fq)) {r : RatFunc Fq} (h0 : r ≠ 0) (hr : r ∈ x.1)
    (hr' : r⁻¹ ∈ x.1) : baseVal x r = 1 := by
  have h1 := (isEquiv_baseVal x).le_one_iff_le_one.1 ((x.1.valuation_le_one_iff r).2 hr)
  have h2 := (isEquiv_baseVal x).le_one_iff_le_one.1 ((x.1.valuation_le_one_iff _).2 hr')
  rw [map_inv₀] at h2
  exact eq_one_of_le_one h1 h2 (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 h0))

lemma finite_support_degF {c : RatFunc Fq} (hc : c ≠ 0) :
    (Function.support fun x : Place Fq (RatFunc Fq) =>
      placeDeg x * -WithZero.log (baseVal x c)).Finite := by
  refine ((finite_setOf_notMem c).union (finite_setOf_notMem c⁻¹)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (by simp only [baseVal_eq_one x hc h.1 h.2, WithZero.log_one, neg_zero, mul_zero])

lemma degF_mul {a b : RatFunc Fq} (ha : a ≠ 0) (hb : b ≠ 0) :
    degF (a * b) = degF a + degF b := by
  unfold degF
  rw [← finsum_add_distrib (finite_support_degF ha) (finite_support_degF hb)]
  refine finsum_congr fun x => ?_
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb),
    neg_add, mul_add]

lemma degF_of_forall {c : RatFunc Fq} (h : ∀ x : Place Fq (RatFunc Fq), baseVal x c = 1) :
    degF c = 0 :=
  (finsum_congr fun x => by rw [h x, WithZero.log_one, neg_zero, mul_zero]).trans finsum_zero

lemma degF_inv {a : RatFunc Fq} (ha : a ≠ 0) : degF a⁻¹ = -degF a := by
  have h := degF_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, degF_of_forall fun x => map_one _] at h
  omega

lemma inftyValuation_X_not_le_one : ¬ RatFunc.inftyValuation Fq RatFunc.X ≤ 1 := by
  rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

/-- The place of `𝔽_q(t)` at a height-one prime `P` of `𝔽_q[t]`. -/
def primePlace (P : HeightOneSpectrum Fq[X]) : Place Fq (RatFunc Fq) :=
  ⟨(P.valuation (RatFunc Fq)).valuationSubring, fun h => by
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer (RatFunc Fq)
    have : π⁻¹ ∈ (P.valuation (RatFunc Fq)).valuationSubring := by
      rw [h]; exact ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega, fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]
    exact P.valuation_le_one _⟩

/-- The place at infinity of `𝔽_q(t)`. -/
def inftyPlace : Place Fq (RatFunc Fq) :=
  ⟨(RatFunc.inftyValuation Fq).valuationSubring, fun h => by
    have : RatFunc.X ∈ (RatFunc.inftyValuation Fq).valuationSubring := by
      rw [h]; exact ValuationSubring.mem_top _
    exact inftyValuation_X_not_le_one this, fun c => by
    rw [Valuation.mem_valuationSubring_iff]
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C _ hc]⟩

lemma X_mem_primePlace (P : HeightOneSpectrum Fq[X]) : RatFunc.X ∈ (primePlace P).1 := by
  rw [← RatFunc.algebraMap_X]
  exact P.valuation_le_one _

lemma X_notMem_inftyPlace : RatFunc.X ∉ (inftyPlace (Fq := Fq)).1 :=
  inftyValuation_X_not_le_one

lemma placePrime_primePlace (P : HeightOneSpectrum Fq[X]) (hX : RatFunc.X ∈ (primePlace P).1) :
    placePrime (primePlace P) hX = P := by
  refine HeightOneSpectrum.ext (Ideal.ext fun p => ?_)
  change p ∈ placeIdeal _ hX ↔ _
  rw [mem_placeIdeal, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := RatFunc Fq)]
  exact (Valuation.isEquiv_valuation_valuationSubring _).symm.lt_one_iff_lt_one

lemma eq_primePlace (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∈ x.1) :
    x = primePlace (placePrime x hX) :=
  Subtype.ext (val_eq_of_isEquiv x _ (isEquiv_placePrime x hX))

lemma eq_inftyPlace (x : Place Fq (RatFunc Fq)) (hX : RatFunc.X ∉ x.1) : x = inftyPlace :=
  Subtype.ext (val_eq_of_isEquiv x _ (isEquiv_infty x hX))

lemma baseVal_inftyPlace : baseVal (inftyPlace (Fq := Fq)) = RatFunc.inftyValuation Fq :=
  dif_neg X_notMem_inftyPlace

lemma baseVal_primePlace (P : HeightOneSpectrum Fq[X]) :
    baseVal (primePlace P) = P.valuation (RatFunc Fq) := by
  simp only [baseVal, dif_pos (X_mem_primePlace P), placePrime_primePlace]

lemma placeDeg_primePlace (P : HeightOneSpectrum Fq[X]) :
    placeDeg (primePlace P) = ((Submodule.IsPrincipal.generator P.asIdeal).natDegree : ℤ) := by
  simp only [placeDeg, dif_pos (X_mem_primePlace P), placePrime_primePlace]

lemma placeDeg_inftyPlace : placeDeg (inftyPlace (Fq := Fq)) = 1 :=
  dif_neg X_notMem_inftyPlace

/-- The product formula for an irreducible polynomial `p`: `ord_p p = 1`, `ord_∞ p = -deg p`. -/
lemma degF_irreducible {p : Fq[X]} (hp : Irreducible p) :
    degF (algebraMap Fq[X] (RatFunc Fq) p) = 0 := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  let P : HeightOneSpectrum Fq[X] :=
    ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp0).2 hp.prime,
      Ideal.span_singleton_eq_bot.not.2 hp0⟩
  have hPX := X_mem_primePlace P
  have hne : primePlace P ≠ inftyPlace := fun h => X_notMem_inftyPlace (h ▸ hPX)
  have hval : ∀ x : Place Fq (RatFunc Fq), ∀ hX : RatFunc.X ∈ x.1, x ≠ primePlace P →
      baseVal x (algebraMap Fq[X] (RatFunc Fq) p) = 1 := by
    intro x hX hx
    rw [baseVal, dif_pos hX, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    intro hpQ
    refine hx ((eq_primePlace x hX).trans (congrArg primePlace (HeightOneSpectrum.ext ?_)))
    exact ((HeightOneSpectrum.isMaximal P).eq_of_le (placePrime x hX).isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hpQ)).symm
  unfold degF
  rw [finsum_eq_sum_of_support_subset _ (s := {primePlace P, inftyPlace}) ?_,
    Finset.sum_pair hne, baseVal_inftyPlace, placeDeg_inftyPlace, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial Fq hp0, WithZero.log_exp, placeDeg_primePlace,
    baseVal_primePlace, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton P hp0 rfl, WithZero.log_exp]
  · have : Associated (Submodule.IsPrincipal.generator P.asIdeal) p :=
      Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated this)]
    ring
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hX : RatFunc.X ∈ x.1
    · by_contra h
      exact hx (show _ * _ = _ by
        rw [hval x hX (fun e => h (Or.inl e)), WithZero.log_one, neg_zero, mul_zero])
    · exact Or.inr (eq_inftyPlace x hX)

/-- The product formula on `𝔽_q[t]`. -/
lemma degF_polynomial {p : Fq[X]} (hp : p ≠ 0) : degF (algebraMap Fq[X] (RatFunc Fq) p) = 0 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hp
  | h₂ u hu =>
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
    refine degF_of_forall fun x => baseVal_eq_one x ?_ ?_ ?_
    · exact RatFunc.algebraMap_ne_zero hp
    · rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact x.2.2 r
    · rw [RatFunc.algebraMap_C, ← map_inv₀, ← RatFunc.algebraMap_eq_C]; exact x.2.2 _
  | h₃ a q ha hq ih =>
    rw [map_mul, degF_mul (RatFunc.algebraMap_ne_zero hq.ne_zero)
      (RatFunc.algebraMap_ne_zero ha), degF_irreducible hq.irreducible, ih ha, add_zero]

/-- **The product formula** for `𝔽_q(t)`: `Σ_x deg x · ord_x c = 0` for `c ≠ 0`. -/
theorem degF_eq_zero {c : RatFunc Fq} (hc : c ≠ 0) : degF c = 0 := by
  have hn : c.num ≠ 0 := RatFunc.num_ne_zero hc
  rw [← RatFunc.num_div_denom c, div_eq_mul_inv, degF_mul (RatFunc.algebraMap_ne_zero hn)
    (inv_ne_zero (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c))),
    degF_inv (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)), degF_polynomial hn,
    degF_polynomial (RatFunc.denom_ne_zero c), neg_zero, add_zero]

/-- The entry of `g ∈ GL_1(R)`. -/
def entry {R : Type*} [CommRing R] (g : GL (Fin 1) R) : R := (g : Matrix (Fin 1) (Fin 1) R) 0 0

lemma entry_mul {R : Type*} [CommRing R] (g h : GL (Fin 1) R) :
    entry (g * h) = entry g * entry h := by
  simp [entry, Matrix.mul_apply]

lemma entry_mul_inv {R : Type*} [CommRing R] (g : GL (Fin 1) R) : entry g * entry g⁻¹ = 1 := by
  rw [← entry_mul, mul_inv_cancel]
  simp [entry]

lemma entry_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin 1) R) :
    entry (Matrix.GeneralLinearGroup.map f g) = f (entry g) := rfl

local notation "𝔸" => AdeleRing Fq (RatFunc Fq)

lemma entry_apply_mul_inv (g : GL (Fin 1) 𝔸) (x : Place Fq (RatFunc Fq)) :
    entry g x * entry g⁻¹ x = 1 := by
  rw [← RestrictedProduct.mul_apply, entry_mul_inv]
  rfl

/-- `ord_x` of the `x`-component of `g ∈ GL_1(A)`, one where that is a uniformizer. -/
def ordAt (g : GL (Fin 1) 𝔸) (x : Place Fq (RatFunc Fq)) : ℤ :=
  -WithZero.log (ordVal x (entry g x))

lemma ordAt_eq_zero (g : GL (Fin 1) 𝔸) (x : Place Fq (RatFunc Fq))
    (h1 : entry g x ∈ x.integers) (h2 : entry g⁻¹ x ∈ x.integers) : ordAt g x = 0 := by
  have := eq_one_of_le_one ((ordVal_le_one_iff _ _).2 h1) ((ordVal_le_one_iff _ _).2 h2)
    (by rw [← map_mul, entry_apply_mul_inv, map_one])
  rw [ordAt, this, WithZero.log_one, neg_zero]

lemma ordVal_entry_ne_zero (g : GL (Fin 1) 𝔸) (x : Place Fq (RatFunc Fq)) :
    ordVal x (entry g x) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one (entry_apply_mul_inv g x))

lemma finite_support_ordAt (g : GL (Fin 1) 𝔸) :
    (Function.support fun x => placeDeg x * ordAt g x).Finite := by
  refine ((Filter.eventually_cofinite.1 (entry g).2).union
    (Filter.eventually_cofinite.1 (entry g⁻¹).2)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (by simp only [ordAt_eq_zero g x h.1 h.2, mul_zero])

/-- The degree `deg g = Σ_x deg x · ord_x g_x` of an idele `g ∈ GL_1(A)`. -/
def degree (g : GL (Fin 1) 𝔸) : ℤ := ∑ᶠ x, placeDeg x * ordAt g x

lemma degree_mul (g h : GL (Fin 1) 𝔸) : degree (g * h) = degree g + degree h := by
  unfold degree
  rw [← finsum_add_distrib (finite_support_ordAt g) (finite_support_ordAt h)]
  refine finsum_congr fun x => ?_
  rw [ordAt, ordAt, ordAt, entry_mul, RestrictedProduct.mul_apply, map_mul,
    WithZero.log_mul (ordVal_entry_ne_zero g x) (ordVal_entry_ne_zero h x), neg_add, mul_add]

lemma degree_eq_zero (g : GL (Fin 1) 𝔸) (h1 : entry g ∈ integralAdeles Fq (RatFunc Fq))
    (h2 : entry g⁻¹ ∈ integralAdeles Fq (RatFunc Fq)) : degree g = 0 :=
  (finsum_congr fun x => by rw [ordAt_eq_zero g x (h1 x) (h2 x), mul_zero]).trans finsum_zero

/-- Principal ideles have degree `0` (the product formula). -/
lemma degree_map_diag (γ : GL (Fin 1) (RatFunc Fq)) :
    degree (Matrix.GeneralLinearGroup.map diag γ) = 0 := by
  have hγ : entry γ ≠ 0 := left_ne_zero_of_mul_eq_one (entry_mul_inv γ)
  refine (finsum_congr fun x => ?_).trans (degF_eq_zero hγ)
  rw [ordAt, entry_map]
  change _ * -WithZero.log (ordVal x ((entry γ : RatFunc Fq) : x.Completion)) = _
  rw [ordVal_coe]

lemma isLocallyConstant_degree : IsLocallyConstant (degree (Fq := Fq)) := by
  have hO : IsOpen (integralAdeles Fq (RatFunc Fq) : Set 𝔸) :=
    RestrictedProduct.isOpen_forall_mem fun x => Valued.isOpen_integer _
  have hc : Continuous (entry : GL (Fin 1) 𝔸 → 𝔸) := Units.continuous_val.matrix_elem 0 0
  have hc' : Continuous fun g : GL (Fin 1) 𝔸 => entry g⁻¹ :=
    Units.continuous_coe_inv.matrix_elem 0 0
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨{h | entry h * entry g⁻¹ ∈
    integralAdeles Fq (RatFunc Fq) ∧ entry g * entry h⁻¹ ∈ integralAdeles Fq (RatFunc Fq)},
    (hO.preimage (hc.mul continuous_const)).inter (hO.preimage (continuous_const.mul hc')),
    ⟨by rw [entry_mul_inv]; exact one_mem _, by rw [entry_mul_inv]; exact one_mem _⟩,
    fun h ⟨h1, h2⟩ => ?_⟩
  have h0 : degree (h * g⁻¹) = 0 := degree_eq_zero _ (by rwa [entry_mul])
    (by rwa [mul_inv_rev, inv_inv, entry_mul])
  have := degree_mul (h * g⁻¹) g
  rw [inv_mul_cancel_right, h0, zero_add] at this
  exact this

/-- The unramified Hecke character `χ(g) = 2^{deg g}` of `GL_1(A)` (over `𝔽₂`, `χ = |·|⁻¹`). -/
def heckeChar (g : GL (Fin 1) 𝔸) : ℂ := (2 : ℂ) ^ degree g

lemma heckeChar_mul (g h : GL (Fin 1) 𝔸) : heckeChar (g * h) = heckeChar g * heckeChar h := by
  rw [heckeChar, degree_mul, zpow_add₀ two_ne_zero]
  rfl

lemma heckeChar_map_diag (γ : GL (Fin 1) (RatFunc Fq)) :
    heckeChar (Matrix.GeneralLinearGroup.map diag γ) = 1 := by
  rw [heckeChar, degree_map_diag, zpow_zero]

lemma heckeChar_integral (k : GL (Fin 1) (integralAdeles Fq (RatFunc Fq))) :
    heckeChar (Matrix.GeneralLinearGroup.map (integralAdeles Fq (RatFunc Fq)).subtype k) = 1 := by
  rw [heckeChar, degree_eq_zero _ ?_ ?_, zpow_zero]
  · rw [entry_map]
    exact (entry k).2
  · rw [← map_inv, entry_map]
    exact (entry k⁻¹).2

lemma heckeChar_ne_zero : heckeChar (Fq := Fq) ≠ 0 :=
  fun h => zpow_ne_zero _ two_ne_zero (congrFun h 1)

/-- The idele with the component `r ≠ 0` of `F` at the place `x` and `1` elsewhere. -/
def idele (x : Place Fq (RatFunc Fq)) {r : RatFunc Fq} (hr : r ≠ 0) : GL (Fin 1) 𝔸 :=
  have h {r s : RatFunc Fq} (hrs : r * s = 1) :
      RestrictedProduct.mulSingle _ x (toCompletion x r) *
        RestrictedProduct.mulSingle _ x (toCompletion x s) = (1 : 𝔸) := by
    rw [← RestrictedProduct.mulSingle_mul, ← map_mul, hrs, map_one,
      RestrictedProduct.mulSingle_one]
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom
    ⟨RestrictedProduct.mulSingle _ x (toCompletion x r),
      RestrictedProduct.mulSingle _ x (toCompletion x r⁻¹), h (mul_inv_cancel₀ hr),
      h (inv_mul_cancel₀ hr)⟩

lemma entry_idele (x : Place Fq (RatFunc Fq)) {r : RatFunc Fq} (hr : r ≠ 0) :
    entry (idele x hr) x = (r : x.Completion) := by
  change (RestrictedProduct.mulSingle _ x (toCompletion x r) : 𝔸) x = _
  rw [RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
  rfl

lemma entry_idele_of_ne {x y : Place Fq (RatFunc Fq)} {r : RatFunc Fq} (hr : r ≠ 0) (h : y ≠ x) :
    entry (idele x hr) y = 1 := by
  change (RestrictedProduct.mulSingle _ x (toCompletion x r) : 𝔸) y = _
  rw [RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_of_ne h]

lemma ordAt_idele (x : Place Fq (RatFunc Fq)) {r : RatFunc Fq} (hr : r ≠ 0) :
    ordAt (idele x hr) x = -WithZero.log (baseVal x r) := by
  rw [ordAt, entry_idele, ordVal_coe]

/-- The idele that is `t` at the place `(t)` and `1` elsewhere has order `1` there; the same holds
for every irreducible polynomial `p` in place of `t`. -/
theorem ordAt_idele_eq_one {p : Fq[X]} (hp : Irreducible p) (P : HeightOneSpectrum Fq[X])
    (hP : P.asIdeal = Ideal.span {p}) :
    ordAt (idele (primePlace P) (RatFunc.algebraMap_ne_zero hp.ne_zero)) (primePlace P) = 1 := by
  rw [ordAt_idele, baseVal_primePlace, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton P hp.ne_zero hP, WithZero.log_exp, neg_neg]

lemma degree_idele (x : Place Fq (RatFunc Fq)) {r : RatFunc Fq} (hr : r ≠ 0) :
    degree (idele x hr) = placeDeg x * -WithZero.log (baseVal x r) := by
  rw [degree, finsum_eq_single _ x fun y hy => ?_, ordAt_idele]
  rw [ordAt, entry_idele_of_ne hr hy, map_one, WithZero.log_one, neg_zero, mul_zero]

/-- The Hecke character is not trivial: at the idele `t⁻¹` at infinity it takes the value `2`. -/
theorem heckeChar_ne_one : ∃ g : GL (Fin 1) 𝔸, heckeChar g ≠ 1 := by
  refine ⟨idele inftyPlace (inv_ne_zero RatFunc.X_ne_zero), ?_⟩
  rw [heckeChar, degree_idele, baseVal_inftyPlace, placeDeg_inftyPlace, map_inv₀,
    RatFunc.inftyValuation.X, ← WithZero.exp_neg, WithZero.log_exp]
  norm_num

/-- **An unramified Hecke character of `𝔽_q(t)`** as an unramified cuspidal automorphic
representation of `GL_1(A)`: the line `ℂ · χ`, `χ(g) = 2^{deg g}`, which is left
`GL_1(F)`-invariant by the product formula and right `GL_1(O)`-invariant; `GL_1(A)` acts on it
through `χ`, nontrivially (`heckeChar_ne_one`). -/
def heckeRep : UnramifiedCuspidalAutomorphicRep ℂ Fq (RatFunc Fq) 1 where
  diag := diag
  diag_apply _ _ := rfl
  carrier := ℂ ∙ heckeChar
  automorphic := by
    intro f hf γ g
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    simp only [Pi.smul_apply, heckeChar_mul, heckeChar_map_diag, one_mul]
  smooth := by
    intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact isLocallyConstant_degree.comp fun d => a • (2 : ℂ) ^ d
  cuspidal f _ := Matrix.GeneralLinearGroup.isCuspidal_glOne _ f
  stable := by
    intro h f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine Submodule.mem_span_singleton.2 ⟨a * heckeChar h, funext fun g => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, heckeChar_mul]
    ring
  irreducible := by
    refine ⟨by rw [Ne, Submodule.span_singleton_eq_bot]; exact heckeChar_ne_zero,
      fun U hU _ => ?_⟩
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    right
    obtain ⟨f, hfU, hf0⟩ := (Submodule.ne_bot_iff U).1 h0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hU hfU)
    have ha : a ≠ 0 := by rintro rfl; exact hf0 (zero_smul _ _)
    refine le_antisymm hU ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    have := U.smul_mem a⁻¹ hfU
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  unramified := by
    refine ⟨heckeChar, Submodule.mem_span_singleton_self _, heckeChar_ne_zero, ?_⟩
    rintro _ ⟨k, rfl⟩ g
    rw [heckeChar_mul, heckeChar_integral, mul_one]

end HeckeCharacter

/-- **The Hecke character `|·|⁻¹` of `𝔽₂(t)`** (`g ↦ 2^{deg g}`, the function field of the
projective line over `𝔽₂`) as an unramified cuspidal automorphic representation of `GL_1(A)`,
`E = ℂ`: the line `ℂ · χ` in the functions on `GL_1(F) \ GL_1(A) / GL_1(O)`, on which `GL_1(A)`
acts by the nontrivial character `χ`; `f_π = χ`. -/
def heckeRepF2 : UnramifiedCuspidalAutomorphicRep ℂ (ZMod 2) (RatFunc (ZMod 2)) 1 :=
  heckeRep

end RT.Witnesses.NumberTheory.Automorphic.FunctionField.Satake
