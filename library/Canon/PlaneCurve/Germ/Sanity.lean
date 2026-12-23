/-
Tests for germs of plane curves.
-/
import Canon.PlaneCurve.Germ
import Canon.Lemmas.PlaneCurve.Units
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Canon.Lemmas.FurtherNotions.MathlibLinks.ConvergentSeries

/-!
# Tests for germs of plane curves

* The geometric series converges and the series `∑ n! xⁿ` does not, so `ℂ{x, y}` lies strictly
  between the polynomials and the formal series; `1 - x` is a unit and a series which vanishes at
  the origin is not.
* The values of the variables, of monomials and of the geometric series.
* The convergent series are the restricted power series of Mathlib for some radius, and the germs of
  the functions that are analytic at the origin.
* A series lies in the ideal `(xᵏ, y)` exactly when its coefficients at `1, x, …, x^(k-1)` vanish.
* The Milnor number of the smooth germ is `0` and that of `x^(k+1) + y²` is `k`: the node has `1`
  and the cusp `2`.
* The Milnor number does not see constants.
* A convergent series is a unit exactly when its constant term is not zero, so `ℂ{x, y}` is local.
* The ring of a germ through the origin is local with `(x, y)` as its maximal ideal and is not
  zero, and the ring of a germ which misses the origin is zero.
* In the ring of the node `xy = 0` the two coordinates are non-zero and their product is zero; in
  that of the double line `y² = 0` the class of `y` is non-zero and its square is zero; in the ring
  of the line `y = 0` the powers of `x` are independent.
* A series is convergent exactly when it converges absolutely on some bidisc; near the origin the
  value of a product is the product of the values.
* The product rule, and the Milnor number of `y²`, whose critical points are not isolated.
-/

namespace PlaneCurve
namespace Sanity

open MvPowerSeries

/-- The series `∑ xⁿ`. -/
noncomputable def geometric : convergentSeries :=
  ⟨fun d => if d 1 = 0 then 1 else 0, ⟨1, one_pos, 1, fun d => by
    rw [one_pow, mul_one]
    show ‖if d 1 = 0 then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp⟩⟩

theorem coeff_geometric (d : Fin 2 →₀ ℕ) :
    coeff d geometric.1 = if d 1 = 0 then 1 else 0 :=
  rfl

/-- The series `∑ n! xⁿ` is not convergent. -/
theorem not_isConvergent_factorial :
    ¬ IsConvergent fun d => if d 1 = 0 then ((d 0).factorial : ℂ) else 0 := by
  rintro ⟨r, hr, C, hC⟩
  obtain ⟨n, hn⟩ := ((Filter.Tendsto.eventually
    (FloorSemiring.tendsto_pow_div_factorial_atTop r⁻¹)
    (gt_mem_nhds (show (0 : ℝ) < 1 / (|C| + 1) by positivity))).exists)
  have h := hC (Finsupp.single 0 n)
  replace h : ‖if Finsupp.single (0 : Fin 2) n 1 = 0 then
      ((Finsupp.single (0 : Fin 2) n 0).factorial : ℂ) else 0‖ *
        r ^ (Finsupp.single (0 : Fin 2) n 0 + Finsupp.single (0 : Fin 2) n 1) ≤ C := h
  simp only [Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Finsupp.single_eq_same, add_zero, if_pos, Complex.norm_natCast] at h
  rw [inv_pow, ← one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    one_mul, mul_comm] at hn
  linarith [le_abs_self C]

/-- The geometric series times `1 - x` is `1`, so `1 - x` is a unit. -/
theorem isUnit_one_sub_X : IsUnit (1 - X 0) := by
  refine IsUnit.of_mul_eq_one geometric (Subtype.ext ?_)
  classical
  show (1 - MvPowerSeries.X (R := ℂ) (0 : Fin 2)) * geometric.1 = 1
  ext d
  rw [sub_mul, one_mul, map_sub, coeff_one, MvPowerSeries.X_def, coeff_monomial_mul,
    coeff_geometric, coeff_geometric]
  simp only [Finsupp.single_le_iff]
  by_cases h : d 0 = 0
  · by_cases h1 : d 1 = 0
    · have : d = 0 := Finsupp.ext fun i => by fin_cases i <;> simp [h, h1]
      simp [this]
    · have : d ≠ 0 := fun hd => h1 (by simp [hd])
      simp [h, h1, this]
  · have : d ≠ 0 := fun hd => h (by simp [hd])
    simp [Nat.one_le_iff_ne_zero, h, this]

/-- The constant term, as a ring homomorphism on `ℂ{x, y}`. -/
noncomputable def constant : convergentSeries →+* ℂ :=
  constantCoeff.comp (convergentSeries.val.toRingHom)

/-- A unit does not vanish at the origin. -/
theorem constant_ne_zero_of_isUnit {f : convergentSeries} (hf : IsUnit f) : constant f ≠ 0 :=
  (hf.map constant).ne_zero

/-- A series lies in `(xᵏ, y)` exactly when its coefficients at `xʲ`, `j < k`, vanish. -/
theorem mem_span_X_pow_X_iff (k : ℕ) (f : convergentSeries) :
    f ∈ Ideal.span {X 0 ^ k, X 1} ↔ ∀ j < k, coeff (Finsupp.single 0 j) f.1 = 0 := by
  classical
  constructor
  · intro hf j hj
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hf
    show coeff _ (a.1 * MvPowerSeries.X 0 ^ k + b.1 * MvPowerSeries.X 1) = 0
    rw [map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, coeff_mul_monomial,
      coeff_mul_monomial, if_neg, if_neg, add_zero]
    · intro h
      simpa using h 1
    · intro h
      have := h 0
      simp at this
      omega
  · intro hf
    obtain ⟨r, hr, C, hC⟩ := f.2
    have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hC 0)
    let a : MvPowerSeries (Fin 2) ℂ := fun d => if d 1 = 0 then coeff (d + Finsupp.single 0 k) f.1 else 0
    let b : MvPowerSeries (Fin 2) ℂ := fun d => coeff (d + Finsupp.single 1 1) f.1
    have ha : IsConvergent a := by
      refine ⟨r, hr, C / r ^ k, fun d => ?_⟩
      rw [le_div_iff₀ (by positivity)]
      rw [show coeff d a = if d 1 = 0 then coeff (d + Finsupp.single 0 k) f.1 else 0 from rfl]
      by_cases h : d 1 = 0
      · have := hC (d + Finsupp.single 0 k)
        simpa [h, pow_add, mul_assoc] using this
      · simpa [h] using hC0
    have hb : IsConvergent b := by
      refine ⟨r, hr, C / r, fun d => ?_⟩
      rw [le_div_iff₀ hr]
      rw [show coeff d b = coeff (d + Finsupp.single 1 1) f.1 from rfl]
      have := hC (d + Finsupp.single 1 1)
      simpa [pow_add, ← add_assoc, mul_assoc] using this
    refine Ideal.mem_span_pair.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    show a * MvPowerSeries.X 0 ^ k + b * MvPowerSeries.X 1 = f.1
    ext d
    rw [map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, coeff_mul_monomial,
      coeff_mul_monomial]
    by_cases h1 : d 1 = 0
    · rw [if_neg (show ¬ Finsupp.single 1 1 ≤ d from fun h => by simpa [h1] using h 1), add_zero]
      by_cases h0 : k ≤ d 0
      · rw [if_pos (Finsupp.single_le_iff.2 h0), mul_one]
        show (if _ then _ else _) = _
        rw [if_pos (by simp [h1]), tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)]
      · rw [if_neg (fun h => h0 (Finsupp.single_le_iff.1 h))]
        have : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i => by fin_cases i <;> simp [h1]
        rw [this]
        exact (hf _ (by omega)).symm
    · have hle : Finsupp.single (1 : Fin 2) 1 ≤ d :=
        Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h1)
      rw [if_pos hle, mul_one]
      have hb' : coeff (d - Finsupp.single 1 1) b = coeff d f.1 := by
        show coeff (d - Finsupp.single 1 1 + Finsupp.single 1 1) f.1 = _
        rw [tsub_add_cancel_of_le hle]
      rw [hb']
      split_ifs with h
      · have : coeff (d - Finsupp.single 0 k) a = 0 := if_neg (by simpa using h1)
        simp only [this, zero_mul, zero_add, mul_one]
      · rw [zero_add, mul_one]

/-- The quotient by `(xᵏ, y)` has dimension `k`. -/
theorem finrank_quotient_span_X_pow_X (k : ℕ) :
    Module.finrank ℂ (convergentSeries ⧸ Ideal.span {X 0 ^ k, X 1}) = k := by
  classical
  let φ : convergentSeries →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun j => (coeff (Finsupp.single 0 (j : ℕ))).comp convergentSeries.val.toLinearMap
  have hker : LinearMap.ker φ = (Ideal.span {X 0 ^ k, X 1}).restrictScalars ℂ := by
    ext f
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_span_X_pow_X_iff, funext_iff,
      Fin.forall_iff]
    rfl
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨∑ j : Fin k, v j • X 0 ^ (j : ℕ), funext fun i => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · show coeff _ (v i • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ (i : ℕ)) = v i
      simp [MvPowerSeries.X_pow_eq]
    · intro j _ hj
      show coeff _ (v j • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ (j : ℕ)) = 0
      have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      rw [map_smul, MvPowerSeries.X_pow_eq, coeff_monomial_ne (by
        intro h; exact this (Finsupp.single_injective _ h)), smul_zero]
    · simp
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ _).finrank_eq, ← hker,
    (φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fin_fun]

/-- The partial derivatives of the variables. -/
theorem partialDeriv_X (i j : Fin 2) : partialDeriv i (X j) = if i = j then 1 else 0 := by
  refine Subtype.ext ?_
  show MvPowerSeries.pderiv ℂ i (MvPowerSeries.X j) = _
  split_ifs with h
  · subst h; simp
  · rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]; rfl

/-- The smooth germ has Milnor number `0`. -/
theorem milnorNumber_X : milnorNumber (X 0) = 0 := by
  rw [milnorNumber, partialDeriv_X, partialDeriv_X, if_pos rfl]
  have : Subsingleton (convergentSeries ⧸ Ideal.span {(1 : convergentSeries),
      if (1 : Fin 2) = 0 then 1 else 0}) :=
    Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span (Or.inl rfl)))
  exact Module.finrank_eq_zero_of_subsingleton _ _

/-- The germ `x^(k+1) + y²` has Milnor number `k`: `1` for the node and `2` for the cusp. -/
theorem milnorNumber_X_pow_add_X_sq (k : ℕ) :
    milnorNumber (X 0 ^ (k + 1) + X 1 ^ 2) = k := by
  have hu : ∀ c : ℂ, c ≠ 0 → IsUnit (algebraMap ℂ convergentSeries c) := fun c hc =>
    (IsUnit.mk0 c hc).map _
  have e0 : partialDeriv 0 (X 0 ^ (k + 1) + X 1 ^ 2) =
      algebraMap ℂ convergentSeries ((k : ℂ) + 1) * X 0 ^ k := Subtype.ext <| by
    show MvPowerSeries.pderiv ℂ 0
      ((MvPowerSeries.X (R := ℂ) (0 : Fin 2)) ^ (k + 1) + MvPowerSeries.X 1 ^ 2) = _
    rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide)]
    simp [X]
  have e1 : partialDeriv 1 (X 0 ^ (k + 1) + X 1 ^ 2) =
      algebraMap ℂ convergentSeries 2 * X 1 := Subtype.ext <| by
    show MvPowerSeries.pderiv ℂ 1
      ((MvPowerSeries.X (R := ℂ) (0 : Fin 2)) ^ (k + 1) + MvPowerSeries.X 1 ^ 2) = _
    rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide)]
    rw [show ((algebraMap ℂ convergentSeries 2 * X 1 : convergentSeries) : MvPowerSeries (Fin 2) ℂ) =
      algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) 2 * MvPowerSeries.X 1 from rfl, map_ofNat]
    simp
  have hspan : Ideal.span {partialDeriv 0 (X 0 ^ (k + 1) + X 1 ^ 2),
      partialDeriv 1 (X 0 ^ (k + 1) + X 1 ^ 2)} = Ideal.span {X 0 ^ k, X 1} := by
    rw [e0, e1, Ideal.span_insert, Ideal.span_insert (X 0 ^ k),
      Ideal.span_singleton_mul_left_unit (hu _ (Nat.cast_add_one_ne_zero k)),
      Ideal.span_singleton_mul_left_unit (hu _ two_ne_zero)]
  rw [milnorNumber, hspan, finrank_quotient_span_X_pow_X]

/-- Adding a constant does not change the Milnor number: it reads the derivatives only. -/
theorem milnorNumber_add_algebraMap (f : convergentSeries) (c : ℂ) :
    milnorNumber (f + algebraMap ℂ convergentSeries c) = milnorNumber f := by
  have h : ∀ i, partialDeriv i (f + algebraMap ℂ convergentSeries c) = partialDeriv i f :=
    fun i => Subtype.ext <| by
      show MvPowerSeries.pderiv ℂ i (f.1 + algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c) = _
      rw [map_add, Derivation.map_algebraMap, add_zero]
      rfl
  rw [milnorNumber, h, h, milnorNumber]

/-- For a germ through the origin `(x, y)` is a maximal ideal of the local ring. -/
theorem maximalIdeal_isMaximal {f : convergentSeries} (hf : constant f = 0) :
    (maximalIdeal f).IsMaximal := by
  have hmem : ∀ g, g ∈ Ideal.span {X 0, X 1} ↔ constant g = 0 := fun g => by
    have h := mem_span_X_pow_X_iff 1 g
    rw [pow_one] at h
    rw [h]
    exact ⟨fun H => by simpa [constant] using H 0 one_pos,
      fun H j hj => by obtain rfl : j = 0 := (by omega); simpa [constant] using H⟩
  have heq : Ideal.span {X 0, X 1} = RingHom.ker constant := by
    ext g; rw [RingHom.mem_ker]; exact hmem g
  have : (Ideal.span {X 0, X 1} : Ideal convergentSeries).IsMaximal := by
    rw [heq]
    exact RingHom.ker_isMaximal_of_surjective constant
      fun c => ⟨algebraMap ℂ _ c, by
        show constantCoeff (MvPowerSeries.C (σ := Fin 2) c) = c
        simp⟩
  refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem, hmem]
  exact hf

/-- Some formal series does not converge. -/
theorem exists_notMem_convergentSeries :
    ∃ f : MvPowerSeries (Fin 2) ℂ, f ∉ convergentSeries :=
  ⟨_, not_isConvergent_factorial⟩

/-- The local ring of a germ through the origin is not zero. -/
theorem nontrivial_localRing {f : convergentSeries} (hf : constant f = 0) :
    Nontrivial (LocalRing f) :=
  Ideal.Quotient.nontrivial_iff.2 fun h =>
    constant_ne_zero_of_isUnit (Ideal.span_singleton_eq_top.1 h) hf

/-- The local ring of a germ which is a unit is zero. -/
theorem subsingleton_localRing {f : convergentSeries} (hf : IsUnit f) :
    Subsingleton (LocalRing f) :=
  Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hf)

/-- The equation of the curve vanishes in the local ring of the germ. -/
theorem algebraMap_self_eq_zero (f : convergentSeries) :
    algebraMap convergentSeries (LocalRing f) f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)

/-- The value of a monomial. -/
theorem eval_X_pow_mul (m n : ℕ) (a b : ℂ) : eval (X 0 ^ m * X 1 ^ n) a b = a ^ m * b ^ n := by
  classical
  have hc : ∀ d : Fin 2 →₀ ℕ, coeff d (X 0 ^ m * X 1 ^ n).1 =
      if d = Finsupp.single 0 m + Finsupp.single 1 n then 1 else 0 := fun d => by
    show coeff d ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ m * MvPowerSeries.X 1 ^ n) = _
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, monomial_mul_monomial, coeff_monomial,
      one_mul]
  rw [eval, tsum_eq_single (Finsupp.single 0 m + Finsupp.single 1 n) fun d hd => by
    rw [hc, if_neg hd, zero_mul, zero_mul]]
  rw [hc, if_pos rfl]
  simp

/-- The value of the geometric series is `(1 - a)⁻¹` inside the unit disc. -/
theorem eval_geometric {a : ℂ} (ha : ‖a‖ < 1) (b : ℂ) : eval geometric a b = (1 - a)⁻¹ := by
  rw [← tsum_geometric_of_norm_lt_one ha, eval]
  refine (Function.Injective.tsum_eq (g := fun n : ℕ => Finsupp.single (0 : Fin 2) n)
    (Finsupp.single_injective _) ?_).symm.trans (tsum_congr fun n => ?_)
  · intro d hd
    rw [Function.mem_support] at hd
    refine ⟨d 0, Finsupp.ext fun i => ?_⟩
    by_cases h1 : d 1 = 0
    · fin_cases i <;> simp [h1]
    · exact absurd (by simp [coeff_geometric, h1]) hd
  · simp [coeff_geometric]

/-- A convergent series is a unit exactly when it does not vanish at the origin. -/
theorem isUnit_iff_constant_ne_zero (f : convergentSeries) : IsUnit f ↔ constant f ≠ 0 :=
  ⟨constant_ne_zero_of_isUnit, isUnit_of_constantCoeff_ne_zero⟩

/-- The formal inverse of a convergent series which does not vanish at the origin converges. -/
theorem isConvergent_inv {f : convergentSeries} (hf : constant f ≠ 0) : IsConvergent f.1⁻¹ := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_constant_ne_zero f).2 hf
  have h : (u : convergentSeries).1 * (u⁻¹ : convergentSeriesˣ).1.1 = 1 :=
    congrArg Subtype.val u.mul_inv
  rw [(MvPowerSeries.inv_eq_iff_mul_eq_one (φ := (u⁻¹ : convergentSeriesˣ).1.1)
    (ψ := (u : convergentSeries).1) hf).2 (by rw [mul_comm]; exact h)]
  exact (u⁻¹ : convergentSeriesˣ).1.2

/-- `ℂ{x, y}` is a local ring. -/
theorem isLocalRing_convergentSeries : IsLocalRing convergentSeries := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  rcases eq_or_ne (constant f) 0 with h | h
  · refine Or.inr ((isUnit_iff_constant_ne_zero _).2 ?_)
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl ((isUnit_iff_constant_ne_zero f).2 h)

/-- The local ring of a germ through the origin is a local ring with `(x, y)` as maximal ideal. -/
theorem isLocalRing_localRing {f : convergentSeries} (hf : constant f = 0) :
    ∃ _ : IsLocalRing (LocalRing f), maximalIdeal f = IsLocalRing.maximalIdeal (LocalRing f) := by
  have := isLocalRing_convergentSeries
  have := nontrivial_localRing hf
  have h : IsLocalRing (LocalRing f) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
  exact ⟨h, IsLocalRing.eq_maximalIdeal (R := LocalRing f) (maximalIdeal_isMaximal hf)⟩

/-- The node `xy = 0`: neither coordinate vanishes on the germ, and their product does. -/
theorem mk_X_mul_mk_X_node :
    algebraMap convergentSeries (LocalRing (X 0 * X 1)) (X 0) ≠ 0 ∧
      algebraMap convergentSeries (LocalRing (X 0 * X 1)) (X 1) ≠ 0 ∧
      algebraMap convergentSeries (LocalRing (X 0 * X 1)) (X 0) *
        algebraMap convergentSeries (LocalRing (X 0 * X 1)) (X 1) = 0 := by
  classical
  have hcoeff : ∀ (i : Fin 2) (a : convergentSeries), a * (X 0 * X 1) ≠ X i := fun i a h => by
    have := congrArg (fun g : convergentSeries => coeff (Finsupp.single i 1) g.1) h
    simp only [X, MulMemClass.coe_mul, MvPowerSeries.X_def, monomial_mul_monomial,
      coeff_mul_monomial, coeff_monomial_same] at this
    rw [if_neg] at this
    · exact zero_ne_one this
    · intro hle
      fin_cases i
      · simpa using hle 1
      · simpa using hle 0
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    exact hcoeff 0 a ha
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    exact hcoeff 1 a ha
  · rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The double line `y² = 0`: `y` does not vanish on the germ, and its square does. -/
theorem mk_X_double_line :
    algebraMap convergentSeries (LocalRing (X 1 ^ 2)) (X 1) ≠ 0 ∧
      algebraMap convergentSeries (LocalRing (X 1 ^ 2)) (X 1) ^ 2 = 0 := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have := congrArg (fun g : convergentSeries => coeff (Finsupp.single 1 1) g.1) ha
    simp only [X, MulMemClass.coe_mul, SubmonoidClass.coe_pow, MvPowerSeries.X_pow_eq] at this
    simp only [MvPowerSeries.X_def, coeff_mul_monomial, coeff_monomial_same] at this
    rw [if_neg fun hle => by simpa using hle 1] at this
    exact zero_ne_one this
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The line `y = 0`: no non-trivial combination of the powers of `x` vanishes on it, so its ring
has infinite dimension. -/
theorem linearIndependent_X_pow_line :
    LinearIndependent ℂ fun n : ℕ =>
      algebraMap convergentSeries (LocalRing (X 1)) (X 0 ^ n) := by
  classical
  refine linearIndependent_iff'.2 fun s c hc j hj => ?_
  have hmem : ∑ n ∈ s, c n • X 0 ^ n ∈ Ideal.span {X 1} :=
    Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sum]; exact hc)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hmem
  have h := congrArg (fun g : convergentSeries => coeff (Finsupp.single 0 j) g.1) ha
  simp only [X, MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    SubmonoidClass.coe_pow] at h
  simp only [MvPowerSeries.X_pow_eq] at h
  simp only [MvPowerSeries.X_def, coeff_mul_monomial, map_sum, map_smul, coeff_monomial] at h
  rw [if_neg fun hle => by simpa using hle 1, Finset.sum_eq_single j
    (fun n _ hn => by rw [if_neg fun e => hn (Finsupp.single_injective _ e).symm, smul_zero])
    fun hns => absurd hj hns] at h
  simpa using h.symm

/-- The geometric series in two variables. -/
theorem summable_half_pow : Summable fun d : Fin 2 →₀ ℕ => (1 / 2 : ℝ) ^ (d 0 + d 1) := by
  have h : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_two
  refine (((finTwoArrowEquiv ℕ).symm.trans Finsupp.equivFunOnFinite.symm).summable_iff.1 ?_)
  refine (h.mul_of_nonneg h (fun _ => by positivity) fun _ => by positivity).congr fun p => ?_
  simp [pow_add]

/-- A series is convergent exactly when it converges absolutely on some bidisc. -/
theorem isConvergent_iff_summable (f : MvPowerSeries (Fin 2) ℂ) :
    IsConvergent f ↔
      ∃ r : ℝ, 0 < r ∧ Summable fun d : Fin 2 →₀ ℕ => ‖coeff d f‖ * r ^ (d 0 + d 1) := by
  constructor
  · rintro ⟨r, hr, C, hC⟩
    refine ⟨r / 2, half_pos hr, (summable_half_pow.mul_left C).of_nonneg_of_le
      (fun d => by positivity) fun d => ?_⟩
    rw [div_eq_mul_one_div r, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC d) (by positivity)
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, _, fun d => h.le_tsum d fun e _ => by positivity⟩

/-- Near the origin the value of a convergent series is the sum of an absolutely convergent
series. -/
theorem exists_summable_norm (f : convergentSeries) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r →
      Summable fun d : Fin 2 →₀ ℕ => ‖coeff d f.1 * a ^ d 0 * b ^ d 1‖ := by
  obtain ⟨r, hr, h⟩ := (isConvergent_iff_summable f.1).1 f.2
  refine ⟨r, hr, fun a b ha hb => h.of_nonneg_of_le (fun d => norm_nonneg _) fun d => ?_⟩
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
  gcongr

/-- The product of two absolutely convergent sums over the monomials. -/
theorem tsum_mul_tsum_monomials {F G : (Fin 2 →₀ ℕ) → ℂ} (hF : Summable fun d => ‖F d‖)
    (hG : Summable fun d => ‖G d‖) :
    (∑' d, F d) * ∑' d, G d =
      ∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, F p.1 * G p.2 :=
  Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hF.of_norm hG.of_norm
    (summable_mul_of_summable_norm hF hG)

/-- Near the origin the value of a product is the product of the values. -/
theorem exists_eval_mul (f g : convergentSeries) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r →
      eval (f * g) a b = eval f a b * eval g a b := by
  obtain ⟨r, hr, hf⟩ := exists_summable_norm f
  obtain ⟨s, hs, hg⟩ := exists_summable_norm g
  refine ⟨min r s, lt_min hr hs, fun a b ha hb => ?_⟩
  refine Eq.trans (tsum_congr fun d => ?_) (tsum_mul_tsum_monomials
    (hf a b (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _)))
    (hg a b (ha.trans (min_le_right _ _)) (hb.trans (min_le_right _ _)))).symm
  rw [MulMemClass.coe_mul, coeff_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply, Finsupp.add_apply,
    pow_add, pow_add]
  ring

/-- The product rule for the partial derivatives. -/
theorem partialDeriv_mul (i : Fin 2) (f g : convergentSeries) :
    partialDeriv i (f * g) = f * partialDeriv i g + g * partialDeriv i f :=
  Subtype.ext ((MvPowerSeries.pderiv ℂ i).leibniz f.1 g.1)

/-- A critical point which is not isolated: the algebra of `y² = 0` has infinite dimension, and
its Milnor number is `0` by convention. -/
theorem milnorNumber_X_sq : milnorNumber (X 1 ^ 2) = 0 := by
  have e : ∀ i, partialDeriv i (X 1 ^ 2) = X 1 * (2 * partialDeriv i (X 1)) := fun i => by
    rw [sq, partialDeriv_mul]; ring
  have h : Ideal.span {partialDeriv 0 (X 1 ^ 2), partialDeriv 1 (X 1 ^ 2)} = Ideal.span {X 1} := by
    have hu : IsUnit (2 : convergentSeries) := by
      have := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ convergentSeries)
      rwa [map_ofNat] at this
    rw [e, e, partialDeriv_X, partialDeriv_X, if_neg (by decide), if_pos rfl, mul_zero, mul_zero,
      mul_one, Ideal.span_insert_zero, mul_comm, Ideal.span_singleton_mul_left_unit hu]
  rw [milnorNumber, h]
  exact Cardinal.toNat_apply_of_aleph0_le linearIndependent_X_pow_line.aleph0_le_rank

/-- A series is convergent exactly when it is a restricted power series, in Mathlib's sense, for some
positive radius. -/
theorem isConvergent_iff_isRestricted (f : MvPowerSeries (Fin 2) ℂ) :
    IsConvergent f ↔ ∃ r : ℝ, 0 < r ∧ IsRestricted (fun _ => r) f :=
  FurtherNotions.isConvergent_iff_isRestricted f

open scoped Topology in
/-- The convergent series are the germs of analytic functions: a function that is analytic at the
origin has near it the values of exactly one convergent series. -/
theorem existsUnique_eval_eventuallyEq {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃! f : convergentSeries, g =ᶠ[𝓝 0] fun z => eval f z.1 z.2 :=
  FurtherNotions.existsUnique_eval_eventuallyEq hg

end Sanity
end PlaneCurve
