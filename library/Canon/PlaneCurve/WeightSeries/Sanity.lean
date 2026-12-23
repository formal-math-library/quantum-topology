/-
Tests for the weight series of nested punctual Hilbert schemes.
-/
import Canon.PlaneCurve.WeightSeries
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.Lemmas.PlaneCurve.WeightSeriesEval
import Canon.PlaneCurve.HilbertSeries.Sanity
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne.Sanity
import Canon.Algebra.Module.GradedModule.WeightPolynomial.Sanity
import Canon.Lemmas.Grassmannian.CoframeSection
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.PlaneCurve.NestedHilbert.Sanity
import Canon.Lemmas.FurtherTheory.PlaneCurve.NodeThree
import Canon.Lemmas.FurtherTheory.PlaneCurve.TwoPoints
import Canon.Lemmas.FurtherTheory.PlaneCurve.TwoSpheres
import Canon.Lemmas.FurtherTheory.PlaneCurve.WeightExponent

/-!
# Tests for the weight series

With the weight `0` on the schemes which are points: a germ through the origin has constant
coefficient `1 + a² t`; the smooth germ has `(1 + a² t)/(1 - q²)`, so that `W = 1` for it; a
singular germ has the term `a⁴ t⁴` at `q²`, the exponent of `t` being the square of that of `a²`;
at `t = -1` every coefficient is that of the series of Euler characteristics.  The weight
filtration gives the weight `0` on those points, so for a germ through the origin the series
starts with `(a/q)^(μ-1) (1 + a² t)`; for the smooth germ it is `(q/a) (1 + a² t)/(1 - q²)`, the
series of the unknot.  For the node `C^{[1 ≤ 2]}` is a projective line: nothing of its `H²` has
weight below two, its weight polynomial is `1 + t²`, and the series has `1 + a² (t + t³) + a⁴ t⁴`
two steps above the lowest power of `q`.

For every germ a class has weight below its degree exactly when it dies on all smooth projective
varieties over the scheme; regular maps from arbitrary projective varieties respect the weights,
and a biregular one carries the filtration exactly, so that the exponent `N ≥ l + m` of the
truncation does not matter.  For the node `C^{[3]}` is two projective lines meeting in a point:
its weight polynomial is `1 + 2 t²`, the sum over the two lines less the point.  Its `C^{[2 ≤ 4]}`
is two points, with the weight polynomial `2`.
-/

namespace PlaneCurve
namespace WeightSeriesSanity

open LaurentPolynomial (T C)
open AlgebraicTopology

variable {f : convergentSeries}
  {W : ∀ l m i : ℕ, IncreasingFiltration ℚ
    (singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i)}

/-- A coefficient of the series. -/
theorem nestedWeightSum_coeff (n : ℕ) :
    (nestedWeightSum f W).coeff n = if Even n then
      ∑ᶠ m : ℕ, C (T (2 * m : ℤ)) * T ((m : ℤ) ^ 2) *
        AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ))
          (IncreasingFiltration.weightPolynomial (W (n / 2) m)) else 0 := by
  rw [nestedWeightSum, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- There are no odd powers of `q`. -/
theorem nestedWeightSum_coeff_odd (k : ℕ) :
    (nestedWeightSum f W).coeff (2 * k + 1 : ℕ) = 0 := by
  rw [nestedWeightSum_coeff, if_neg (by simp [parity_simps])]

/-- A germ through the origin has constant coefficient `1 + a² t`. -/
theorem nestedWeightSum_coeff_zero (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (hW : ∀ m k, W 0 m 0 k = ⊤) :
    (nestedWeightSum f W).coeff (0 : ℕ) = 1 + C (T 2) * T 1 := by
  rw [nestedWeightSum_coeff, if_pos (by simp), Nat.zero_div,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2) fun m hm => ?_]
  · have h : ∀ m ≤ 1, IncreasingFiltration.weightPolynomial (W 0 m) = 1 := fun m hm =>
      have := nestedHilbertSpace_zero_subsingleton hf hm
      have := nonempty_nestedHilbertSpace_zero hf hm
      weightPolynomial_of_subsingleton _ _ (hW m)
    rw [Finset.sum_range_succ, Finset.sum_range_one, h 0 zero_le_one, h 1 le_rfl]
    simp
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    have := isEmpty_nestedHilbertSpace_zero hf hlt
    exact hm (by simp [weightPolynomial_of_isEmpty])

/-- At `t = -1` the constant coefficient is that of the series of Euler characteristics. -/
theorem eval_nestedWeightSum_coeff_zero (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (hW : ∀ m k, W 0 m 0 k = ⊤) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((nestedWeightSum f W).coeff (0 : ℕ)) =
      (nestedHilbertSeries f).coeff (0 : ℕ) := by
  rw [nestedWeightSum_coeff_zero hf hW, HilbertSeriesSanity.nestedHilbertSeries_coeff_zero hf]
  simp [sub_eq_add_neg]

/-- For a singular germ the coefficient of `q²` has `a⁴ t⁴` from the point of `C^{[1 ≤ 3]}`. -/
theorem nestedWeightSum_coeff_two_top (hf : f ∈ origin * origin)
    (hW : ∀ k, W 1 2 0 k = ⊤) :
    (((nestedWeightSum f W).coeff (2 : ℕ)).coeff 4).coeff 4 = 1 := by
  rw [nestedWeightSum_coeff, if_pos (by simp), show 2 / 2 = 1 from rfl,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 3) fun m hm => ?_]
  · have h : IncreasingFiltration.weightPolynomial (W 1 2) = 1 :=
      have := nestedHilbertSpace_one_two_subsingleton hf
      have := nonempty_nestedHilbertSpace_one_two hf
      weightPolynomial_of_subsingleton _ _ hW
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial_mul]
    simp
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    have := isEmpty_nestedHilbertSpace_one hf hlt
    exact hm (by simp [weightPolynomial_of_isEmpty])

/-- For the smooth germ the series is `(1 + a² t)/(1 - q²)`, so that `W = 1`. -/
theorem nestedWeightSum_smooth
    (W : ∀ l m i : ℕ, IncreasingFiltration ℚ
      (singularCohomologyB ℚ (nestedHilbertSpace (X 1) l m) ℚ i))
    (hW : ∀ l m k, W l m 0 k = ⊤) :
    (1 - HahnSeries.single (2 : ℤ) 1) * nestedWeightSum (X 1) W =
      HahnSeries.single 0 (1 + C (T 2) * T 1) := by
  have hc : ∀ l, (nestedWeightSum (X 1) W).coeff (2 * l : ℕ) = 1 + C (T 2) * T 1 := by
    intro l
    rw [nestedWeightSum_coeff, if_pos (by simp), Nat.mul_div_cancel_left _ two_pos,
      finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2) fun m hm => ?_]
    · have h : ∀ m ≤ 1, IncreasingFiltration.weightPolynomial (W l m) = 1 := fun m hm => by
        have : Subsingleton (nestedHilbertSpace (X 1) l m) := subsingleton_nestedHilbertSpace (by
          rw [HilbertSeriesSanity.nestedPairs_smooth, if_pos hm]
          exact Set.subsingleton_singleton)
        have : Nonempty (nestedHilbertSpace (X 1) l m) :=
          (HilbertSeriesSanity.nestedHilbertImage_smooth_nonempty l hm).to_subtype
        exact weightPolynomial_of_subsingleton _ _ (hW l m)
      rw [Finset.sum_range_succ, Finset.sum_range_one, h 0 zero_le_one, h 1 le_rfl]
      simp
    · by_contra hlt
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
      have := isEmpty_nestedHilbertSpace (f := X 1) (l := l) (m := m)
        (by rw [HilbertSeriesSanity.nestedPairs_smooth, if_neg (by omega)])
      exact hm (by simp [weightPolynomial_of_isEmpty])
  have hev : ∀ n, PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) *
      PowerSeries.mk fun n => (nestedWeightSum (X 1) W).coeff (n : ℕ)) =
      PowerSeries.coeff n (PowerSeries.C (1 + C (T 2) * T 1)) := by
    intro n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    simp only [PowerSeries.coeff_mk]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases k with _ | k
      · simpa using hc 0
      · rw [hc, if_pos (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, hc,
          if_neg (by omega), sub_self]
    · rcases k with _ | k
      · simpa using nestedWeightSum_coeff_odd (f := X 1) (W := W) 0
      · rw [nestedWeightSum_coeff_odd, if_pos (by omega),
          show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, nestedWeightSum_coeff_odd,
          if_neg (by omega), sub_self]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial (LaurentPolynomial ℤ)))
    (PowerSeries.ext hev)
  simp only [nestedWeightSum, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] at h
  simpa [nestedWeightSum, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C] using h

/-- The weights of `H^0` are `0`. -/
theorem nestedWeightFiltration_zero (f : convergentSeries) (l m k : ℕ) :
    nestedWeightFiltration f l m 0 k = ⊤ :=
  haveI := finite_truncation f (l + m)
  FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ (Nat.zero_le k)

/-- A germ through the origin has first coefficient `a^(μ-1) (1 + a² t)`, at `q^(1-μ)`. -/
theorem nestedWeightSeries_coeff_lowest (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    (nestedWeightSeries f).coeff (1 - (milnorNumber f : ℤ)) =
      C (T ((milnorNumber f : ℤ) - 1)) * (1 + C (T 2) * T 1) := by
  rw [nestedWeightSeries, HahnSeries.coeff_single_mul, sub_self,
    ← nestedWeightSum_coeff_zero hf fun m k => nestedWeightFiltration_zero f 0 m k]
  rfl

/-- For the smooth germ the series is `(q/a) (1 + a² t)/(1 - q²)`, that of the unknot. -/
theorem nestedWeightSeries_smooth :
    (1 - HahnSeries.single (2 : ℤ) 1) * nestedWeightSeries (X 1) =
      HahnSeries.single 1 (C (T (-1)) * (1 + C (T 2) * T 1)) := by
  have hμ : milnorNumber (X 1) = 0 := by
    rw [milnorNumber, PlaneCurve.Sanity.partialDeriv_X, PlaneCurve.Sanity.partialDeriv_X, if_pos rfl,
      if_neg (by decide)]
    have : Subsingleton (convergentSeries ⧸ Ideal.span {(0 : convergentSeries), 1}) :=
      Ideal.Quotient.subsingleton_iff.2
        ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span (Or.inr rfl)))
    exact Module.finrank_eq_zero_of_subsingleton _ _
  have h := nestedWeightSum_smooth (nestedWeightFiltration (X 1))
    fun l m k => nestedWeightFiltration_zero _ l m k
  have e : (1 - HahnSeries.single (2 : ℤ) 1) * nestedWeightSeries (X 1) =
      HahnSeries.single (1 - (milnorNumber (X 1) : ℤ)) (C (T ((milnorNumber (X 1) : ℤ) - 1))) *
        ((1 - HahnSeries.single (2 : ℤ) 1) * nestedWeightSum (X 1) (nestedWeightFiltration (X 1))) := by
    rw [nestedWeightSeries]; ring
  rw [e, h, hμ, HahnSeries.single_mul_single]
  simp

/-- At `t = -1` the whole series is `(a/q)^(μ-1)` times the series of Euler characteristics of the
first conjecture. -/
theorem eval_nestedWeightSeries (f : convergentSeries) (j : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((nestedWeightSeries f).coeff j) =
      (HahnSeries.single (1 - (milnorNumber f : ℤ)) (T ((milnorNumber f : ℤ) - 1)) *
        nestedHilbertSeries f).coeff j := by
  have hW : ∀ l m i, ∃ k, nestedWeightFiltration f l m i k = ⊤ := fun l m i =>
    haveI := finite_truncation f (l + m)
    ⟨i, FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ le_rfl⟩
  rw [nestedWeightSeries, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, map_mul,
    eval_neg_one_nestedWeightSum _ hW, LaurentPolynomial.eval₂_C, RingHom.id_apply]

section Node

/-! ### The projective line in the schemes of the node -/

open Module
open Grassmannian (IsCoframe pluckerCoord pairCoord)

attribute [local instance] Grassmannian.classicalTopology

/-- The rational cohomology of a space homeomorphic to the two-sphere: lines in degrees `0` and
`2`, and nothing else. -/
theorem finrank_cohomology_two_sphere {X : Type} [TopologicalSpace X]
    (h : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∀ i, FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ i)) ∧
    ∀ i, finrank ℚ (singularCohomologyB ℚ X ℚ i) = if i = 0 ∨ i = 2 then 1 else 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 2
  have hS : ∀ i, singularCohomologyB ℚ S ℚ i ≃ₗ[ℚ] singularCohomologyB ℚ X ℚ i := fun i =>
    singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ i h.toHomotopyEquiv
  have hpc : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one)
  have h0 : FiniteDimensional ℚ (singularCohomologyB ℚ S ℚ 0) ∧
      finrank ℚ (singularCohomologyB ℚ S ℚ 0) = 1 :=
    ⟨(singularCohomologyZeroEquivOfPathConnected ℚ S ℚ).symm.finiteDimensional,
      by rw [(singularCohomologyZeroEquivOfPathConnected ℚ S ℚ).finrank_eq, finrank_self]⟩
  have h2 : FiniteDimensional ℚ (singularCohomologyB ℚ S ℚ 2) ∧
      finrank ℚ (singularCohomologyB ℚ S ℚ 2) = 1 := by
    let E := singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2
      (Homeomorph.punitProd (X := S)).toHomotopyEquiv
    let ι := (singularCohomologyZeroEquivOfPathConnected ℚ PUnit.{1} ℚ).symm
    let L : ℚ →ₗ[ℚ] singularCohomologyB ℚ (PUnit.{1} × S) ℚ (0 + 2) :=
      ((cupProductB (p := 0) (LinearMap.mul ℚ ℚ)).flip
          (singularCohomologyB.map ℚ ℚ 2 (prodProjSnd PUnit.{1} S) x))
        ∘ₗ (singularCohomologyB.map ℚ ℚ 0 (prodProjFst PUnit.{1} S) ∘ₗ ι.toLinearMap)
    have hL : Function.Surjective L := fun γ => by
      obtain ⟨α, β, hγ⟩ := hx.exists_eq PUnit.{1} 0 γ
      have := subsingleton_singularCohomology_of_subsingleton ℚ PUnit.{1} ℚ (n := 0 + 2) (by simp)
      refine ⟨ι.symm β, ?_⟩
      rw [Subsingleton.elim α 0, map_zero] at hγ
      exact (congrArg (fun t => cupProductB (LinearMap.mul ℚ ℚ)
        (singularCohomologyB.map ℚ ℚ 0 (prodProjFst PUnit.{1} S) t)
        (singularCohomologyB.map ℚ ℚ 2 (prodProjSnd PUnit.{1} S) x))
          (ι.apply_symm_apply β)).trans ((zero_add _).symm.trans hγ)
    have := Module.Finite.of_surjective (E.symm.toLinearMap ∘ₗ L) (E.symm.surjective.comp hL)
    have hle := LinearMap.finrank_le_finrank_of_surjective (f := E.symm.toLinearMap ∘ₗ L)
      (E.symm.surjective.comp hL)
    rw [finrank_self] at hle
    have := Grassmannian.nontrivial_singularCohomology_two_sphere
    exact ⟨inferInstance, le_antisymm hle Module.finrank_pos⟩
  have hn : ∀ i, i ≠ 0 → i ≠ 2 → Subsingleton (singularCohomologyB ℚ S ℚ i) :=
    fun i => hx.subsingleton
  have key : ∀ i, FiniteDimensional ℚ (singularCohomologyB ℚ S ℚ i) ∧
      finrank ℚ (singularCohomologyB ℚ S ℚ i) = if i = 0 ∨ i = 2 then 1 else 0 := fun i => by
    split_ifs with hi
    · rcases hi with rfl | rfl
      exacts [h0, h2]
    · push Not at hi
      have := hn i hi.1 hi.2
      exact ⟨inferInstance, finrank_zero_of_subsingleton⟩
  exact ⟨fun i => have := (key i).1; (hS i).finiteDimensional,
    fun i => by rw [← (hS i).finrank_eq, (key i).2]⟩

/-- The direction read off a coframe of a point of the projective line. -/
def formDirection (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) : ℂ × ℂ :=
  (φ 0 (Pi.single 0 1), φ 0 (Pi.single 1 1))

theorem formDirection_ne_zero {W : Grassmannian ℂ (Fin 2 → ℂ) 1} {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)}
    (h : IsCoframe W φ) : formDirection φ ≠ 0 := fun h0 => by
  obtain ⟨v, hv⟩ := h.pi_surjective fun _ => 1
  have : φ 0 = 0 := (Pi.basisFun ℂ (Fin 2)).ext fun i => by
    rw [formDirection, Prod.ext_iff] at h0
    fin_cases i
    · simpa [Pi.basisFun_apply] using h0.1
    · simpa [Pi.basisFun_apply] using h0.2
  simpa [this] using congrFun hv 0

/-- The weight filtration of `C^{[1 ≤ 2]}` of the node: it is a projective line, so its
cohomology is a line of weight `0` in degree `0` and a line of weight `2` in degree `2`. -/
theorem nestedWeightFiltration_node_one_one :
    Nonempty (nestedHilbertSpace (X 0 * X 1) 1 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      nestedWeightFiltration (X 0 * X 1) 1 1 2 1 = ⊥ ∧
      nestedWeightFiltration (X 0 * X 1) 1 1 2 2 = ⊤ := by
  have := finite_truncation (X 0 * X 1) (1 + 1)
  let P := (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))
  let Y := nestedHilbertImage (X 0 * X 1) 1 1 (1 + 1)
  let np := NestedHilbertSanity.nodePoint
  choose co hco using fun W : P => Grassmannian.exists_isCoframe W.1.1
  let g : P → Y := fun W => np ⟨formDirection (co W), formDirection_ne_zero (hco W)⟩
  have hg : ∀ (W : P) (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (h : IsCoframe W.1.1 φ),
      g W = np ⟨formDirection φ, formDirection_ne_zero h⟩ := fun W φ h => by
    refine (NestedHilbertSanity.nodePoint_eq_iff _ _).2 ?_
    have := Grassmannian.PairVarietySanity.pluckerCoord_proportional (hco W) h (fun _ => Pi.single 0 1)
      (fun _ => Pi.single 1 1)
    simp [pluckerCoord] at this
    simp only [formDirection]
    linear_combination -this
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun W₀ => ?_
    obtain ⟨N, σ, hN, hW₀, hσ, hσN⟩ := Grassmannian.exists_section_coframe W₀.1.1
    let U : Set P := (fun W : P => W.1.1) ⁻¹' N
    have hU : IsOpen U := hN.preimage (continuous_fst.comp continuous_subtype_val)
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hW₀)
    rw [continuousOn_iff_continuous_domRestrict]
    have hσ' : ∀ (W : U) (j : Fin 2),
        Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) (σ W.1.1.1) 0 (Pi.single j 1) = σ W.1.1.1 0 j :=
      fun W j => by
        fin_cases j <;> simp [Grassmannian.rowForms, Basis.constr_apply_fintype, Pi.single_apply]
    have hc : Continuous fun W : U => (σ W.1.1.1 0 0, σ W.1.1.1 0 1) := by fun_prop
    refine (NestedHilbertSanity.continuous_nodePoint.comp
      (hc.subtype_mk fun W => ?_)).congr fun W => ?_
    · rw [← hσ' W 0, ← hσ' W 1]
      exact formDirection_ne_zero (hσN _ W.2)
    · refine Eq.trans ?_ (hg W.1 _ (hσN _ W.2)).symm
      simp [np, formDirection, hσ']
  have hinj : Function.Injective g := fun W W' h => by
    have hd := (NestedHilbertSanity.nodePoint_eq_iff _ _).1 h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine Grassmannian.PairVarietySanity.eq_of_le fun v hv => ?_
      rw [(hco W).mem_iff] at hv
      rw [(hco W').mem_iff]
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hv' := hv 0
      rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by
        ext k; fin_cases k <;> simp] at hv' ⊢
      simp only [map_add, map_smul, smul_eq_mul, formDirection] at hd hv' ⊢
      have hne := formDirection_ne_zero (hco W)
      rw [formDirection, Ne, Prod.ext_iff, not_and_or] at hne
      rcases hne with hne | hne <;> apply mul_left_cancel₀ hne
      · linear_combination (co W' 0 (Pi.single 0 1)) * hv' + v 1 * hd
      · linear_combination (co W' 0 (Pi.single 1 1)) * hv' - v 0 * hd
    · refine Grassmannian.PairVarietySanity.eq_of_le fun v _ => ?_
      obtain ⟨ψ, hψ⟩ := Grassmannian.exists_isCoframe W'.1.2
      exact hψ.mem_iff.2 fun i => i.elim0
  have hsurj : Function.Surjective g := fun Z => by
    obtain ⟨⟨d, hd⟩, rfl⟩ := NestedHilbertSanity.surjective_nodePoint Z
    let ξ : Dual ℂ (Fin 2 → ℂ) := d.1 • LinearMap.proj 0 + d.2 • LinearMap.proj 1
    have hξ : Function.Surjective ξ := LinearMap.surjective fun h => hd (Prod.ext
      (by simpa [ξ] using LinearMap.congr_fun h (Pi.single 0 1))
      (by simpa [ξ] using LinearMap.congr_fun h (Pi.single 1 1)))
    refine ⟨⟨(Grassmannian.PairVarietySanity.formPoint ξ hξ,
      Grassmannian.PairVarietySanity.fullPoint 2), trivial⟩, ?_⟩
    rw [hg _ _ (Grassmannian.PairVarietySanity.isCoframe_formPoint ξ hξ)]
    refine congrArg np (Subtype.ext ?_)
    simp [formDirection, ξ]
  have hcpt : CompactSpace P := (Grassmannian.isZariskiClosedPair_univ 2 1 0).compactSpace
  have : T2Space Y := by
    obtain ⟨n, _, -, ⟨e⟩⟩ := (isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1)
      (le_refl (1 + 1))).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
    exact e.isEmbedding.t2Space
  let e : P ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hgc
  obtain ⟨s⟩ := Grassmannian.PairVarietySanity.nonempty_homeomorph_sphere
  let fst : P ≃ₜ Grassmannian ℂ (Fin 2 → ℂ) 1 :=
    { toFun := fun W => W.1.1
      invFun := fun W => ⟨(W, Grassmannian.PairVarietySanity.fullPoint 2), trivial⟩
      left_inv := fun W => Subtype.ext (Prod.ext rfl (Grassmannian.PairVarietySanity.eq_of_le
        fun v _ => by
          obtain ⟨ψ, hψ⟩ := Grassmannian.exists_isCoframe W.1.2
          exact hψ.mem_iff.2 fun i => i.elim0))
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  refine ⟨⟨(e.symm.trans fst).trans s⟩, ?_,
    FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ le_rfl⟩
  have hreg : Grassmannian.IsRegularPairMap P Y g := by
    let ε : Truncation (X 0 * X 1) (1 + 1) →ₗ[ℂ] Fin 3 → ℂ :=
      (((Ideal.span {X 0 * X 1} ⊔ origin ^ (1 + 1)).restrictScalars ℂ).liftQ
        (LinearMap.pi ![LinearMap.proj 0 ∘ₗ NestedHilbertSanity.jetMap (1, 0), LinearMap.proj 1 ∘ₗ NestedHilbertSanity.jetMap (1, 0),
          LinearMap.proj 1 ∘ₗ NestedHilbertSanity.jetMap (0, 1)]) fun h hh => by
        have h₁ := (NestedHilbertSanity.mem_directionIdeal _ h).1
          (NestedHilbertSanity.node_kernel_le_directionIdeal (1, 0) hh)
        have h₂ := (NestedHilbertSanity.mem_directionIdeal _ h).1
          (NestedHilbertSanity.node_kernel_le_directionIdeal (0, 1) hh)
        ext i; fin_cases i <;> simp [h₁, h₂]) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ _).symm.toLinearMap
    have hε : ∀ h, ε (Ideal.Quotient.mk _ h) =
        ![NestedHilbertSanity.jetMap (1, 0) h 0, NestedHilbertSanity.jetMap (1, 0) h 1, NestedHilbertSanity.jetMap (0, 1) h 1] := fun h => by
      ext i; fin_cases i <;> rfl
    let Φ (d : ℂ × ℂ) : Fin 2 → Dual ℂ (Truncation (X 0 * X 1) (1 + 1)) :=
      ![LinearMap.proj 0 ∘ₗ ε, (d.1 • LinearMap.proj 1 + d.2 • LinearMap.proj 2) ∘ₗ ε]
    have hΦ : ∀ d : {d : ℂ × ℂ // d ≠ 0},
        IsCoframe (np d).1.2 (Φ d.1) ∧
          IsCoframe (np d).1.1 (fun _ : Fin 1 => LinearMap.proj 0 ∘ₗ ε) := by
      intro d
      constructor
      · refine SetLike.ext fun a => ?_
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Submodule.mem_iInf, NestedHilbertSanity.nodePoint_val, NestedHilbertSanity.nodePair_snd,
          Submodule.restrictScalars_mem, ← Ideal.mem_comap,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.2 (NestedHilbertSanity.node_kernel_le_directionIdeal d.1), NestedHilbertSanity.mem_directionIdeal,
          NestedHilbertSanity.mem_ker_jetMap, Fin.forall_fin_two]
        simp [Φ, hε, NestedHilbertSanity.jetMap]
      · refine SetLike.ext fun a => ?_
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
        show _ ↔ Ideal.Quotient.mk _ h ∈ (origin.map (Ideal.Quotient.mk _)).restrictScalars ℂ
        rw [Submodule.mem_iInf, Submodule.restrictScalars_mem, ← Ideal.mem_comap,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.2 NestedHilbertSanity.nodeKernel_le_maximal]
        simp [hε, NestedHilbertSanity.jetMap, mem_origin_iff]
    let c (j : Fin 2) : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ) :=
      .inl fun _ => Pi.single j 1
    let G (w : Fin (1 + 1) → Truncation (X 0 * X 1) (1 + 1)) :
        MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
      MvPolynomial.C (ε (w 0) 0) * (MvPolynomial.C (ε (w 1) 1) * MvPolynomial.X (c 0) +
          MvPolynomial.C (ε (w 1) 2) * MvPolynomial.X (c 1)) -
        MvPolynomial.C (ε (w 1) 0) * (MvPolynomial.C (ε (w 0) 1) * MvPolynomial.X (c 0) +
          MvPolynomial.C (ε (w 0) 2) * MvPolynomial.X (c 1))
    let F (v : Fin 1 → Truncation (X 0 * X 1) (1 + 1)) :
        MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
      MvPolynomial.C (ε (v 0) 0)
    have heval : ∀ (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ)) w,
        MvPolynomial.eval (pairCoord φ ψ) (G w) = pluckerCoord (Φ (formDirection φ)) w := by
      intro φ ψ w
      simp [G, c, pairCoord, pluckerCoord, Φ, formDirection, Matrix.det_fin_two]
      ring
    intro W
    refine ⟨F, G, fun φ ψ hφ _ => ⟨⟨fun _ => Ideal.Quotient.mk _ 1, ?_⟩, ?_⟩,
      fun y φ ψ φ' ψ' hφ _ hφ' hψ' => ⟨fun v v' => ?_, fun w w' => ?_⟩⟩
    · simp only [F, MvPolynomial.eval_C]
      rw [hε, NestedHilbertSanity.jetMap_one]
      exact one_ne_zero
    · simp only [heval]
      have h := (hΦ ⟨formDirection φ, formDirection_ne_zero hφ⟩).1
      exact h.exists_pluckerCoord_ne_zero
    · rw [hg y φ hφ] at hφ'
      have h := Grassmannian.PairVarietySanity.pluckerCoord_proportional hφ'
        (hΦ ⟨formDirection φ, formDirection_ne_zero hφ⟩).2 v v'
      simp [F, pluckerCoord] at h ⊢
      linear_combination -h
    · rw [hg y φ hφ] at hψ'
      simp only [heval]
      linear_combination -(Grassmannian.PairVarietySanity.pluckerCoord_proportional hψ'
        (hΦ ⟨formDirection φ, formDirection_ne_zero hφ⟩).1 w w')
  have hP : Grassmannian.weightFiltration P (Grassmannian.isZariskiClosedPair_univ 2 1 0) 2 1 = ⊥ :=
    FurtherNotions.DeligneWeightSanity.weightFiltration_projectiveLine.1
  refine eq_bot_iff.2 fun z hz => (Submodule.mem_bot ℚ).2 ?_
  have hle := FurtherNotions.DeligneWeightSanity.map_weightFiltration_le ⟨g, hgc⟩ hreg
    (Grassmannian.isZariskiClosedPair_univ 2 1 0)
    (isZariskiClosedPair_nestedHilbertImage (f := X 0 * X 1) (le_refl (1 + 1))) 2 1
    (Submodule.mem_map_of_mem hz)
  rw [hP, Submodule.mem_bot] at hle
  exact (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).injective
    (hle.trans (map_zero _).symm)

/-- The weight polynomial of `C^{[1 ≤ 2]}` of the node is `1 + t²`. -/
theorem weightPolynomial_node_one_one :
    IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 1 1) = 1 + T 2 := by
  obtain ⟨⟨h⟩, h1, -⟩ := nestedWeightFiltration_node_one_one
  obtain ⟨hfin, hrank⟩ := finrank_cohomology_two_sphere h
  have := finite_truncation (X 0 * X 1) (1 + 1)
  have hp : nestedWeightFiltration (X 0 * X 1) 1 1 =
      fun i => (WeightPolynomialSanity.pure _ i : IncreasingFiltration ℚ _) := by
    funext i
    refine WeightPolynomialSanity.filtration_ext fun k => ?_
    show _ = if i ≤ k then ⊤ else ⊥
    split_ifs with hk
    · exact FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ hk
    · obtain rfl | hi := eq_or_ne i 2
      · exact eq_bot_iff.2 (((nestedWeightFiltration (X 0 * X 1) 1 1 2).monotone
          (by omega : k ≤ 1)).trans h1.le)
      · have := finrank_zero_iff.1 ((hrank i).trans (if_neg (by omega)))
        exact Subsingleton.elim _ _
  rw [hp, WeightPolynomialSanity.weightPolynomial_pure 3 fun i hi => by
    rw [hrank, if_neg (by omega)]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hrank]
  simp

/-- For the node the coefficient of the series at `q²` above the lowest is
`1 + a² t (1 + t²) + a⁴ t⁴` times `a^(μ-1)`: the projective line contributes `t³`, which is seen
neither by the Euler characteristic nor by weight `0`. -/
theorem nestedWeightSeries_node_coeff_two :
    (nestedWeightSeries (X 0 * X 1)).coeff (1 - (milnorNumber (X 0 * X 1) : ℤ) + 2) =
      C (T ((milnorNumber (X 0 * X 1) : ℤ) - 1)) *
        (1 + C (T 2) * (T 1 + T 3) + C (T 4) * T 4) := by
  have hf : MvPowerSeries.constantCoeff (X 0 * X 1 : convergentSeries).1 = 0 :=
    NestedHilbertSanity.node_constantCoeff
  have hsq : (X 0 * X 1 : convergentSeries) ∈ origin * origin :=
    Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))
  have h0 : IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 1 0) = 1 :=
    have := subsingleton_nestedHilbertSpace (f := X 0 * X 1) (l := 1) (m := 0) (by
      rw [HilbertSeriesSanity.nestedPairs_one_zero hf]; exact Set.subsingleton_singleton)
    have := nonempty_nestedHilbertSpace (f := X 0 * X 1) (l := 1) (m := 0)
      (p := (maximalIdeal _, maximalIdeal _))
      (by rw [HilbertSeriesSanity.nestedPairs_one_zero hf]; rfl)
    weightPolynomial_of_subsingleton _ _ fun k => nestedWeightFiltration_zero _ 1 0 k
  have h2 : IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 1 2) = 1 :=
    have := nestedHilbertSpace_one_two_subsingleton hsq
    have := nonempty_nestedHilbertSpace_one_two hsq
    weightPolynomial_of_subsingleton _ _ fun k => nestedWeightFiltration_zero _ 1 2 k
  rw [nestedWeightSeries, HahnSeries.coeff_single_mul, add_sub_cancel_left,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, nestedWeightSum_coeff, if_pos (by simp),
    show 2 / 2 = 1 from rfl,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 3) fun m hm => ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0,
      weightPolynomial_node_one_one, h2]
    congr 1
    have hT : AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ)) (T 2) =
        (T 2 : LaurentPolynomial (LaurentPolynomial ℤ)) := by
      simp only [LaurentPolynomial.T]
      rw [AddMonoidAlgebra.mapRingHom_single, map_one]
    simp only [map_one, map_add, hT]
    norm_num
    rw [show (3 : ℤ) = 1 + 2 from rfl, LaurentPolynomial.T_add]
    ring
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    have := isEmpty_nestedHilbertSpace_one hsq hlt
    exact hm (by simp [weightPolynomial_of_isEmpty])

end Node

section TwoPoints

/-! ### Two isolated points -/

open Module

/-- `C^{[2 ≤ 4]}` of the node is two points, so that its weight polynomial is `2`. -/
theorem weightPolynomial_node_two_two :
    Nat.card (nestedHilbertSpace (X 0 * X 1) 2 2) = 2 ∧
      IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 2 2) = 2 := by
  have hcard := FurtherTheory.TwoPoints.card_node
  have := FurtherTheory.TwoPoints.discreteTopology_node
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne two_ne_zero)
  have := Fintype.ofFinite (nestedHilbertSpace (X 0 * X 1) 2 2)
  let E := singularCohomologyZeroEquivFun ℚ (nestedHilbertSpace (X 0 * X 1) 2 2) ℚ
    eq_of_joined_of_totallyDisconnectedSpace
  have hn : ∀ i ≠ 0, Subsingleton
      (singularCohomologyB ℚ (nestedHilbertSpace (X 0 * X 1) 2 2) ℚ i) := fun i hi =>
    subsingleton_singularCohomology_of_totallyDisconnectedSpace ℚ _ ℚ hi
  have hfin : ∀ i, FiniteDimensional ℚ
      (singularCohomologyB ℚ (nestedHilbertSpace (X 0 * X 1) 2 2) ℚ i) := fun i => by
    obtain rfl | hi := eq_or_ne i 0
    · exact E.symm.finiteDimensional
    · have := hn i hi
      infer_instance
  have hp : nestedWeightFiltration (X 0 * X 1) 2 2 =
      fun i => (WeightPolynomialSanity.pure _ i : IncreasingFiltration ℚ _) := by
    funext i
    refine WeightPolynomialSanity.filtration_ext fun k => ?_
    obtain rfl | hi := eq_or_ne i 0
    · show _ = if 0 ≤ k then ⊤ else ⊥
      rw [nestedWeightFiltration_zero, if_pos (Nat.zero_le k)]
    · have := hn i hi
      exact Subsingleton.elim _ _
  refine ⟨hcard, ?_⟩
  rw [hp, WeightPolynomialSanity.weightPolynomial_pure 1 fun i hi =>
    have := hn i (by omega)
    finrank_zero_of_subsingleton, Finset.sum_range_one, E.finrank_eq, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, hcard]
  simp

end TwoPoints

section ThreePoints

/-! ### Two projective lines that meet in a point -/

open Module

attribute [local instance] Grassmannian.classicalTopology

/-- `C^{[3]}` of the node is two projective lines meeting in a point.  Its `H⁰` is a line, its
`H²` a plane, and there is no other cohomology. -/
theorem cohomology_node_three :
    (∃ (S T : Set (nestedHilbertSpace (X 0 * X 1) 3 0)) (p : nestedHilbertSpace (X 0 * X 1) 3 0),
      IsClosed S ∧ IsClosed T ∧ S ∪ T = Set.univ ∧ S ∩ T = {p} ∧
        Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        Nonempty (T ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ i, FiniteDimensional ℚ (singularCohomologyB ℚ (nestedHilbertSpace (X 0 * X 1) 3 0) ℚ i) ∧
      finrank ℚ (singularCohomologyB ℚ (nestedHilbertSpace (X 0 * X 1) 3 0) ℚ i) =
        if i = 0 then 1 else if i = 2 then 2 else 0 := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  obtain ⟨S, T, p, eS, eT, hS, hT, hST, hI, hS0, hT0, hgS, hgT⟩ :=
    FurtherTheory.NodeThree.exists_two_lines
  let sph : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  have hbij := FurtherTheory.TwoSpheres.bijective_restrict hS hT hST hI eS eT hS0 hT0
  obtain ⟨hfS, hrS⟩ := finrank_cohomology_two_sphere (eS.trans sph)
  obtain ⟨hfT, hrT⟩ := finrank_cohomology_two_sphere (eT.trans sph)
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hpc : ∀ {C : Set (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0))},
      (C ≃ₜ OnePoint ℂ) → IsPathConnected C := fun {C} e => by
    convert isPathConnected_range (continuous_subtype_val.comp (e.trans sph).symm.continuous)
    rw [(e.trans sph).symm.surjective.range_comp, Subtype.range_coe]
  have hpS := hpc eS
  have hpT := hpc eT
  have : PathConnectedSpace (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) :=
    pathConnectedSpace_iff_univ.2 (hST ▸ hpS.union hpT ⟨p, hI.ge rfl⟩)
  refine ⟨⟨S, T, p, hS, hT, hST, hI, ⟨eS.trans sph⟩, ⟨eT.trans sph⟩⟩, fun i => ?_⟩
  rcases i with _ | k
  · let e0 := singularCohomologyZeroEquivOfPathConnected ℚ
      (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) ℚ
    exact ⟨e0.symm.finiteDimensional, e0.finrank_eq.trans ((finrank_self ℚ).trans (by simp))⟩
  · have := hfS (k + 1)
    have := hfT (k + 1)
    let e1 := LinearEquiv.ofBijective _ (hbij k)
    refine ⟨e1.symm.finiteDimensional, e1.finrank_eq.trans ?_⟩
    rw [finrank_prod, hrS, hrT]
    simp only [Nat.add_one_ne_zero, false_or, if_false]
    split_ifs <;> rfl

/-- `C^{[3]}` of the node is singular where the lines meet: no neighbourhood of that point stays
connected when the point is removed, as a small ball in a manifold of dimension two or more
does. -/
theorem not_isPreconnected_punctured_node_three :
    ∃ p : nestedHilbertSpace (X 0 * X 1) 3 0, ∀ U, IsOpen U → p ∈ U →
      ¬ IsPreconnected (U \ {p}) := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  obtain ⟨S, T, p, eS, eT, hS, hT, hST, hI, hS0, hT0, -, -⟩ :=
    FurtherTheory.NodeThree.exists_two_lines
  refine ⟨p, fun U hU hp hc => ?_⟩
  have near : ∀ {C : Set (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0))} (e : C ≃ₜ OnePoint ℂ)
      (h : p ∈ C), e ⟨p, h⟩ = ((0 : ℂ) : OnePoint ℂ) → ∃ y ∈ U, y ∈ C ∧ y ≠ p := by
    intro C e h h0
    let g : ℂ → nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0) := fun z => (e.symm z).1
    have hg : g 0 = p := congrArg Subtype.val (e.symm_apply_eq.2 h0.symm)
    have hgc : Continuous g :=
      continuous_subtype_val.comp (e.symm.continuous.comp OnePoint.continuous_coe)
    have hmem : g ⁻¹' U ∈ nhdsWithin (0 : ℂ) {0}ᶜ :=
      nhdsWithin_le_nhds ((hU.preimage hgc).mem_nhds (show g 0 ∈ U from hg ▸ hp))
    obtain ⟨z, hzU, hz⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
    refine ⟨g z, hzU, (e.symm z).2, fun he => hz ?_⟩
    exact OnePoint.coe_injective (e.symm.injective (Subtype.ext (he.trans hg.symm)))
  obtain ⟨y, hyU, hyS, hy⟩ := near eS (hI.ge rfl).1 (hS0 _)
  obtain ⟨z, hzU, hzT, hz⟩ := near eT (hI.ge rfl).2 (hT0 _)
  obtain ⟨x, hx, hxT, hxS⟩ := hc Tᶜ Sᶜ hT.isOpen_compl hS.isOpen_compl
    (fun x hx => or_iff_not_imp_left.2 fun h hS' => hx.2 (hI.le ⟨hS', not_not.1 h⟩))
    ⟨y, ⟨hyU, hy⟩, fun h => hy (hI.le ⟨hyS, h⟩)⟩
    ⟨z, ⟨hzU, hz⟩, fun h => hz (hI.le ⟨h, hzT⟩)⟩
  exact (hST.ge (Set.mem_univ x)).elim hxS hxT

/-- The plane `H²` is all of weight two, though the scheme is singular where the lines meet. -/
theorem nestedWeightFiltration_node_three :
    nestedWeightFiltration (X 0 * X 1) 3 0 2 1 = ⊥ ∧
      nestedWeightFiltration (X 0 * X 1) 3 0 2 2 = ⊤ := by
  have := finite_truncation (X 0 * X 1) (3 + 0)
  obtain ⟨S, T, p, eS, eT, hS, hT, hST, hI, hS0, hT0, hgS, hgT⟩ :=
    FurtherTheory.NodeThree.exists_two_lines
  have hbij := FurtherTheory.TwoSpheres.bijective_restrict hS hT hST hI eS eT hS0 hT0
  refine ⟨?_, FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ le_rfl⟩
  refine eq_bot_iff.2 fun z hz => (Submodule.mem_bot ℚ).2
    ((hbij 1).injective (Eq.trans ?_ (map_zero _).symm))
  have key : ∀ {C : Set (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0))}
      (e : FurtherTheory.NodeThree.Line ≃ₜ C),
      Grassmannian.IsRegularPairMap
        (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))
        (nestedHilbertImage (X 0 * X 1) 3 0 (3 + 0)) (fun W => (e W).1) →
      singularCohomologyB.map ℚ ℚ 2 (subsetInclusion C) z = 0 := fun {C} e he => by
    have h1 := FurtherNotions.DeligneWeightSanity.map_weightFiltration_le
      ((subsetInclusion C).comp (e : C(_, _))) he (Grassmannian.isZariskiClosedPair_univ 2 1 0)
      (isZariskiClosedPair_nestedHilbertImage le_rfl) 2 1 (Submodule.mem_map_of_mem hz)
    rw [FurtherNotions.DeligneWeightSanity.weightFiltration_projectiveLine.1, Submodule.mem_bot,
      singularCohomologyB.map_comp] at h1
    exact (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).injective
      (h1.trans (map_zero _).symm)
  obtain ⟨e, he⟩ := hgS
  obtain ⟨e', he'⟩ := hgT
  exact Prod.ext (key e he) (key e' he')

/-- The weight polynomial of `C^{[3]}` of the node is `1 + 2 t²`. -/
theorem weightPolynomial_node_three :
    IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 3 0) =
      1 + 2 * T 2 := by
  obtain ⟨-, hr⟩ := cohomology_node_three
  obtain ⟨h1, -⟩ := nestedWeightFiltration_node_three
  have hfin := fun i => (hr i).1
  have hrank := fun i => (hr i).2
  have := finite_truncation (X 0 * X 1) (3 + 0)
  have hp : nestedWeightFiltration (X 0 * X 1) 3 0 =
      fun i => (WeightPolynomialSanity.pure _ i : IncreasingFiltration ℚ _) := by
    funext i
    refine WeightPolynomialSanity.filtration_ext fun k => ?_
    show _ = if i ≤ k then ⊤ else ⊥
    split_ifs with hk
    · exact FurtherNotions.DeligneWeightSanity.weightFiltration_ofPair_of_le _ hk
    · obtain rfl | hi := eq_or_ne i 2
      · exact eq_bot_iff.2 (((nestedWeightFiltration (X 0 * X 1) 3 0 2).monotone
          (by omega : k ≤ 1)).trans h1.le)
      · have := finrank_zero_iff.1
          ((hrank i).trans (by rw [if_neg (by omega), if_neg hi]))
        exact Subsingleton.elim _ _
  rw [hp, WeightPolynomialSanity.weightPolynomial_pure 3 fun i hi => by
    rw [hrank, if_neg (by omega), if_neg (by omega)]]
  simp [Finset.sum_range_succ, hrank, two_mul, two_smul]

/-- Weight polynomials add on the two lines: `𝔴(C^{[3]}) + 𝔴(point) = 2 𝔴(line)`, the point and
the line those of `C^{[1 ≤ 3]}` and `C^{[1 ≤ 2]}`. -/
theorem weightPolynomial_node_three_add :
    IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 3 0) +
        IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 1 2) =
      2 * IncreasingFiltration.weightPolynomial (nestedWeightFiltration (X 0 * X 1) 1 1) := by
  have hsq : (X 0 * X 1 : convergentSeries) ∈ origin * origin :=
    Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))
  have := nestedHilbertSpace_one_two_subsingleton hsq
  have := nonempty_nestedHilbertSpace_one_two hsq
  rw [weightPolynomial_node_three, weightPolynomial_node_one_one,
    weightPolynomial_of_subsingleton _ _ fun k => nestedWeightFiltration_zero _ 1 2 k]
  ring

end ThreePoints

section Functoriality

/-! ### Weights against smooth varieties and regular maps -/

open Module
open Grassmannian (IsZariskiClosedPair IsRegularPairMap SmoothProjectiveVariety SmoothTruncation)

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}

/-- One step below the degree the weight filtration of a projective variety is the common kernel
of the pull-backs to smooth projective varieties. -/
theorem mem_weightFiltration_iff_smooth (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b))
    (hZ : IsZariskiClosedPair Z) (k : ℕ) (c : singularCohomologyB ℚ Z ℚ (k + 1)) :
    c ∈ Grassmannian.weightFiltration Z hZ (k + 1) k ↔
      ∀ (S : SmoothProjectiveVariety) (g : C(S.points, Z)),
        IsRegularPairMap S.points Z g → singularCohomologyB.map ℚ ℚ (k + 1) g c = 0 := by
  constructor
  · intro hc S g hg
    let D : SmoothTruncation Z 1 :=
      { obj := fun _ => S
        face := fun p hp => absurd hp (by omega)
        isRegular_face := fun p hp => absurd hp (by omega)
        continuous_face := fun p hp => absurd hp (by omega)
        face_face := fun p hp => absurd hp (by omega)
        toBase := fun _ => g
        isRegular_toBase := fun _ => hg
        continuous_toBase := fun _ => g.continuous
        toBase_face := fun p hp => absurd hp (by omega) }
    let s : C(S.points, D.Realisation) :=
      ⟨fun x => Quot.mk _ ⟨0, x, stdSimplex.vertex 0⟩,
        continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
    have e : g = D.realisationMap.comp s := rfl
    rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply,
      (FurtherNotions.DeligneWeightSanity.mem_weightFiltration_ofPair_iff hZ).1 hc 1 (by omega) D,
      map_zero]
  · intro h
    refine (FurtherNotions.DeligneWeightSanity.mem_weightFiltration_ofPair_iff hZ).2 fun r hr D => ?_
    rcases r with _ | r
    · exact FurtherNotions.DeligneWeightSanity.eq_zero_of_isEmpty _
    obtain rfl : r = 0 := by omega
    have hp0 : ∀ p : Fin (0 + 1), p = 0 := fun p => Fin.ext (by omega)
    let pr : C(D.Realisation, (D.obj 0).points) :=
      ⟨Quot.lift (fun u => (hp0 u.1 ▸ u.2.1 : (D.obj 0).points))
        (fun u v e => by obtain ⟨p, hp, -⟩ := e; exact absurd hp (by omega)),
        continuous_quot_lift _ (continuous_sigma fun p => by
          obtain rfl : p = 0 := hp0 p
          exact continuous_fst)⟩
    have e : D.realisationMap =
        (⟨D.toBase 0, D.continuous_toBase 0⟩ : C(_, _)).comp pr := by
      ext u : 1
      induction u using Quot.ind with | mk u => ?_
      obtain ⟨p, x, t⟩ := u
      obtain rfl : p = 0 := hp0 p
      rfl
    rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply,
      h (D.obj 0) ⟨D.toBase 0, D.continuous_toBase 0⟩ (D.isRegular_toBase 0), map_zero]

/-- Biregular projective varieties have the same weight filtration. -/
theorem mem_weightFiltration_iff_biregular {V' : Type} [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] {a' b' : ℕ} {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    {Y : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} (hZ : IsZariskiClosedPair Z)
    (hY : IsZariskiClosedPair Y) (e : Z ≃ₜ Y) (he : IsRegularPairMap Z Y e)
    (he' : IsRegularPairMap Y Z e.symm) (i k : ℕ) (c : singularCohomologyB ℚ Y ℚ i) :
    c ∈ Grassmannian.weightFiltration Y hY i k ↔
      singularCohomologyB.map ℚ ℚ i (⟨e, e.continuous⟩ : C(Z, Y)) c ∈
        Grassmannian.weightFiltration Z hZ i k := by
  refine ⟨fun h => FurtherNotions.DeligneWeightSanity.map_weightFiltration_le
    (⟨e, e.continuous⟩ : C(Z, Y)) he hZ hY i k (Submodule.mem_map_of_mem h), fun h => ?_⟩
  have h' := FurtherNotions.DeligneWeightSanity.map_weightFiltration_le
    (⟨e.symm, e.symm.continuous⟩ : C(Y, Z)) he' hY hZ i k (Submodule.mem_map_of_mem h)
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h'
  rwa [show ((⟨e, e.continuous⟩ : C(Z, Y)).comp ⟨e.symm, e.symm.continuous⟩) =
      ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply,
    singularCohomologyB.map_id, LinearMap.id_apply] at h'

/-- **The step below the degree.**  A class of `H^(k+1)` has weight at most `k` exactly when it
vanishes on every smooth projective variety with a regular map to the nested Hilbert scheme; this
is the kernel of the pull-back to a resolution. -/
theorem mem_nestedWeightFiltration_iff_smooth (f : convergentSeries) (l m k : ℕ)
    (c : singularCohomologyB ℚ (nestedHilbertImage f l m (l + m)) ℚ (k + 1)) :
    c ∈ nestedWeightFiltration f l m (k + 1) k ↔
      ∀ (S : SmoothProjectiveVariety) (g : C(S.points, nestedHilbertImage f l m (l + m))),
        IsRegularPairMap S.points _ g → singularCohomologyB.map ℚ ℚ (k + 1) g c = 0 :=
  haveI := finite_truncation f (l + m)
  mem_weightFiltration_iff_smooth _ (isZariskiClosedPair_nestedHilbertImage le_rfl) k c

/-- Weights are natural: a regular map from a projective variety `Z`, singular or not, such as the
triangle of lines whose loop has weight `0`, pulls weight at most `k` back into weight at most
`k`. -/
theorem nestedWeightFiltration_map_le (f : convergentSeries) (l m : ℕ)
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z)
    (g : C(Z, nestedHilbertImage f l m (l + m))) (hg : IsRegularPairMap Z _ g) (i k : ℕ) :
    (nestedWeightFiltration f l m i k).map (singularCohomologyB.map ℚ ℚ i g) ≤
      Grassmannian.weightFiltration Z hZ i k :=
  haveI := finite_truncation f (l + m)
  FurtherNotions.DeligneWeightSanity.map_weightFiltration_le g hg hZ
    (isZariskiClosedPair_nestedHilbertImage le_rfl) i k

/-- The filtration is that of the variety and not of its presentation: it agrees with the weight
filtration of every projective variety biregular to the nested Hilbert scheme, and so would be
impure for one biregular to the triangle. -/
theorem nestedWeightFiltration_biregular (f : convergentSeries) (l m : ℕ)
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z)
    (e : Z ≃ₜ nestedHilbertImage f l m (l + m)) (he : IsRegularPairMap Z _ e)
    (he' : IsRegularPairMap _ Z e.symm) (i k : ℕ)
    (c : singularCohomologyB ℚ (nestedHilbertImage f l m (l + m)) ℚ i) :
    c ∈ nestedWeightFiltration f l m i k ↔
      singularCohomologyB.map ℚ ℚ i (⟨e, e.continuous⟩ : C(Z, _)) c ∈
        Grassmannian.weightFiltration Z hZ i k :=
  haveI := finite_truncation f (l + m)
  mem_weightFiltration_iff_biregular hZ (isZariskiClosedPair_nestedHilbertImage le_rfl) e he he'
    i k c

/-- The filtration does not depend on the exponent: for `N ≥ l + m` it is the weight filtration
of the scheme seen in `R/𝔪^N`, carried by the homeomorphism that keeps each pair of ideals. -/
theorem nestedWeightFiltration_exponent (f : convergentSeries) (l m : ℕ) {N : ℕ}
    (hN : l + m ≤ N) :
    haveI := finite_truncation f N
    ∃ e : nestedHilbertImage f l m N ≃ₜ nestedHilbertImage f l m (l + m),
      (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
        p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
        truncate f N p.2 = W.1.2.toSubmodule →
        truncate f (l + m) p.1 = (e W).1.1.toSubmodule ∧
          truncate f (l + m) p.2 = (e W).1.2.toSubmodule) ∧
      ∀ i k c, c ∈ nestedWeightFiltration f l m i k ↔
        singularCohomologyB.map ℚ ℚ i (⟨e, e.continuous⟩ : C(_, _)) c ∈
          Grassmannian.weightFiltration (nestedHilbertImage f l m N)
            (isZariskiClosedPair_nestedHilbertImage (f := f) hN) i k := by
  have := finite_truncation f N
  obtain ⟨e, he, hr, hr'⟩ := FurtherTheory.WeightExponent.exists_homeomorph_regular (f := f) hN
  exact ⟨e, he,
    nestedWeightFiltration_biregular f l m (isZariskiClosedPair_nestedHilbertImage hN) e hr hr'⟩

/-- The kernel of the pull-backs to smooth varieties can be non-zero in this setting: on a
triangle of projective lines a non-zero class of degree one dies on all of them, so this
description is not that of the filtration by degree. -/
theorem exists_ne_zero_killed_by_smooth :
    ∃ c : singularCohomologyB ℚ Grassmannian.triangle ℚ 1, c ≠ 0 ∧
      ∀ (S : SmoothProjectiveVariety) (g : C(S.points, Grassmannian.triangle)),
        IsRegularPairMap S.points Grassmannian.triangle g →
          singularCohomologyB.map ℚ ℚ 1 g c = 0 :=
  ⟨Grassmannian.WeightFiltrationSanity.loopClass,
    Grassmannian.WeightFiltrationSanity.loopClass_ne_zero,
    (mem_weightFiltration_iff_smooth _ Grassmannian.isZariskiClosedPair_triangle 0 _).1
      FurtherNotions.DeligneWeightSanity.loopClass_mem⟩

end Functoriality

end WeightSeriesSanity
end PlaneCurve
