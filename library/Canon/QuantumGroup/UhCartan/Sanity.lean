/-
Tests for the Cartan elements of the h-adic quantum group attached to combinations of roots.
-/
import Canon.QuantumGroup.UhCartan
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for `H_γ`, `K_γ` and `H^n` in `U_h(𝔤)`

* `K_γ` is the sum of the exponential series of `t h H_γ`, for coefficients in any ring over
  which the ground ring is an algebra; in particular for real coefficients over `ℂ` at
  `t = 1/2`, where it is `exp(h H_γ / 2)`.
* `γ ↦ H_γ` is additive and `γ ↦ K_γ` turns sums into products; on a simple root `K_γ` is the
  generator `K i`, on its integer multiples the powers of `K i`, and on half a simple root a
  square root of `K i`.
* `K_γ E_j = q^(γ, α_j) E_j K_γ` and `K_γ F_j = q^(-(γ, α_j)) F_j K_γ` on the root lattice.
* The monomials `H^n`: the empty one, those with one variable, and products.
* Values in the vector representation of rank one, where the symmetrizer is visible:
  `K_(c α)` acts by `e^{c d t h}` and `e^{-c d t h}`, `K_(n α)` by `q^(n d)` and `q^(-n d)`, and
  `H^n` by `d^n` and `(-d)^n`; the `K_γ` of the root lattice are pairwise distinct.
-/

namespace QuantumGroup

namespace UhCartanSanity

open PowerSeries UhB

section General

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- The Cartan element of a simple root satisfies `[H_(α_i), E_j] = (α_i, α_j) E_j`, where
`(α_i, α_j) = d_i a_ij` is the pairing of the Cartan datum. -/
theorem simpleRootH_mul_E_sub (i j : I) :
    simpleRootH k C t i * E k C t j - E k C t j * simpleRootH k C t i =
      C.pairing i j • E k C t j := by
  rw [simpleRootH, smul_mul_assoc, mul_smul_comm, ← smul_sub, H_mul_E_sub, ← natCast_zsmul,
    smul_smul]
  rfl

/-- The Cartan element of a simple root satisfies `[H_(α_i), F_j] = -(α_i, α_j) F_j`. -/
theorem simpleRootH_mul_F_sub (i j : I) :
    simpleRootH k C t i * F k C t j - F k C t j * simpleRootH k C t i =
      (-C.pairing i j) • F k C t j := by
  rw [simpleRootH, smul_mul_assoc, mul_smul_comm, ← smul_sub, H_mul_F_sub, ← natCast_zsmul,
    smul_neg, smul_smul, neg_smul]
  rfl

/-- The class of a constant series with a scalar coefficient is that scalar. -/
theorem mk_C_algebraMap (c : k) :
    mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
      algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
  change _ = mk k C t (preScalar k (PowerSeries.C c))
  rw [preScalar, PowerSeries.map_C]

/-- The class of the series obtained by substituting an element `a` of the free algebra for
the variable `T` in every coefficient of a series `P` is the value of `P` at the class of `a`:
the sum of the series `∑ Xⁿ • Pₙ(a)` in `U_h(𝔤)`. -/
theorem mk_map_aeval (a : FreeAlgebra k (I ⊕ I ⊕ I)) (P : (Polynomial k)⟦X⟧) :
    mk k C t (PowerSeries.map (Polynomial.aeval a).toRingHom P) =
      cartanEval k (mk k C t (PowerSeries.C a)) P := by
  have key : (mk k C t).comp (PowerSeries.map (Polynomial.aeval a).toRingHom) =
      cartanEval k (mk k C t (PowerSeries.C a)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (Hadic.seriesEval_X _ _)
      fun p => ?_
    · rw [RingHom.comp_apply, map_X, mk_X]
    · rw [cartanEval, Hadic.seriesEval_C]
      have h2 : ((mk k C t).comp (PowerSeries.map (Polynomial.aeval a).toRingHom)).comp
          PowerSeries.C = polyHom k (mk k C t (PowerSeries.C a)) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simp only [RingHom.comp_apply, PowerSeries.map_C, polyHom_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
          exact mk_C_algebraMap k C t c
        · simp only [RingHom.comp_apply, PowerSeries.map_C, polyHom_X]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      exact congrArg (fun g : Polynomial k →+* UhB k C t => g p) h2
  exact congrArg (fun g : (Polynomial k)⟦X⟧ →+* UhB k C t => g P) key

section Combination

variable {R : Type*} [CommSemiring R] [Algebra R k]

/-- `K_γ` is the exponential of `t h H_γ`: the value at `H_γ` of the exponential series in
`X T t`, that is, the sum in `U_h(𝔤)` of the series `∑ (t h H_γ)ⁿ / n!`. -/
theorem rootK_val (γ : I →₀ R) : (rootK k C t γ : UhB k C t) =
    cartanEval k (rootH k C t γ) ((exp (Polynomial k)).subst (cartanArg k t)) :=
  mk_map_aeval k C t _ _

/-- The inverse of `K_γ` is the exponential of `-t h H_γ`. -/
theorem rootK_inv_val (γ : I →₀ R) : (((rootK k C t γ)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
    cartanEval k (rootH k C t γ) ((exp (Polynomial k)).subst (-cartanArg k t)) :=
  mk_map_aeval k C t _ _

/-- `H_γ = ∑ i, γ i • H_(α_i)`, the coefficients acting as constant power series. -/
theorem rootH_eq_sum (γ : I →₀ R) :
    rootH k C t γ =
      γ.sum fun i c => (PowerSeries.C (algebraMap R k c) : k⟦X⟧) • simpleRootH k C t i := by
  unfold rootH preRootH Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mk k C t (PowerSeries.C
      ((algebraMap R k (γ i) * (C.d i : k)) • FreeAlgebra.ι k (Sum3.in₂ i))) =
    (PowerSeries.C (algebraMap R k (γ i)) : k⟦X⟧) • simpleRootH k C t i
  rw [Algebra.smul_def, map_mul, map_mul, mk_C_algebraMap, ← Algebra.smul_def, map_mul,
    map_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
  rfl

/-- `H_0 = 0`. -/
theorem rootH_zero : rootH k C t (0 : I →₀ R) = 0 := by
  simp [rootH, preRootH]

/-- `H_(γ + δ) = H_γ + H_δ`. -/
theorem rootH_add (γ δ : I →₀ R) : rootH k C t (γ + δ) = rootH k C t γ + rootH k C t δ := by
  unfold rootH preRootH
  rw [Finsupp.sum_add_index', map_add, map_add]
  · intro i
    simp
  · intro i m n
    rw [map_add, add_mul, add_smul]

/-- The elements `H_γ` commute with the generators `H j`. -/
theorem rootH_commute_H (γ : I →₀ R) (j : I) : Commute (rootH k C t γ) (H k C t j) := by
  rw [rootH_eq_sum]
  unfold Finsupp.sum simpleRootH
  exact Commute.sum_left _ _ _ fun i _ =>
    Commute.smul_left (Commute.smul_left (H_mul_H k C t i j) _) _

/-- The elements `H_γ` commute with each other, whatever their rings of coefficients. -/
theorem rootH_commute {R' : Type*} [CommSemiring R'] [Algebra R' k] (γ : I →₀ R)
    (δ : I →₀ R') : Commute (rootH k C t γ) (rootH k C t δ) := by
  conv_rhs => rw [rootH_eq_sum]
  unfold Finsupp.sum simpleRootH
  refine Commute.sum_right _ _ _ fun i _ => ?_
  exact Commute.smul_right (Commute.smul_right (rootH_commute_H k C t γ i) _) _

/-- `K_0 = 1`. -/
theorem rootK_zero : rootK k C t (0 : I →₀ R) = 1 := by
  ext
  rw [rootK_val, rootH_zero, cartanEval_zero_exp, Units.val_one]

/-- `K_(γ + δ) = K_γ K_δ`. -/
theorem rootK_add (γ δ : I →₀ R) : rootK k C t (γ + δ) = rootK k C t γ * rootK k C t δ := by
  ext
  rw [Units.val_mul, rootK_val, rootK_val, rootK_val, rootH_add,
    cartanEval_add_exp t (rootH_commute k C t γ δ)]

/-- The elements `K_γ` commute with each other. -/
theorem rootK_commute (γ δ : I →₀ R) : Commute (rootK k C t γ) (rootK k C t δ) := by
  unfold Commute SemiconjBy
  rw [← rootK_add, ← rootK_add, add_comm]

/-- `H_γ` at a simple root is `H_(α_i) = d_i • H i`. -/
theorem rootH_single_one (i : I) :
    rootH k C t (Finsupp.single i (1 : R)) = simpleRootH k C t i := by
  rw [rootH_eq_sum, Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_smul]), map_one,
    map_one, one_smul]

/-- `K_γ` at a simple root is the generator `K_i = e^{d_i t h H_i}` of `UhB`. -/
theorem rootK_single (i : I) : rootK k C t (Finsupp.single i (1 : R)) = K k C t i := by
  ext
  rw [rootK_val, rootH_single_one, simpleRootH, cartanEval_nsmul_exp, K_eq_cartanEval]

end Combination

section Ring

variable {R : Type*} [CommRing R] [Algebra R k]

/-- `H_(-γ) = -H_γ`. -/
theorem rootH_neg (γ : I →₀ R) : rootH k C t (-γ) = -rootH k C t γ := by
  have h := rootH_add k C t γ (-γ)
  rw [add_neg_cancel, rootH_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `K_(-γ) = K_γ⁻¹`. -/
theorem rootK_neg (γ : I →₀ R) : rootK k C t (-γ) = (rootK k C t γ)⁻¹ := by
  have h := rootK_add k C t γ (-γ)
  rw [add_neg_cancel, rootK_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end Ring

/-- On the root lattice, `H_γ = ∑ i, γ i • H_(α_i)` with integer multiples. -/
theorem rootH_int (γ : I →₀ ℤ) :
    rootH k C t γ = γ.sum fun i n => n • simpleRootH k C t i := by
  rw [rootH_eq_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [eq_intCast, map_intCast, Int.cast_smul_eq_zsmul]

/-- `H_γ` on a multiple of a simple root: `H_(n α_i) = (n d_i) • H i`. -/
theorem rootH_single (i : I) (n : ℤ) :
    rootH k C t (Finsupp.single i n) = (n * (C.d i : ℤ)) • H k C t i := by
  rw [rootH_int, Finsupp.sum_single_index (by rw [zero_smul]), simpleRootH, ← natCast_zsmul,
    smul_smul]

/-- `[H_γ, E_j] = (γ, α_j) E_j`, with `(γ, α_j) = ∑ i, γ i * (α_i, α_j)`. -/
theorem rootH_mul_E_sub (γ : I →₀ ℤ) (j : I) :
    rootH k C t γ * E k C t j - E k C t j * rootH k C t γ =
      (γ.sum fun i n => n * C.pairing i j) • E k C t j := by
  rw [rootH_int]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, simpleRootH_mul_E_sub, smul_smul]

/-- `[H_γ, F_j] = -(γ, α_j) F_j`. -/
theorem rootH_mul_F_sub (γ : I →₀ ℤ) (j : I) :
    rootH k C t γ * F k C t j - F k C t j * rootH k C t γ =
      (-(γ.sum fun i n => n * C.pairing i j)) • F k C t j := by
  rw [rootH_int]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, neg_smul, Finset.sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, simpleRootH_mul_F_sub, smul_smul, mul_neg,
    neg_smul]

/-- `K_γ` on a multiple of a simple root is a power of the generator `K_i`. -/
theorem rootK_single_zsmul (i : I) (n : ℤ) :
    rootK k C t (Finsupp.single i n) = K k C t i ^ n := by
  let φ : Multiplicative (I →₀ ℤ) →* (UhB k C t)ˣ :=
    { toFun := fun γ => rootK k C t γ.toAdd
      map_one' := rootK_zero k C t
      map_mul' := fun γ δ => rootK_add k C t _ _ }
  have h := map_zpow φ (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) n
  have e : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, ← rootK_single k C t (R := ℤ) i]
  exact h

/-- `K_γ E_j = q^(γ, α_j) E_j K_γ`, with `(γ, α_j) = ∑ i, γ i * (α_i, α_j)`. -/
theorem rootK_mul_E (γ : I →₀ ℤ) (j : I) :
    (rootK k C t γ : UhB k C t) * E k C t j =
      ((q k t ^ (γ.sum fun i n => n * C.pairing i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * rootK k C t γ) := by
  rw [rootK_val, q_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul t (rootH_mul_E_sub k C t γ j)

/-- `K_γ F_j = q^(-(γ, α_j)) F_j K_γ`. -/
theorem rootK_mul_F (γ : I →₀ ℤ) (j : I) :
    (rootK k C t γ : UhB k C t) * F k C t j =
      ((q k t ^ (-(γ.sum fun i n => n * C.pairing i j)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (F k C t j * rootK k C t γ) := by
  rw [rootK_val, q_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul t (rootH_mul_F_sub k C t γ j)

/-- The monomial `H^0` is `1`. -/
theorem cartanMonomial_zero : cartanMonomial k C t 0 = 1 := by
  simp [cartanMonomial]

/-- The monomial with one variable: `H^(n e_i) = (d_i • H i) ^ n`. -/
theorem cartanMonomial_single (i : I) (n : ℕ) :
    cartanMonomial k C t (Finsupp.single i n) = (C.d i • H k C t i) ^ n := by
  classical
  by_cases hn : n = 0
  · simp [hn, cartanMonomial]
  · unfold cartanMonomial
    simp [Finsupp.support_single i hn, simpleRootH]

/-- The monomial of one simple root is the source's Cartan element of that root: it satisfies
`[H^(e_i), E_j] = (α_i, α_j) E_j` with the pairing `(α_i, α_j) = d_i a_ij` of the Cartan datum,
not with the Cartan integer `a_ij`. -/
theorem cartanMonomial_single_one_mul_E_sub (i j : I) :
    cartanMonomial k C t (Finsupp.single i 1) * E k C t j -
        E k C t j * cartanMonomial k C t (Finsupp.single i 1) =
      C.pairing i j • E k C t j := by
  rw [cartanMonomial_single, pow_one]
  exact simpleRootH_mul_E_sub k C t i j

/-- The monomial of one simple root satisfies `[H^(e_i), F_j] = -(α_i, α_j) F_j`. -/
theorem cartanMonomial_single_one_mul_F_sub (i j : I) :
    cartanMonomial k C t (Finsupp.single i 1) * F k C t j -
        F k C t j * cartanMonomial k C t (Finsupp.single i 1) =
      (-C.pairing i j) • F k C t j := by
  rw [cartanMonomial_single, pow_one]
  exact simpleRootH_mul_F_sub k C t i j

/-- The product of the powers `H_(α_j) ^ p j` over any finite set that contains the support of
`p` is the monomial `H^p`. -/
theorem noncommProd_eq_cartanMonomial [DecidableEq I] (p : I →₀ ℕ) (s : Finset I)
    (hs : p.support ⊆ s)
    (hc : (s : Set I).Pairwise (Function.onFun Commute fun j => simpleRootH k C t j ^ p j)) :
    s.noncommProd (fun j => simpleRootH k C t j ^ p j) hc = cartanMonomial k C t p := by
  have hu : p.support ∪ s \ p.support = s := Finset.union_sdiff_of_subset hs
  have hc' : ((p.support ∪ s \ p.support : Finset I) : Set I).Pairwise
      (Function.onFun Commute fun j => simpleRootH k C t j ^ p j) :=
    fun i _ j _ _ => (simpleRootH_commute k C t i j).pow_pow _ _
  have h1 : s.noncommProd (fun j => simpleRootH k C t j ^ p j) hc =
      (p.support ∪ s \ p.support).noncommProd (fun j => simpleRootH k C t j ^ p j) hc' :=
    Finset.noncommProd_congr hu.symm (fun _ _ => rfl) _
  have h2 := Finset.noncommProd_union_of_disjoint
    (Finset.disjoint_sdiff (s := p.support) (t := s))
    (fun j => simpleRootH k C t j ^ p j) hc'
  have h3 := Finset.noncommProd_eq_pow_card (s \ p.support)
    (fun j => simpleRootH k C t j ^ p j)
    (hc'.mono (Finset.coe_subset.2 Finset.subset_union_right)) (1 : UhB k C t)
    (fun j hj => by
      rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hj).2, pow_zero])
  rw [h1, h2, h3, one_pow, mul_one]
  rfl

/-- The monomials multiply by adding exponents: `H^(m + n) = H^m H^n`. -/
theorem cartanMonomial_add (m n : I →₀ ℕ) :
    cartanMonomial k C t (m + n) = cartanMonomial k C t m * cartanMonomial k C t n := by
  classical
  have hc : ∀ p : I →₀ ℕ, ((m.support ∪ n.support : Finset I) : Set I).Pairwise
      (Function.onFun Commute fun j => simpleRootH k C t j ^ p j) :=
    fun p i _ j _ _ => (simpleRootH_commute k C t i j).pow_pow _ _
  have h := Finset.noncommProd_mul_distrib (s := m.support ∪ n.support)
    (fun j => simpleRootH k C t j ^ m j) (fun j => simpleRootH k C t j ^ n j) (hc m) (hc n)
    (fun i _ j _ _ => (simpleRootH_commute k C t i j).pow_pow _ _)
  rw [noncommProd_eq_cartanMonomial k C t m _ Finset.subset_union_left,
    noncommProd_eq_cartanMonomial k C t n _ Finset.subset_union_right] at h
  rw [← h, ← noncommProd_eq_cartanMonomial k C t (m + n) _ Finsupp.support_add (hc (m + n))]
  refine Finset.noncommProd_congr rfl (fun j _ => ?_) _
  rw [Pi.mul_apply, Finsupp.add_apply, pow_add]

/-- The monomials `H^n` commute with each other. -/
theorem cartanMonomial_commute (m n : I →₀ ℕ) :
    Commute (cartanMonomial k C t m) (cartanMonomial k C t n) := by
  unfold Commute SemiconjBy
  rw [← cartanMonomial_add, ← cartanMonomial_add, add_comm]

end General

section Real

variable {I : Type*} (C : CartanDatum I)

/-- The source's setting: over `ℂ⟦h⟧` at `t = 1/2`, for real coefficients, `K_γ` is the
exponential `exp(h H_γ / 2)`. -/
theorem rootK_real_val (γ : I →₀ ℝ) :
    (rootK ℂ C (PowerSeries.C (1 / 2)) γ : UhB ℂ C (PowerSeries.C (1 / 2))) =
      cartanEval ℂ (rootH ℂ C (PowerSeries.C (1 / 2)) γ)
        ((exp (Polynomial ℂ)).subst (cartanArg ℂ (PowerSeries.C (1 / 2)))) :=
  rootK_val ℂ C _ γ

/-- With real coefficients, `K` at half a simple root is a square root of the generator
`K i`. -/
theorem rootK_real_half_sq (t : PowerSeries ℂ) (i : I) :
    rootK ℂ C t (Finsupp.single i (1 / 2 : ℝ)) ^ 2 = K ℂ C t i := by
  rw [pow_two, ← rootK_add, ← Finsupp.single_add, ← rootK_single ℂ C t (R := ℝ) i]
  norm_num

end Real

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Subsingleton I]
  (C : CartanDatum I) (t : PowerSeries k)

/-- In the vector representation of rank one, `K_(c α)` is the diagonal matrix with entries
`e^{c d t h}` and `e^{-c d t h}`, where `d` is the symmetrizer, for a coefficient `c` in any
ring over which `k` is an algebra. -/
theorem rankOneRep_rootK_single {R : Type*} [CommSemiring R] [Algebra R k] (i : I) (c : R) :
    rankOneRep k C t (rootK k C t (Finsupp.single i c)) =
      Matrix.diagonal ![(exp k).subst (PowerSeries.C (algebraMap R k c * C.d i) * (X * t)),
        (exp k).subst (PowerSeries.C (-(algebraMap R k c * C.d i)) * (X * t))] := by
  have e : rankOneRep k C t (rootH k C t (Finsupp.single i c)) =
      Matrix.diagonal fun a =>
        (PowerSeries.C (![algebraMap R k c * C.d i, -(algebraMap R k c * C.d i)] a) : k⟦X⟧) := by
    rw [rootH_eq_sum, Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_smul]),
      simpleRootH, map_smul, map_nsmul, rankOneRep_H]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply, mul_comm]
  rw [rootK_val, map_cartanEval, e, cartanEval_diagonal]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [map_eval_exp_subst_cartanArg]

/-- In the vector representation of rank one, `K_(n α)` is the diagonal matrix with entries
`q^(n d)` and `q^(-n d)`, where `d` is the symmetrizer. -/
theorem rankOneRep_rootK (i : I) (n : ℤ) :
    rankOneRep k C t (rootK k C t (Finsupp.single i n)) =
      Matrix.diagonal ![((q k t ^ (n * (C.d i : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧),
        ((q k t ^ (-(n * (C.d i : ℤ))) : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  rw [rootK_val, rootH_single, rankOneRep_exp_smul_H, q_zpow_val, q_zpow_val, Int.cast_neg]

/-- In the vector representation of rank one, `H^n` with one variable is the diagonal matrix
with entries `d^n` and `(-d)^n`, where `d` is the symmetrizer. -/
theorem rankOneRep_cartanMonomial (i : I) (n : ℕ) :
    rankOneRep k C t (cartanMonomial k C t (Finsupp.single i n)) =
      Matrix.diagonal ![(C.d i : k⟦X⟧) ^ n, (-(C.d i : k⟦X⟧)) ^ n] := by
  have e : (C.d i • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) =
      Matrix.diagonal ![(C.d i : k⟦X⟧), -(C.d i : k⟦X⟧)] := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  rw [cartanMonomial_single, map_pow, map_nsmul, rankOneRep_H, e, Matrix.diagonal_pow]
  congr 1
  ext a : 1
  fin_cases a <;> simp

end RankOne

section Values

/-- Over `ℚ` at `q = e^h`, in rank one with any symmetrizer, the elements `K_γ` are pairwise
distinct. -/
theorem rootK_rankOne_injective (d : ℕ) :
    Function.Injective fun γ : Unit →₀ ℤ =>
      rootK ℚ (CartanDatum.rankOne (d + 1) d.succ_pos) 1 γ := by
  intro γ δ h
  have hγ := Finsupp.unique_single γ
  have hδ := Finsupp.unique_single δ
  have h1 := congrArg (fun u : (UhB ℚ (CartanDatum.rankOne (d + 1) d.succ_pos) 1)ˣ =>
    coeff 1 (rankOneRep ℚ (CartanDatum.rankOne (d + 1) d.succ_pos) 1 (u : UhB ℚ (CartanDatum.rankOne (d + 1) d.succ_pos) 1) 0 0)) h
  rw [hγ, hδ, rankOneRep_rootK, rankOneRep_rootK] at h1
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, coeff_one_q_zpow, map_one,
    mul_one] at h1
  have h2 : (γ default : ℚ) * ((d : ℚ) + 1) = (δ default : ℚ) * ((d : ℚ) + 1) := by
    simpa [CartanDatum.rankOne] using h1
  have h3 : (γ default : ℚ) = δ default :=
    mul_right_cancel₀ (by positivity : ((d : ℚ) + 1) ≠ 0) h2
  rw [hγ, hδ, Int.cast_injective h3]

/-- In rank one with symmetrizer `2`, the Cartan element `H_α` of the simple root is not the
generator `H`: it is twice the generator. -/
theorem cartanMonomial_rankOne_ne :
    cartanMonomial ℚ (CartanDatum.rankOne 2 two_pos) 1 (Finsupp.single () 1) ≠
      H ℚ (CartanDatum.rankOne 2 two_pos) 1 () := by
  intro h
  have h1 := congrArg (fun u : UhB ℚ (CartanDatum.rankOne 2 two_pos) 1 =>
    constantCoeff (rankOneRep ℚ (CartanDatum.rankOne 2 two_pos) 1 u 0 0)) h
  rw [rankOneRep_cartanMonomial, rankOneRep_H] at h1
  simp [CartanDatum.rankOne] at h1
  rw [map_ofNat] at h1
  norm_num at h1

end Values

end UhCartanSanity

end QuantumGroup
