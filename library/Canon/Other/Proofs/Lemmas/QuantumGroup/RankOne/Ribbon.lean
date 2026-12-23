import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.QuantumGroup.AntipodeBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.MinusOneBraided
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.QuantumGroup.PivotalElement

/-!
# The ribbon structure of the R-matrix of rank one

A braiding of tilting modules of quantum `sl₂` by the R-matrix makes them a ribbon category, with
the balancing of the pivotal element `K` as twist: it is the action of the inverse ribbon element.
Compatibility with duals is an identity on vectors of weight `≥ 0`, and these generate every
finite-dimensional module of type 1.

## Main definitions and results

* `Canon.LusztigSpecialisation.rMatrixRibbonOf`: the ribbon structure of an R-matrix braiding.
* `Canon.LusztigSpecialisation.isInverseRibbonAction_rMatrixRibbonOf`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Finsupp
open scoped TensorProduct

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace lusztigForm

/-- The antipode of `E_i^(n)` in the integral form. -/
lemma antipode_dividedE (i : I) (n : ℕ) :
    HopfAlgebra.antipode (LaurentPolynomial ℚ) (dividedE D i n) =
      ((-1) ^ n * LaurentPolynomial.T ((D.d i : ℤ) * -((n : ℤ) * ((n : ℤ) - 1))) :
        LaurentPolynomial ℚ) • (dividedE D i n * K D (single i (-(n : ℤ)))) := by
  refine Subtype.ext ((lusztigForm.coe_antipode _ _).trans
    ((QuantumGroup.antipode_dividedE n).trans ?_))
  rw [mul_smul ((-1 : LaurentPolynomial ℚ) ^ n), SetLike.val_smul, SetLike.val_smul, T_smul_coe,
    QuantumGroup.laurent_smul_def, map_pow, map_neg, map_one, smul_smul]
  simp [K, dividedE, CartanDatum.rootLattice]
  rfl

/-- The antipode of `F_i^(n)` in the integral form. -/
lemma antipode_dividedF (i : I) (n : ℕ) :
    HopfAlgebra.antipode (LaurentPolynomial ℚ) (dividedF D i n) =
      ((-1) ^ n * LaurentPolynomial.T ((D.d i : ℤ) * ((n : ℤ) * ((n : ℤ) - 1))) :
        LaurentPolynomial ℚ) • (K D (single i (n : ℤ)) * dividedF D i n) := by
  refine Subtype.ext ((lusztigForm.coe_antipode _ _).trans
    ((QuantumGroup.antipode_dividedF n).trans ?_))
  rw [mul_smul ((-1 : LaurentPolynomial ℚ) ^ n), SetLike.val_smul, SetLike.val_smul, T_smul_coe,
    QuantumGroup.laurent_smul_def, map_pow, map_neg, map_one, smul_smul]
  simp [K, dividedF, CartanDatum.rootLattice]
  rfl

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm (dividedE dividedF)

section Weights

variable [Subsingleton I] {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] {μ : I → ℤ} {x : M}

omit [Subsingleton I] in
/-- The antipode of `E_i^(n)` on a weight vector. -/
lemma antipode_dividedE_smul_of_mem (hx : x ∈ weightSpace D ζ M μ) (i : I) (n : ℕ) :
    HopfAlgebra.antipode k (ofForm D ζ (dividedE D i n)) • x =
      ((-1) ^ n * (((ζ ^ D.d i) ^ (-((n : ℤ) * ((n : ℤ) - 1)) - n * μ i) : kˣ) : k)) •
        (ofForm D ζ (dividedE D i n) • x) := by
  rw [antipode_ofForm, lusztigForm.antipode_dividedE, ofForm_smul, smul_assoc, map_mul, map_mul,
    mul_smul (ofForm D ζ _), K_single_smul_of_mem hx, smul_comm (ofForm D ζ _) _ x, smul_smul,
    map_pow, map_neg, map_one, evalLaurent_T, zpow_mul, zpow_natCast, mul_assoc, ← Units.val_mul,
    ← zpow_add]
  congr 4
  ring

/-- The antipode of `F_i^(n)` on a weight vector. -/
lemma antipode_dividedF_smul_of_mem (hx : x ∈ weightSpace D ζ M μ) (i : I) (n : ℕ) :
    HopfAlgebra.antipode k (ofForm D ζ (dividedF D i n)) • x =
      ((-1) ^ n * (((ζ ^ D.d i) ^ (n * μ i - (n : ℤ) * ((n : ℤ) + 1)) : kˣ) : k)) •
        (ofForm D ζ (dividedF D i n) • x) := by
  rw [antipode_ofForm, lusztigForm.antipode_dividedF, ofForm_smul, smul_assoc, map_mul, map_mul,
    mul_smul (ofForm D ζ _), K_single_smul_of_mem (dividedF_smul_mem_weightSpace i hx n),
    smul_smul, map_pow, map_neg, map_one, evalLaurent_T, zpow_mul, zpow_natCast, mul_assoc,
    ← Units.val_mul, ← zpow_add]
  congr 4
  ring

variable [FiniteDimensional k M]

/-- High divided powers of `E` kill a weight vector. -/
lemma exists_forall_dividedE_smul_eq_zero (hx : x ∈ weightSpace D ζ M μ) (i : I) :
    ∃ B, ∀ r, B ≤ r → ofForm D ζ (dividedE D i r) • x = 0 := by
  have hfin : {r : ℕ | ofForm D ζ (dividedE D i r) • x ≠ 0}.Finite := by
    refine ((finite_weights (D := D) (ζ := ζ) (V := M)).preimage
      (f := fun r : ℕ => fun j : I => μ j + 2 * (r : ℤ)) ?_).subset fun r hr h => hr ?_
    · intro a _ b _ h
      have := congrFun h i
      simp at this
      omega
    · have := dividedE_smul_mem_weightSpace i hx r
      rwa [h, Submodule.mem_bot] at this
  obtain ⟨B, hB⟩ := hfin.bddAbove
  exact ⟨B + 1, fun r hr => by_contra fun h => absurd (hB h) (by omega)⟩

/-- A submodule of a finite-dimensional module of type 1 that contains the vectors of weight
`≥ 0` is the whole module. -/
lemma eq_top_of_nonneg_weights (hM : IsTypeOne D ζ M) (i : I)
    (A : Submodule (LusztigSpecialisation D ζ) M)
    (h : ∀ μ, 0 ≤ μ i → ∀ x ∈ weightSpace D ζ M μ, x ∈ A) : A = ⊤ := by
  have : FiniteDimensional k (M ⧸ A) :=
    Module.Finite.of_surjective (A.mkQ.restrictScalars k) A.mkQ_surjective
  have key : ∀ n : ℕ, ∀ a : ℤ, (-a).toNat = n →
      ∀ w ∈ weightSpace D ζ (M ⧸ A) fun _ : I => a, w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha w hw
      rcases lt_or_ge a 0 with hneg | hpos
      · refine eq_zero_of_neg (i := i) hw (fun r hr => ?_) hneg
        exact ih _ (by omega) (a + 2 * r) rfl _ (dividedE_smul_mem_weightSpace i hw r)
      · obtain ⟨x, hx, rfl⟩ := hM.exists_preimage A.mkQ A.mkQ_surjective hw
        exact (Submodule.Quotient.mk_eq_zero A).2 (h _ hpos x hx)
  refine eq_top_iff.2 fun x hx' => ?_
  clear hx'
  have hx : x ∈ ⨆ μ, weightSpace D ζ M μ := by
    rw [show ⨆ μ, weightSpace D ζ M μ = ⊤ from hM]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem μ x hx =>
    have hμ : μ = fun _ => μ i := funext fun j => congrArg μ (Subsingleton.elim j i)
    refine (Submodule.Quotient.mk_eq_zero A).1
      (key _ (μ i) rfl _ (map_mem_weightSpace A.mkQ ?_))
    rwa [← hμ]
  | zero => exact A.zero_mem
  | add a b _ _ ha hb => exact A.add_mem ha hb

end Weights

section RankOne

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

private lemma d_eq_one : (typeA 1).d (0 : Fin 1) = 1 := rfl

omit [CharZero k] in
private lemma coe_zpow (hs : s ^ 2 = ζ) (n : ℤ) : ((ζ ^ n : kˣ) : k) = unitZpow s (2 * n) := by
  rw [unitZpow, ← hs, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

/-- `K_2ρ` acts on the weight `a` as `q^a`. -/
lemma pivotalElement_smul_of_mem {M : Type*} [AddCommGroup M] [Module k M]
    [Module (LusztigSpecialisation (typeA 1) ζ) M]
    [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) M] {μ : Fin 1 → ℤ} {x : M}
    (hx : x ∈ weightSpace (typeA 1) ζ M μ) :
    pivotalElement (typeA 1) ζ • x = ((ζ ^ μ 0 : kˣ) : k) • x := by
  have h2 : (typeA 1).twoRho = single 0 1 := by
    rw [CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]
  rw [pivotalElement, h2, K_single_smul_of_mem hx, d_eq_one, pow_one, one_mul]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation (typeA 1) ζ) M]
  [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) M]

variable (ζ s) in
/-- The element `c_m s^(-(a+2m)²) S(F^(m)) E^(m)` of the series of the Drinfeld element on the
weight `a`. -/
def drinfeldSummand (a : ℤ) (m : ℕ) : LusztigSpecialisation (typeA 1) ζ :=
  (rankOneRCoeff ζ m * unitZpow s (-((a + 2 * m) * (a + 2 * m)))) •
    (HopfAlgebra.antipode k (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m)) *
      ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m))

/-- A summand of the Drinfeld element in the form `F^(m) E^(m)`. -/
lemma drinfeldSummand_smul (hs : s ^ 2 = ζ) {μ : Fin 1 → ℤ} {x : M}
    (hx : x ∈ weightSpace (typeA 1) ζ M μ) (m : ℕ) :
    drinfeldSummand ζ s (μ 0) m • x = (unitZpow s (-(μ 0 * μ 0)) * (rankOneRCoeff ζ m * (-1) ^ m *
        ((ζ ^ (-((m : ℤ) * μ 0) - m * ((m : ℤ) + 1)) : kˣ) : k))) •
      (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m) •
        ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • x) := by
  rw [drinfeldSummand, smul_assoc, mul_smul (HopfAlgebra.antipode k _),
    antipode_dividedF_smul_of_mem (dividedE_smul_mem_weightSpace (0 : Fin 1) hx m) 0 m, d_eq_one,
    pow_one, smul_smul, coe_zpow hs, coe_zpow hs]
  congr 1
  have e : unitZpow s (-((μ 0 + 2 * m) * (μ 0 + 2 * m))) *
      unitZpow s (2 * (m * (μ 0 + 2 * m) - (m : ℤ) * ((m : ℤ) + 1))) =
        unitZpow s (-(μ 0 * μ 0)) *
          unitZpow s (2 * (-((m : ℤ) * μ 0) - m * ((m : ℤ) + 1))) := by
    rw [unitZpow_mul, unitZpow_mul]
    refine congrArg (unitZpow s) ?_
    ring
  linear_combination rankOneRCoeff ζ m * (-1) ^ m * e

/-- The transposed series of the Drinfeld element of the dual, on a vector of weight `a ≥ 0`, is
`q^(-2a)` times the series of the Drinfeld element. -/
lemma sum_antipode_drinfeldSummand (hs : s ^ 2 = ζ) {μ : Fin 1 → ℤ} {x : M}
    (hx : x ∈ weightSpace (typeA 1) ζ M μ) (hμ : 0 ≤ μ 0) {B N : ℕ}
    (hB : ∀ m, B ≤ m → ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • x = 0)
    (hN : B + (μ 0).toNat < N) :
    ∑ m ∈ Finset.range N, HopfAlgebra.antipode k (drinfeldSummand ζ s (-μ 0) m) • x =
      ((ζ ^ (-2 * μ 0) : kˣ) : k) • ∑ m ∈ Finset.range B, drinfeldSummand ζ s (μ 0) m • x := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hμ
  rw [ha, Int.toNat_natCast] at hN
  rw [ha]
  let fe : ℕ → M := fun n => ofForm (typeA 1) ζ (dividedF (typeA 1) 0 n) •
    ofForm (typeA 1) ζ (dividedE (typeA 1) 0 n) • x
  let g : ℕ → ℕ → M := fun n t => (unitZpow s (-((a : ℤ) * a)) *
    (rankOneRCoeff ζ n * (-1) ^ n * ((ζ ^ ((n : ℤ) * ((a : ℤ) - 1) - n * n) : kˣ) : k)) *
    (rankOneRCoeff ζ t * qBinom ζ a t * qChoose ζ (-(n : ℤ) - 1) t *
      ((ζ ^ ((t : ℤ) * ((-(n : ℤ) - 1) + a) - (t : ℤ) * t) : kˣ) : k))) • fe n
  have hterm : ∀ m, HopfAlgebra.antipode k (drinfeldSummand ζ s (-(a : ℤ)) m) • x =
      ∑ n ∈ Finset.range (m + 1), g n (m - n) := by
    intro m
    have hy := dividedF_smul_mem_weightSpace (0 : Fin 1) hx m
    have hS : HopfAlgebra.antipode k (HopfAlgebra.antipode k
        (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m))) • x =
          ((ζ ^ (-2 * (m : ℤ)) : kˣ) : k) •
            (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m) • x) := by
      have hg := congrArg (fun z => z • x) ((isPivotalElement_pivotalElement
        (ζ := ζ) (CartanDatum.TypeA.isFiniteType (m := 1))).mul_eq
          (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m)))
      simp only [mul_smul] at hg
      rw [pivotalElement_smul_of_mem hy, pivotalElement_smul_of_mem hx,
        smul_comm (HopfAlgebra.antipode k (HopfAlgebra.antipode k _))] at hg
      have hg' := congrArg (fun z => ((ζ ^ (-(a : ℤ)) : kˣ) : k) • z) hg
      simp only [smul_smul, ← Units.val_mul, ← zpow_add, ha, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul] at hg'
      rw [← hg']
      congr 3
      ring
    rw [drinfeldSummand, map_smul, HopfAlgebra.antipode_mul_antidistrib, smul_assoc,
      mul_smul (HopfAlgebra.antipode k _), hS,
      smul_comm (HopfAlgebra.antipode k _), antipode_dividedE_smul_of_mem hy, d_eq_one, pow_one,
      ← mul_smul (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m)), ← map_mul,
      lusztigForm.dividedE_mul_dividedF, map_sum, Finset.sum_smul, min_self, smul_smul,
      smul_smul, ← Finset.sum_range_reflect, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    rw [show n + t + 1 - 1 - n = t by omega, show n + t - t = n by omega,
      show n + t - n = t by omega, map_mul, map_mul,
      mul_smul (ofForm (typeA 1) ζ _ * ofForm (typeA 1) ζ _),
      mul_smul (ofForm (typeA 1) ζ _) (ofForm (typeA 1) ζ _),
      kBinom_smul_of_mem (dividedE_smul_mem_weightSpace (0 : Fin 1) hx n), d_eq_one, pow_one,
      smul_comm (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 n)), smul_smul, ha,
      show (a : ℤ) + 2 * (n : ℤ) + (2 * (t : ℤ) - ((n + t : ℕ) : ℤ) - ((n + t : ℕ) : ℤ)) = a by
        push_cast; ring, qChoose_natCast]
    show _ • fe n = _ • fe n
    congr 1
    have hc : rankOneRCoeff ζ (n + t) = rankOneRCoeff ζ n * rankOneRCoeff ζ t *
        qBinom ζ (n + t) n * ((ζ ^ ((n : ℤ) * t) : kˣ) : k) := rankOneRCoeff_add ζ n t
    have hneg : qChoose ζ (-(n : ℤ) - 1) t = (-1) ^ t * qBinom ζ (n + t) n := by
      rw [qChoose, if_neg (by omega), show ((t : ℤ) - (-(n : ℤ) - 1) - 1).toNat = n + t by omega]
      congr 1
      simpa using qBinom_symm ζ (Nat.le_add_right n t)
    rw [hneg, hc, coe_zpow hs, coe_zpow hs, coe_zpow hs, coe_zpow hs, coe_zpow hs]
    have e : unitZpow s (2 * ((n : ℤ) * t)) *
        unitZpow s (-((-(a : ℤ) + 2 * ((n + t : ℕ) : ℤ)) * (-(a : ℤ) + 2 * ((n + t : ℕ) : ℤ)))) *
        unitZpow s (2 * (-2 * ((n + t : ℕ) : ℤ))) *
        unitZpow s (2 * (-(((n + t : ℕ) : ℤ) * (((n + t : ℕ) : ℤ) - 1)) -
          ((n + t : ℕ) : ℤ) * ((a : ℤ) - 2 * ((n + t : ℕ) : ℤ)))) =
        unitZpow s (-((a : ℤ) * a)) * unitZpow s (2 * ((n : ℤ) * ((a : ℤ) - 1) - n * n)) *
          unitZpow s (2 * ((t : ℤ) * ((-(n : ℤ) - 1) + a) - (t : ℤ) * t)) := by
      simp only [unitZpow_mul]
      refine congrArg (unitZpow s) ?_
      push_cast
      ring
    rw [pow_add]
    linear_combination (rankOneRCoeff ζ n * rankOneRCoeff ζ t * qBinom ζ (n + t) n *
      qBinom ζ a t * (-1) ^ n * (-1) ^ t) * e
  rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_range_diag_flip, Finset.smul_sum]
  have hzero : ∀ n, B ≤ n → fe n = 0 := fun n hn => by simp [fe, hB n hn]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show B ≤ N by omega)) fun n _ hn => by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [g, hzero n (by simpa using hn)]]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show a + 1 ≤ N - n by omega))
    fun t _ ht => by
      simp [g, qBinom_eq_zero_of_lt ζ (show a < t by simpa using ht)]]
  rw [← ha, drinfeldSummand_smul hs hx n, ha, smul_smul]
  simp only [g, ← Finset.sum_smul, ← Finset.mul_sum, sum_rankOneRCoeff_mul]
  congr 1
  rw [coe_zpow hs, coe_zpow hs, coe_zpow hs, coe_zpow hs]
  have e : unitZpow s (2 * ((n : ℤ) * ((a : ℤ) - 1) - n * n)) *
      unitZpow s (2 * (2 * (-(n : ℤ) - 1) * a)) =
        unitZpow s (2 * (-2 * (a : ℤ))) *
          unitZpow s (2 * (-((n : ℤ) * a) - n * ((n : ℤ) + 1))) := by
    rw [unitZpow_mul, unitZpow_mul]
    refine congrArg (unitZpow s) ?_
    ring
  linear_combination (unitZpow s (-((a : ℤ) * a)) * rankOneRCoeff ζ n * (-1) ^ n) * e

section Category

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]
  [BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]

variable (s ζ) in
/-- The braiding is `x ⊗ y ↦ ∑ c_m s^((a+2m)(b-2m)) F^(m) y ⊗ E^(m) x` on vectors of weights `a`,
`b`, the sum over any range beyond which the `E^(m) x` vanish. -/
def IsRankOneBraiding : Prop :=
  ∀ (X Y : (tiltingModules (typeA 1) ζ).FullSubcategory) (μ ν : Fin 1 → ℤ),
    ∀ x ∈ weightSpace (typeA 1) ζ X.obj μ, ∀ y ∈ weightSpace (typeA 1) ζ Y.obj ν, ∀ B : ℕ,
      (∀ m, B ≤ m → X.obj.action (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m)) x = 0) →
      (β_ X Y).hom.hom.hom.hom.hom (x ⊗ₜ[k] y) = ∑ m ∈ Finset.range B,
        (rankOneRCoeff ζ m * unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m))) •
          (Y.obj.action (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m)) y ⊗ₜ[k]
            X.obj.action (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m)) x)

/-- The linear map of a morphism of tilting modules. -/
abbrev tiltingMap {X Y : (tiltingModules (typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    X.obj →ₗ[k] Y.obj :=
  f.hom.hom.hom.hom

variable (ζ) in
/-- The tilting modules with the pivotal structure of `K`. -/
@[implicit_reducible]
def tiltingPivotal :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    PivotalCategory (tiltingModules (typeA 1) ζ).FullSubcategory :=
  letI := FinDimModule.pivotalCategory
    (isPivotalElement_pivotalElement (ζ := ζ) (CartanDatum.TypeA.isFiniteType (m := 1)))
  DualClosed.pivotalCategory (tiltingModules (typeA 1) ζ)

variable (ζ) in
/-- The balancing of the pivotal element. -/
def rankOneTwist (X : (tiltingModules (typeA 1) ζ).FullSubcategory) : X ≅ X :=
  letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  letI := tiltingPivotal ζ
  pivotalBalancing X

lemma rankOneTwist_mem {X : (tiltingModules (typeA 1) ζ).FullSubcategory} {μ : Fin 1 → ℤ}
    {x : X.obj} (hx : x ∈ weightSpace (typeA 1) ζ X.obj μ) :
    tiltingMap (rankOneTwist ζ X).hom x ∈ weightSpace (typeA 1) ζ X.obj μ :=
  hom_mem_weightSpace (rankOneTwist ζ X).hom.hom hx

variable (hs : s ^ 2 = ζ) (hβ : IsRankOneBraiding ζ s)
include hs hβ

omit hs in
/-- The Drinfeld morphism is evaluation after the action of the Drinfeld element. -/
lemma drinfeldMorphism_tilting_apply (X : (tiltingModules (typeA 1) ζ).FullSubcategory)
    {μ : Fin 1 → ℤ} {x : X.obj} (hx : x ∈ weightSpace (typeA 1) ζ X.obj μ) {B : ℕ}
    (hB : ∀ m, B ≤ m → ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • x = 0)
    (φ : Module.Dual k X.obj) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    DFunLike.coe (F := Module.Dual k (Module.Dual k X.obj))
        (tiltingMap (drinfeldMorphism X) x) φ =
      φ (∑ m ∈ Finset.range B, drinfeldSummand ζ s (μ 0) m • x) := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let W : (tiltingModules (typeA 1) ζ).FullSubcategory :=
    DualClosed.dualObj (tiltingModules (typeA 1) ζ) X
  revert φ
  suffices h : (tiltingMap (drinfeldMorphism X) x : Module.Dual k (Module.Dual k X.obj)) =
      Module.Dual.eval k X.obj (∑ m ∈ Finset.range B, drinfeldSummand ζ s (μ 0) m • x) from
    fun φ => LinearMap.congr_fun h φ
  refine ext_weight (V := W.obj) W.property.1 fun ν φ hφ => ?_
  refine (congrArg (fun f => tiltingMap f (x ⊗ₜ[k] φ))
    (drinfeldMorphism_whiskerRight_comp_evaluation X)).trans ?_
  show tiltingMap (ε_ X (HasRightDual.rightDual X))
      ((β_ X W).hom.hom.hom.hom.hom (x ⊗ₜ[k] φ)) = _
  rw [hβ X W μ ν x hx φ hφ B fun m hm => by rw [← FinDimModule.smul_def]; exact hB m hm]
  refine (map_sum (tiltingMap (ε_ X (HasRightDual.rightDual X))) _ _).trans ?_
  refine Eq.trans ?_ (map_sum (show Module.Dual k X.obj from φ) _ _).symm
  refine Finset.sum_congr rfl fun m _ => ?_
  refine (LinearMap.map_smul _ _ _).trans ?_
  have hw : HopfAlgebra.antipode k (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m)) •
      ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • x ∈ weightSpace (typeA 1) ζ X.obj μ := by
    have hE := dividedE_smul_mem_weightSpace (0 : Fin 1) hx m
    rw [antipode_dividedF_smul_of_mem hE]
    refine Submodule.smul_mem _ _ ?_
    simpa using dividedF_smul_mem_weightSpace (0 : Fin 1) hE m
  show _ * DFunLike.coe (F := Module.Dual k X.obj) φ
      (HopfAlgebra.antipode k (ofForm (typeA 1) ζ (dividedF (typeA 1) 0 m)) •
        ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • x) =
    DFunLike.coe (F := Module.Dual k X.obj) φ (drinfeldSummand ζ s (μ 0) m • x)
  rw [drinfeldSummand, smul_assoc (rankOneRCoeff ζ m * _), mul_smul (HopfAlgebra.antipode k _)]
  refine Eq.trans ?_ (LinearMap.map_smul (show Module.Dual k X.obj from φ) _ _).symm
  rw [smul_eq_mul]
  rcases eq_or_ne (ν + μ) 0 with h | h
  · rw [show (μ 0 + 2 * m) * (ν 0 - 2 * m) = -((μ 0 + 2 * m) * (μ 0 + 2 * m)) by
      rw [show ν 0 = -μ 0 by have := congrFun h 0; simp at this; omega]; ring]
  · rw [dual_apply_eq_zero hφ hw h, mul_zero, mul_zero]

omit hs in
/-- The Drinfeld element undoes the twist up to `K_2ρ`. -/
lemma sum_drinfeldSummand_twist (X : (tiltingModules (typeA 1) ζ).FullSubcategory)
    {μ : Fin 1 → ℤ} {x : X.obj} (hx : x ∈ weightSpace (typeA 1) ζ X.obj μ) {B : ℕ}
    (hB : ∀ m, B ≤ m →
      ofForm (typeA 1) ζ (dividedE (typeA 1) 0 m) • tiltingMap (rankOneTwist ζ X).hom x = 0) :
    ∑ m ∈ Finset.range B, drinfeldSummand ζ s (μ 0) m • tiltingMap (rankOneTwist ζ X).hom x =
      ((ζ ^ μ 0 : kˣ) : k) • x := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let := tiltingPivotal ζ
  rw [← pivotalElement_smul_of_mem hx]
  refine Module.eval_apply_injective k (LinearMap.ext fun φ => ?_)
  refine (drinfeldMorphism_tilting_apply hβ X (rankOneTwist_mem hx) hB φ).symm.trans ?_
  exact congrArg (fun g : X ⟶ (Xᘁ)ᘁ =>
    DFunLike.coe (F := Module.Dual k (Module.Dual k X.obj)) (tiltingMap g x) φ)
    (pivotalBalancing_comp_drinfeldMorphism X)

/-- The twist commutes with the transpose on the dual. -/
lemma rankOneTwist_dual_apply (X : (tiltingModules (typeA 1) ζ).FullSubcategory) (z : X.obj)
    (φ : Module.Dual k X.obj) :
    DFunLike.coe (F := Module.Dual k X.obj)
        (tiltingMap (rankOneTwist ζ (DualClosed.dualObj (tiltingModules (typeA 1) ζ) X)).hom φ) z =
      φ (tiltingMap (rankOneTwist ζ X).hom z) := by
  let W : (tiltingModules (typeA 1) ζ).FullSubcategory :=
    DualClosed.dualObj (tiltingModules (typeA 1) ζ) X
  let θ := tiltingMap (rankOneTwist ζ X).hom
  let θ' : Module.Dual k X.obj →ₗ[k] Module.Dual k X.obj := tiltingMap (rankOneTwist ζ W).hom
  let A : Submodule (LusztigSpecialisation (typeA 1) ζ) X.obj :=
    { carrier := {z | ∀ φ : Module.Dual k X.obj, θ' φ z = φ (θ z)}
      add_mem' := fun {a b} ha hb φ => by
        show θ' φ (a + b) = φ (θ (a + b))
        rw [map_add, map_add, map_add, ha φ, hb φ]
      zero_mem' := fun φ => by simp
      smul_mem' := fun h z hz φ => by
        have hg := isPivotalElement_pivotalElement (ζ := ζ)
          (CartanDatum.TypeA.isFiniteType (m := 1))
        obtain ⟨u, hu⟩ := hg.isGroupLikeElem.isUnit
        obtain ⟨b, rfl⟩ : ∃ b, HopfAlgebra.antipode k b = h := by
          refine ⟨HopfAlgebra.antipode k ((↑u⁻¹ : LusztigSpecialisation (typeA 1) ζ) * h *
            pivotalElement (typeA 1) ζ), ?_⟩
          have e := hg.mul_eq ((↑u⁻¹ : LusztigSpecialisation (typeA 1) ζ) * h *
            pivotalElement (typeA 1) ζ)
          rw [← hu, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at e
          rw [← hu]
          exact (u.mul_left_inj.1 e).symm
        show θ' φ (HopfAlgebra.antipode k b • z) = φ (θ (HopfAlgebra.antipode k b • z))
        have e₁ : θ' (W.obj.action b φ) = W.obj.action b (θ' φ) :=
          LinearMap.congr_fun ((rankOneTwist ζ W).hom.hom.comm b) φ
        have e₂ : θ (X.obj.action (HopfAlgebra.antipode k b) z) =
            X.obj.action (HopfAlgebra.antipode k b) (θ z) :=
          LinearMap.congr_fun ((rankOneTwist ζ X).hom.hom.comm (HopfAlgebra.antipode k b)) z
        refine ((LinearMap.congr_fun e₁ z).symm.trans (hz _)).trans ?_
        rw [FinDimModule.smul_def, e₂]
        rfl }
  suffices hA : A = ⊤ from (hA ▸ Submodule.mem_top : z ∈ A) φ
  refine eq_top_of_nonneg_weights X.property.1 (0 : Fin 1) A fun μ hμ z hz => ?_
  suffices key : ∀ ν, ∀ φ ∈ weightSpace (typeA 1) ζ W.obj ν,
      θ' φ z = DFunLike.coe (F := Module.Dual k X.obj) φ (θ z) by
    intro φ
    exact LinearMap.congr_fun (ext_weight (V := W.obj) W.property.1
      (f := ((Module.Dual.eval k X.obj z).comp θ' : W.obj →ₗ[k] k))
      (g := (Module.Dual.eval k X.obj (θ z) : W.obj →ₗ[k] k)) key) φ
  intro ν φ hφ
  have hθz : θ z ∈ weightSpace (typeA 1) ζ X.obj μ := rankOneTwist_mem hz
  have hθφ : (θ' φ : W.obj) ∈ weightSpace (typeA 1) ζ W.obj ν := rankOneTwist_mem hφ
  rcases ne_or_eq (ν + μ) 0 with h | h
  · rw [dual_apply_eq_zero hφ hθz h]
    exact dual_apply_eq_zero hθφ hz h
  have hν : ν 0 = -μ 0 := by have := congrFun h 0; simp at this; omega
  obtain ⟨B, hB⟩ := exists_forall_dividedE_smul_eq_zero hθz (0 : Fin 1)
  obtain ⟨B', hB'⟩ := exists_forall_dividedE_smul_eq_zero (M := W.obj) hθφ (0 : Fin 1)
  let N := B' + B + (μ 0).toNat + 1
  have hU := sum_drinfeldSummand_twist hβ X hz hB
  have hU' := LinearMap.congr_fun
    (sum_drinfeldSummand_twist hβ W hφ (B := N) fun m hm => hB' m (by omega)) (θ z)
  have hsum : DFunLike.coe (F := Module.Dual k X.obj)
        (∑ m ∈ Finset.range N, drinfeldSummand ζ s (ν 0) m • (show W.obj from θ' φ)) (θ z) =
      θ' φ (∑ m ∈ Finset.range N,
        HopfAlgebra.antipode k (drinfeldSummand ζ s (-μ 0) m) • θ z) := by
    rw [map_sum, hν]
    exact LinearMap.sum_apply _ _ _
  replace hU' := hsum.symm.trans hU'
  rw [sum_antipode_drinfeldSummand hs hθz hμ hB (by omega), hU, map_smul, map_smul] at hU'
  change _ = ((ζ ^ ν 0 : kˣ) : k) * DFunLike.coe (F := Module.Dual k X.obj) φ (θ z) at hU'
  rw [smul_eq_mul, smul_eq_mul, hν, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    show -2 * μ 0 + μ 0 = -μ 0 by ring] at hU'
  exact mul_left_cancel₀ (Units.ne_zero _) hU'

/-- The ribbon structure of an R-matrix braiding: the twist is the balancing of `K`. -/
@[implicit_reducible]
def rMatrixRibbonOf :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    RibbonCategory (tiltingModules (typeA 1) ζ).FullSubcategory :=
  letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  letI := tiltingPivotal ζ
  { twist := rankOneTwist ζ
    twist_naturality := fun f => pivotalBalancing_naturality f
    twist_tensor := fun X Y => pivotalBalancing_tensor X Y
    twist_rightDual := fun X => ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
      FGModuleCat.hom_ext <| LinearMap.ext fun φ => LinearMap.ext fun z =>
        (rankOneTwist_dual_apply hs hβ X z φ).trans
          (congrArg (fun g => tiltingMap g (φ ⊗ₜ[k] z))
            (rightAdjointMate_comp_evaluation (rankOneTwist ζ X).hom)).symm }

/-- The twist of an R-matrix braiding is the action of the inverse ribbon element. -/
theorem isInverseRibbonAction_rMatrixRibbonOf
    (X : (tiltingModules (typeA 1) ζ).FullSubcategory) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := rMatrixRibbonOf hs hβ
    IsInverseRibbonAction (typeA 1) ζ s [0] X.obj
      (RibbonCategory.twist X).hom.hom.hom.hom.hom := by
  refine ⟨by rw [NaturalModule.weightDenominator_A1, hs], NaturalModule.isLongestWord_A1,
    inferInstance, X.property.1, fun μ v hv => ?_⟩
  show tiltingMap (rankOneTwist ζ X).hom v ∈ _ ∧
    (Function.support fun m => drinfeldTerm _ ζ s [0] X.obj m μ
      (tiltingMap (rankOneTwist ζ X).hom v)).Finite ∧
    ∑ᶠ m, drinfeldTerm _ ζ s [0] X.obj m μ (tiltingMap (rankOneTwist ζ X).hom v) = _
  set w := tiltingMap (rankOneTwist ζ X).hom v
  have hw : w ∈ weightSpace (typeA 1) ζ X.obj μ := rankOneTwist_mem hv
  obtain ⟨B, hB⟩ := exists_forall_dividedE_smul_eq_zero hw (0 : Fin 1)
  let e : (Fin [(0 : Fin 1)].length → ℕ) ≃ ℕ :=
    { toFun := fun m => m 0
      invFun := fun n _ => n
      left_inv := fun m => funext fun j => congrArg m (Fin.ext (by have := j.isLt; simp at this ⊢))
      right_inv := fun n => rfl }
  have hterm : ∀ m, drinfeldTerm (typeA 1) ζ s [(0 : Fin 1)] X.obj m μ w =
        drinfeldSummand ζ s (μ 0) (e m) • w := fun m => by
    rw [drinfeldTerm, NaturalModule.formMonomialE_eq, NaturalModule.formMonomialF_eq,
      drinfeldSummand, NaturalModule.monomialWeight_A1,
      NaturalModule.symmetriserGcd_A1, NaturalModule.weightExponent_A1, smul_assoc]
    congr 2
    · simp [rMatrixCoefficient, rankOneRCoeff, d_eq_one, e]
    · simp [e]
  have hzero : ∀ n, B ≤ n → drinfeldSummand ζ s (μ 0) n • w = 0 := fun n hn => by
    rw [drinfeldSummand, smul_assoc, mul_smul (HopfAlgebra.antipode k _), hB n hn, smul_zero,
      smul_zero]
  have hsupp : (Function.support fun n => drinfeldSummand ζ s (μ 0) n • w) ⊆ Finset.range B :=
    fun n hn => Finset.mem_coe.2 (Finset.mem_range.2 (by
      by_contra h; exact hn (hzero n (by omega))))
  refine ⟨hw, ?_, ?_⟩
  · refine (((Finset.range B).finite_toSet.preimage e.injective.injOn)).subset fun m hm => hsupp ?_
    simpa [Function.mem_support, hterm] using hm
  · rw [finsum_congr hterm, finsum_comp_equiv e (f := fun n => drinfeldSummand ζ s (μ 0) n • w)]
    rw [finsum_eq_sum_of_support_subset _ hsupp, sum_drinfeldSummand_twist hβ X hv hB,
      pivotalElement_smul_of_mem hv]

end Category

end RankOne

end LusztigSpecialisation

end Canon

end
