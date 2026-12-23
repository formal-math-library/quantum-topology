import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Scaling
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanSeries

/-!
# The binomials of the Cartan elements as weight functions

Times `(q_i; q_i)_n`, the even binomial of the `n`-th degree in the `i`-th Cartan element is an
element of `R[Y]`: its value at `λ + ρ` is that of the binomial at `λ`. It lies in the ideal of
the products of length `M` as soon as `2 M ≤ n`, and its values at a fixed weight vanish for large
`n`.

## Main definitions

* `Canon.CartanDatum.binomialWeight`, `binomialWeightProd`: the elements.

## Main statements

* `Canon.CartanDatum.binomialWeight_mem_rootPochhammerIdeal`
* `Canon.CartanDatum.weightValue_binomialWeight`: the values.
* `Canon.FormalQuantumGroup.evenBinomialValue_eq_zero_of_lt`
-/

noncomputable section

open AddMonoidAlgebra
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

/-- At a fixed point the binomials of large degree vanish. -/
theorem evenBinomialValue_eq_zero_of_lt {e n : ℕ} (he : e ≠ 0) {z : ℤ}
    (h : 2 * z.natAbs + 1 < n) : evenBinomialValue e n z = 0 := by
  refine (mul_eq_zero.1 ((pochhammer_mul_value e he n z).trans ?_)).resolve_left
    (pochhammerSeries_ne_zero (Nat.cast_ne_zero.2 he) n)
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (z + (n / 2 : ℕ)).toNat)
    (Finset.mem_range.2 (by omega)) ?_)
  rw [Int.toNat_of_nonneg (by omega), sub_self, qPower_zero, sub_self]

end Canon.FormalQuantumGroup

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {R : Type*} [CommRing R] (q : Rˣ)

/-- The element `x ^ (-⌊n/2⌋) ∏ (1 - q_i ^ (j - ⌊(n-1)/2⌋) x)` over `j < n`, for
`x = q_i ^ (-1) e^α_i`. -/
def binomialWeight (i : I) (n : ℕ) : AddMonoidAlgebra R (I →₀ ℤ) :=
  single (-((n / 2 : ℕ) : ℤ) • Finsupp.single i 1) (((q ^ D.d i) ^ (n / 2) : Rˣ) : R) *
    ∏ j ∈ Finset.range n, (1 - single (Finsupp.single i 1)
      (((q ^ D.d i) ^ ((j : ℤ) - ((n - 1) / 2 : ℕ) - 1) : Rˣ) : R))

/-- The product of the elements over the coordinates. -/
def binomialWeightProd [Fintype I] (κ : I → ℕ) : AddMonoidAlgebra R (I →₀ ℤ) :=
  ∏ i, D.binomialWeight q i (κ i)

variable {D q}

/-- The element lies in the ideal of length `M` for `2 M ≤ n`. -/
theorem binomialWeight_mem_rootPochhammerIdeal {i : I} {n M : ℕ} (h : 2 * M ≤ n) :
    D.binomialWeight q i n ∈ D.rootPochhammerIdeal q M := by
  refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ ?_ (Ideal.subset_span ⟨i, rfl⟩))
  classical
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset
    ((Finset.range M).image fun j ↦ (n - 1) / 2 + 1 + j) _ _ ?_)
  · rw [Finset.prod_image fun a _ b _ e ↦ Nat.add_left_cancel e]
    simp only [rootPochhammer]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ ⟨-1, ?_⟩
    rw [show (((n - 1) / 2 + 1 + j : ℕ) : ℤ) - ((n - 1) / 2 : ℕ) - 1 = (j : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
    ring
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at ha ⊢
    omega

/-- A product lies in the ideal of length `M` when one of its exponents is at least `2 M`. -/
theorem binomialWeightProd_mem_rootPochhammerIdeal [Fintype I] {κ : I → ℕ} {M : ℕ} {i : I}
    (h : 2 * M ≤ κ i) : D.binomialWeightProd q κ ∈ D.rootPochhammerIdeal q M :=
  Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    (binomialWeight_mem_rootPochhammerIdeal h)

/-- Ring maps carry the elements to each other. -/
theorem mapRingHom_binomialWeight {S : Type*} [CommRing S] (φ : R →+* S) (i : I) (n : ℕ) :
    mapRingHom (I →₀ ℤ) φ (D.binomialWeight q i n) =
      D.binomialWeight (Units.map (φ : R →* S) q) i n := by
  simp [binomialWeight, map_prod, ← map_pow, ← map_zpow]

/-- Ring maps carry the products to each other. -/
theorem mapRingHom_binomialWeightProd [Fintype I] {S : Type*} [CommRing S] (φ : R →+* S)
    (κ : I → ℕ) : mapRingHom (I →₀ ℤ) φ (D.binomialWeightProd q κ) =
      D.binomialWeightProd (Units.map (φ : R →* S) q) κ := by
  simp [binomialWeightProd, map_prod, mapRingHom_binomialWeight]

/-- The value of the element at a weight. -/
theorem weightValue_binomialWeight_eq (x : I → ℤ) (i : I) (n : ℕ) :
    D.weightValue q x (D.binomialWeight q i n) =
      (((q ^ D.d i) ^ (-((n / 2 : ℕ) : ℤ) * (x i - 1)) : Rˣ) : R) *
        ∏ j ∈ Finset.range n,
          (1 - (((q ^ D.d i) ^ (x i - 1 + ((j : ℤ) - ((n - 1) / 2 : ℕ))) : Rˣ) : R)) := by
  simp only [binomialWeight, map_mul, map_prod, map_sub, map_one, weightValue_single, map_zsmul,
    D.weightPairing_single, one_mul, smul_eq_mul, ← zpow_natCast (G := Rˣ), ← zpow_mul,
    ← Units.val_mul, ← zpow_add]
  congr 1
  · exact congrArg Units.val (congrArg (q ^ ·) (by ring))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg (1 - ·) (congrArg Units.val (congrArg (q ^ ·) (by ring)))

variable (D) in
/-- The scaling factor `(q_i; q_i)_κ` of the binomials of the exponents `κ`, in `ℤ[v, v⁻¹]`. -/
def binomialScale [Fintype I] (κ : I → ℕ) : ℤ[T;T⁻¹] :=
  ∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)

open FormalQuantumGroup in
/-- The value at `λ + ρ`, at `q = exp ℏ`, is the scaled binomial at `λ`. -/
theorem weightValue_binomialWeight (l : I → ℤ) (i : I) (n : ℕ) :
    D.weightValue (rootParameter ℂ) (l + D.weylVector) (D.binomialWeight (rootParameter ℂ) i n) =
      parameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) *
        HAdic.squareParameter (k := ℂ) (evenBinomialValue (D.d i) n (l i)) := by
  set σ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := HAdic.squareParameter (k := ℂ)
  have hpow : ∀ z : ℤ, σ (qPower (D.d i) z) =
      (((rootParameter ℂ ^ D.d i) ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := fun z ↦ by
    rw [← zpow_natCast (rootParameter ℂ) (D.d i), ← zpow_mul, rootParameter_zpow]
  have hden : parameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) =
      (-1) ^ n * σ (pochhammerSeries (D.d i : ℂ) n) := by
    rw [map_qPochhammer, qPochhammer, pochhammerSeries, map_prod, ← Finset.card_range n,
      ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have e := hpow ((j : ℤ) + 1)
    rw [qPower, show (((D.d i : ℤ) * ((j : ℤ) + 1) : ℤ) : ℂ) = (D.d i : ℂ) * ((j : ℂ) + 1) by
      push_cast; rfl] at e
    rw [map_sub, map_one, e, ← map_pow, LaurentPolynomial.T_pow,
      show (((j + 1 : ℕ) : ℤ) * (2 * (D.d i : ℤ))) = 2 * ((D.d i : ℤ) * ((j : ℤ) + 1)) by
        push_cast; ring,
      parameterHom_T, ← zpow_natCast (rootParameter ℂ) (D.d i), ← zpow_mul, rootParameter_zpow,
      neg_one_mul, neg_sub]
    congr 3
    push_cast
    simp only [map_div₀, map_one, map_ofNat]
    ring_nf
  rw [weightValue_binomialWeight_eq, hden, mul_assoc, ← map_mul,
    pochhammer_mul_value _ (D.d_pos i).ne', map_mul, map_prod, hpow,
    mul_left_comm ((-1 : PowerSeries ℂ) ^ n), show (l + D.weylVector) i - 1 = l i by
      simp [weylVector]]
  congr 1
  · rw [neg_mul]
  · rw [← Finset.prod_range_reflect, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    rw [map_sub, map_one, hpow, neg_one_mul, neg_sub]
    congr 3
    omega

open FormalQuantumGroup in
/-- The value of a product at `λ + ρ`. -/
theorem weightValue_binomialWeightProd [Fintype I] (l : I → ℤ) (κ : I → ℕ) :
    D.weightValue (rootParameter ℂ) (l + D.weylVector)
        (D.binomialWeightProd (rootParameter ℂ) κ) =
      parameterHom (D.binomialScale κ) *
        ∏ i, HAdic.squareParameter (k := ℂ) (evenBinomialValue (D.d i) (κ i) (l i)) := by
  simp [binomialWeightProd, binomialScale, map_prod, weightValue_binomialWeight,
    Finset.prod_mul_distrib]

end Canon.CartanDatum

end
