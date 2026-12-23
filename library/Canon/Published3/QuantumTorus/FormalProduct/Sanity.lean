/-
Tests for products of formal sums of monomials of a quantum torus.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published3.QuantumCluster.FormalSeries
import Canon.Published3.QuantumTorus.FormalProduct

/-!
# Tests for `Published3.QuantumTorus.formalProduct`

* On finite sums it is the product of the quantum torus `Skein.QuantumTorus`.
* On sums over a cone it is the product of the ring `Published3.QuantumPowerSeries` of formal power
  series.
* An infinite sum: the geometric series in a monomial is inverse to one minus the monomial.
-/

namespace Published3.QuantumTorus

open Skein.QuantumTorus (basis basis_apply e e_mul_e)

/-- The coefficients of a product in the quantum torus are those of the formal product. -/
theorem repr_mul (R : Type) [CommRing R] (L : Type) [AddCommGroup L] (q : Rˣ) (ω : L →+ L →+ ℤ)
    (x y : Skein.QuantumTorus R q ω) :
    ⇑((basis q ω).repr (x * y)) =
      formalProduct q ω ((basis q ω).repr x) ((basis q ω).repr y) := by
  classical
  set f := (basis q ω).repr x with hf
  set g := (basis q ω).repr y with hg
  have hx : x = ∑ a ∈ f.support, f a • e q ω a := by
    conv_lhs => rw [← (basis q ω).linearCombination_repr x]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, basis_apply, hf]
  have hy : y = ∑ b ∈ g.support, g b • e q ω b := by
    conv_lhs => rw [← (basis q ω).linearCombination_repr y]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, basis_apply, hg]
  funext c
  have h1 : formalProduct q ω f g c =
      ∑ a ∈ f.support, ((q ^ ω a (c - a) : Rˣ) : R) * (f a * g (c - a)) := by
    refine finsum_eq_finsetSum_of_support_subset _ fun a ha => ?_
    rw [Function.mem_support] at ha
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact ha (by rw [h0, zero_mul, mul_zero])
  have h2 : ∀ a b, (basis q ω).repr (f a • e q ω a * g b • e q ω b) c =
      if b = c - a then ((q ^ ω a b : Rˣ) : R) * (f a * g b) else 0 := by
    intro a b
    rw [smul_mul_smul_comm, e_mul_e, smul_smul, ← basis_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm (f a * g b), Finsupp.single_apply]
    exact if_congr ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩ rfl rfl
  rw [h1, hx, hy, Finset.sum_mul_sum]
  simp only [map_sum, Finsupp.finsetSum_apply, h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero, mul_zero]

/-- Let the group of exponents contain the vectors with coordinates in `ℕ` through the injective
additive map `φ`.  Then series in the monomials of these vectors are multiplied as in the ring of
formal power series in quasi-commuting variables. -/
theorem extend_coeff_mul {R σ L : Type*} [CommRing R] [AddCommGroup L] (q : Rˣ) (ω : L →+ L →+ ℤ)
    (φ : (σ →₀ ℕ) →+ L) (hφ : Function.Injective φ)
    (f g : QuantumPowerSeries R q ((AddMonoidHom.compHom' φ).comp (ω.comp φ))) :
    Function.extend φ (fun n => QuantumPowerSeries.coeff n (f * g)) 0 =
      formalProduct q ω (Function.extend φ (fun n => QuantumPowerSeries.coeff n f) 0)
        (Function.extend φ (fun n => QuantumPowerSeries.coeff n g) 0) := by
  classical
  set F := Function.extend φ (fun n => QuantumPowerSeries.coeff n f) 0
  set G := Function.extend φ (fun n => QuantumPowerSeries.coeff n g) 0
  have hF : ∀ n, F (φ n) = QuantumPowerSeries.coeff n f := fun n => hφ.extend_apply _ _ n
  have hG : ∀ n, G (φ n) = QuantumPowerSeries.coeff n g := fun n => hφ.extend_apply _ _ n
  have hF0 : ∀ a, F a ≠ 0 → ∃ n, φ n = a := fun a ha => by
    by_contra h
    exact ha (Function.extend_apply' _ _ _ h)
  have hG0 : ∀ a, G a ≠ 0 → ∃ n, φ n = a := fun a ha => by
    by_contra h
    exact ha (Function.extend_apply' _ _ _ h)
  have hsupp : ∀ a c, ((q ^ ω a (c - a) : Rˣ) : R) * (F a * G (c - a)) ≠ 0 →
      ∃ k l, φ k = a ∧ φ (k + l) = c := fun a c h => by
    obtain ⟨k, hk⟩ := hF0 a fun h0 => h (by rw [h0, zero_mul, mul_zero])
    obtain ⟨l, hl⟩ := hG0 (c - a) fun h0 => h (by rw [h0, mul_zero, mul_zero])
    exact ⟨k, l, hk, by rw [map_add, hk, hl, add_sub_cancel]⟩
  funext c
  by_cases hc : ∃ n, φ n = c
  · obtain ⟨n, rfl⟩ := hc
    rw [hφ.extend_apply, QuantumPowerSeries.coeff_mul, formalProduct,
      finsum_eq_finsetSum_of_support_subset (s := (Finset.HasAntidiagonal.antidiagonal n).image
        fun p => φ p.1)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have h : φ n - φ p.1 = φ p.2 := by
          rw [← Finset.mem_antidiagonal.1 hp, map_add, add_sub_cancel_left]
        rw [h, hF, hG]
        rfl
      · intro p hp p' hp' h
        have h1 := hφ h
        refine Prod.ext h1 (add_left_cancel (a := p.1) ?_)
        rw [Finset.mem_antidiagonal.1 hp, h1, Finset.mem_antidiagonal.1 hp']
    · intro a ha
      obtain ⟨k, l, hk, hkl⟩ := hsupp a _ ha
      rw [Finset.coe_image]
      exact ⟨(k, l), Finset.mem_antidiagonal.2 (hφ hkl), hk⟩
  · rw [Function.extend_apply' _ _ _ hc, formalProduct, Pi.zero_apply]
    refine (finsum_eq_zero_of_forall_eq_zero fun a => ?_).symm
    by_contra h
    obtain ⟨k, l, -, hkl⟩ := hsupp a _ h
    exact hc ⟨k + l, hkl⟩

/-- The geometric series `∑ X n` over the natural numbers is inverse to `1 - X 1`, in the
completion of the ring of Laurent polynomials in one variable. -/
theorem formalProduct_geometric :
    formalProduct (R := ℤ) (L := ℤ) 1 0 (Pi.single 0 1 - Pi.single 1 1)
      (fun n => if 0 ≤ n then 1 else 0) = Pi.single 0 1 := by
  funext c
  rw [formalProduct, finsum_eq_finsetSum_of_support_subset (s := {0, 1})]
  · rw [Finset.sum_pair zero_ne_one]
    rcases lt_trichotomy c 0 with h | rfl | h
    · simp [h.ne, not_le.2 h, not_le.2 (h.trans one_pos)]
    · simp
    · simp [h.ne', h.le, show (1 : ℤ) ≤ c by omega]
  · intro a ha
    by_contra h
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact ha (by simp [h.1, h.2])

end Published3.QuantumTorus
