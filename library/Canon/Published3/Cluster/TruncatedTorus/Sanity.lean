/-
Tests for the quantum torus of a seed to a finite order.
-/
import Canon.Published3.Cluster.TruncatedTorus
import Canon.Lemmas.Skein.QuantumTorus

/-!
# Tests

* The products of the monomials; they commute up to a power of `q`; monomials of positive degree are
  nilpotent.
* The truncated torus is a quotient of the part of non-negative exponents of the library's quantum
  torus.
-/

namespace Published3.Cluster.TruncatedTorusSanity

open Matrix Finset _root_.Cluster truncatedTorus

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {K : Type*} [Field K] {q : Kˣ}
  {N : ℕ}

/-- The product of two monomials. -/
theorem monomial_mul (a b : ex →₀ ℕ) (c d : K) :
    monomial B q N a c * monomial B q N b d =
      monomial B q N (a + b) (((q ^ wallHeight b (wallExponent B a) : Kˣ) : K) * (c * d)) := by
  classical
  refine Trunc.ext_of_le fun n hn => (Trunc.coeff_mul _ _ hn).trans ?_
  refine Eq.trans ?_ (Trunc.coeff_mk' _ hn).symm
  have key : ∀ p ∈ antidiagonal n, ((q ^ degreePairing B p.1 p.2 : Kˣ) : K) *
      (monomial B q N a c : Trunc B q N).coeff p.1 * (monomial B q N b d : Trunc B q N).coeff p.2 =
        if p = (a, b) then ((q ^ wallHeight b (wallExponent B a) : Kˣ) : K) * (c * d) else 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Trunc.degree_le_of_mem_antidiagonal hp
    have e1 : (monomial B q N a c : Trunc B q N).coeff p.1 = Finsupp.single a c p.1 :=
      Trunc.coeff_mk' _ (h1.trans hn)
    have e2 : (monomial B q N b d : Trunc B q N).coeff p.2 = Finsupp.single b d p.2 :=
      Trunc.coeff_mk' _ (h2.trans hn)
    rw [e1, e2, Finsupp.single_apply, Finsupp.single_apply]
    obtain ⟨p1, p2⟩ := p
    by_cases ha : a = p1 <;> by_cases hb : b = p2
    · subst ha hb
      simp [degreePairing, mul_assoc]
    all_goals simp [ha, hb, eq_comm (a := p1), eq_comm (a := p2)]
  simp only [Finset.sum_congr rfl key, Finset.sum_ite_eq', mem_antidiagonal, Finsupp.single_apply]

/-- The monomials of degree greater than `N` are zero, the others are not. -/
theorem monomial_eq_zero_iff (a : ex →₀ ℕ) : monomial B q N a (1 : K) = 0 ↔ N < a.degree := by
  constructor
  · intro h
    by_contra hN
    have h1 : (monomial B q N a (1 : K) : Trunc B q N).coeff a = 0 := congrArg (Trunc.coeff · a) h
    rw [monomial, Trunc.coeff_mk' _ (not_lt.mp hN), Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · intro h
    refine Trunc.ext_of_le fun n hn => (Trunc.coeff_mk' _ hn).trans ?_
    exact Finsupp.single_eq_of_ne fun e => (e ▸ hn).not_gt h

/-- Monomials commute up to a power of `q`. -/
theorem monomial_mul_comm (skew : ∀ i j : ex, B i j = -B j i) (a b : ex →₀ ℕ) :
    monomial B q N a (1 : K) * monomial B q N b 1 =
      monomial B q N 0 ((q ^ (2 * wallHeight b (wallExponent B a)) : Kˣ) : K) *
        (monomial B q N b 1 * monomial B q N a 1) := by
  have h : wallHeight a (wallExponent B b) = -wallHeight b (wallExponent B a) :=
    degreePairing_comm skew a b
  rw [monomial_mul, monomial_mul, monomial_mul, zero_add, add_comm b a, h, wallExponent_zero,
    wallHeight_zero_right, zpow_zero, Units.val_one, one_mul, mul_one, mul_one, one_mul,
    ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The truncated torus is a quotient of the part of the library's quantum torus that is spanned by
the monomials with non-negative exponents: there is an additive map that sends monomials to
monomials, is multiplicative on this part, and maps it onto the truncated torus. -/
theorem exists_map_quantumTorus (ω : (ex → ℤ) →+ (ex → ℤ) →+ ℤ)
    (hω : ∀ a b : ex →₀ ℕ, ω (Nat.cast ∘ a) (Nat.cast ∘ b) = wallHeight b (wallExponent B a)) :
    ∃ φ : Skein.QuantumTorus K q ω →+ truncatedTorus B q N,
      (∀ (a : ex →₀ ℕ) (c : K), φ (c • Skein.QuantumTorus.e q ω (Nat.cast ∘ a)) =
        monomial B q N a c) ∧
      let S := Submodule.span K (Set.range fun a : ex →₀ ℕ =>
        Skein.QuantumTorus.e q ω (Nat.cast ∘ a))
      (∀ x ∈ S, ∀ y ∈ S, φ (x * y) = φ x * φ y) ∧ ∀ z, ∃ x ∈ S, φ x = z := by
  classical
  have hinj : ∀ {a b : ex →₀ ℕ}, (Nat.cast ∘ a : ex → ℤ) = Nat.cast ∘ b ↔ a = b := fun {a b} =>
    ⟨fun h => Finsupp.ext fun j => Nat.cast_injective (congrFun h j), fun h => by rw [h]⟩
  let φ : Skein.QuantumTorus K q ω →+ truncatedTorus B q N :=
    { toFun := fun x => (Trunc.mk' fun n =>
        (Skein.QuantumTorus.basis q ω).repr x (Nat.cast ∘ n) : Trunc B q N)
      map_zero' := Trunc.ext_of_le fun n hn => by
        rw [Trunc.coeff_mk' _ hn, map_zero]
        rfl
      map_add' := fun x y => Trunc.ext_of_le fun n hn => by
        refine (Trunc.coeff_mk' _ hn).trans ?_
        change _ = (Trunc.mk' _ : Trunc B q N).coeff n + (Trunc.mk' _ : Trunc B q N).coeff n
        rw [Trunc.coeff_mk' _ hn, Trunc.coeff_mk' _ hn, map_add, Finsupp.add_apply] }
  have hφ : ∀ (a : ex →₀ ℕ) (c : K), φ (c • Skein.QuantumTorus.e q ω (Nat.cast ∘ a)) =
      monomial B q N a c := by
    intro a c
    refine congrArg Trunc.mk' (funext fun n => ?_)
    simp only [map_smul, Skein.QuantumTorus.repr_e, Finsupp.smul_apply, Finsupp.single_apply, hinj,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ⟨φ, hφ, ?_, fun z => ?_⟩
  · intro x hx y hy
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    simp only [Finsupp.sum, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hφ, hφ, monomial_mul, ← hφ, smul_mul_smul_comm, Skein.QuantumTorus.e_mul_e, smul_smul, hω]
    congr 2
    ring
  · let s := (Finsupp.finite_of_degree_le (σ := ex) N).toFinset
    refine ⟨∑ n ∈ s, (z : Trunc B q N).coeff n • Skein.QuantumTorus.e q ω (Nat.cast ∘ n),
      Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
    refine Trunc.ext_of_le fun n hn => (Trunc.coeff_mk' _ hn).trans ?_
    simp only [map_sum, map_smul, Skein.QuantumTorus.repr_e, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, hinj, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos]
    exact (Set.Finite.mem_toFinset _).mpr hn

end Published3.Cluster.TruncatedTorusSanity
