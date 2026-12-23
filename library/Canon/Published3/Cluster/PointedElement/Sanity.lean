/-
Tests for pointed elements of a quantum seed.
-/
import Canon.Published3.Cluster.PointedElement
import Canon.Lemmas.Cluster.Mutation
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Tests for pointed elements

The monomials of a seed and, by the exchange relations, the variables of the neighbouring seeds are
pointed.  For commuting variables the expansion is the one of the separation formula.  A pointed
element determines its exponent and its polynomial, and a multiple of it other than itself is not
pointed.
-/

noncomputable section

open Matrix

namespace Published3.QuantumSeed.PointedTest

open MvPolynomial

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
  (S : Cluster.QuantumSeed v F ex) (m : ι → ℤ)

/-- The expansion depends linearly on the polynomial. -/
theorem expansion_eq_constr (P : MvPolynomial ex k) :
    expansion S m P = (basisMonomials ex k).constr k
      (fun n => S.M m * S.M (S.B *ᵥ fun j => (n j : ℤ))) P := by
  rw [Module.Basis.constr_apply]
  rfl

/-- The expansion of a monomial. -/
theorem expansion_monomial (n : ex →₀ ℕ) (c : k) :
    expansion S m (monomial n c) = c • (S.M m * S.M (S.B *ᵥ fun j => (n j : ℤ))) := by
  have h : monomial n c = c • basisMonomials ex k n := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [expansion_eq_constr, h, map_smul, Module.Basis.constr_basis]

/-- The expansion of a sum. -/
theorem expansion_add (P Q : MvPolynomial ex k) :
    expansion S m (P + Q) = expansion S m P + expansion S m Q := by
  simp only [expansion_eq_constr, map_add]

/-- **Cluster monomials of the seed itself.**  The monomials of a seed have the polynomial `1`. -/
theorem expansion_one : expansion S m 1 = S.M m := by
  rw [← C_1, C_apply, expansion_monomial]
  have h : (S.B *ᵥ fun j => (((0 : ex →₀ ℕ) j : ℕ) : ℤ)) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [h, S.M_zero, mul_one, one_smul]

/-- The exponents `B n` for the exchangeable index `i` alone. -/
theorem mulVec_single (i : ex) (a : ℕ) :
    (S.B *ᵥ fun j => ((Finsupp.single i a j : ℕ) : ℤ)) = (a : ℤ) • S.col i := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finsupp.single_apply, Cluster.QuantumSeed.col, mul_comm]

/-- **The exchange relation.**  The variable at `i` of the seed mutated at `i` is pointed at the
second exponent of the exchange relation, and its polynomial is `1 + v ^ d Y_i` for the entry `d` of
the compatible pair at `i`. -/
theorem exchange_eq_expansion {S S' : Cluster.QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S') :
    ∃ d : ℤ, 0 < d ∧ S'.M (Pi.single (i : ι) 1) =
      expansion S (S.eMinus i) (1 + monomial (Finsupp.single i 1) ((v ^ d : kˣ) : k)) := by
  obtain ⟨D, hD, hform⟩ := S.exists_form_col
  refine ⟨D i, hD i, ?_⟩
  have h1 : S.ePlus i = S.eMinus i + S.col i := by rw [← S.ePlus_sub_eMinus, add_sub_cancel]
  rw [expansion_add, expansion_one, expansion_monomial, mulVec_single, Nat.cast_one, one_smul,
    S.M_mul_M, hform, S.eMinus_self, ← Units.smul_def, smul_smul, ← zpow_add, neg_one_mul,
    add_neg_cancel, zpow_zero, one_smul, ← h1, add_comm]
  exact h.2.2.2

/-- The exchange matrix is injective, being one half of a compatible pair. -/
theorem eq_of_mulVec_eq {n n' : ex → ℤ} (h : S.B *ᵥ n = S.B *ᵥ n') : n = n' := by
  obtain ⟨D, hD, hc⟩ := S.compatible
  have key : ∀ (n : ex → ℤ) (l : ex), (S.Λ *ᵥ (S.B *ᵥ n)) l = D l * n l := fun n l => by
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, mulVec_diagonal]
    congr 1
    simp [Matrix.mulVec, dotProduct]
  funext l
  exact mul_left_cancel₀ (hD l).ne' (by rw [← key, h, key])

/-- The terms of an expansion are linearly independent. -/
theorem linearIndependent_terms : LinearIndependent k fun n : ex →₀ ℕ =>
    S.M m * S.M (S.B *ᵥ fun j => (n j : ℤ)) := by
  have h1 : Function.Injective fun n : ex →₀ ℕ => m + S.B *ᵥ fun j => (n j : ℤ) := fun n n' h =>
    Finsupp.ext fun j => by
      exact_mod_cast congrFun (eq_of_mulVec_eq S (add_left_cancel h)) j
  have h2 := (S.M_linearIndependent.comp _ h1).units_smul
    fun n : ex →₀ ℕ => v ^ S.form m (S.B *ᵥ fun j => (n j : ℤ))
  convert h2 using 1
  funext n
  exact S.M_mul_M _ _

/-- **The polynomial is determined.**  Different polynomials have different expansions. -/
theorem expansion_injective : Function.Injective (expansion S m) := by
  intro P Q h
  rw [expansion_eq_constr, expansion_eq_constr] at h
  have h1 := linearIndependent_terms S m
  rw [LinearIndependent] at h1
  refine (basisMonomials ex k).repr.injective (h1 ?_)
  rwa [Module.Basis.constr_apply, Module.Basis.constr_apply] at h

/-- **The leading coefficient is `1`.**  A multiple of a pointed element is pointed at the same
exponent only if it is the element itself. -/
theorem eq_one_of_isPointedAt_smul {f : F} {c : k} (hf : IsPointedAt S m f)
    (hc : IsPointedAt S m (c • f)) : c = 1 := by
  obtain ⟨P, hP, rfl⟩ := hf
  obtain ⟨Q, hQ, h⟩ := hc
  have h1 : expansion S m (c • P) = expansion S m Q := by
    rw [← h, expansion_eq_constr, expansion_eq_constr, map_smul]
  rw [← hQ, ← expansion_injective S m h1, coeff_smul, hP, smul_eq_mul, mul_one]

/-- The exponents of an expansion are those of its terms. -/
theorem expansion_mem_Mspan {P : MvPolynomial ex k} {C : Set (ι → ℤ)}
    (hC : ∀ n ∈ P.support, m + (S.B *ᵥ fun j => (n j : ℤ)) ∈ C) : expansion S m P ∈ S.Mspan C :=
  Submodule.sum_mem _ fun n hn => by
    rw [S.M_mul_M]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (S.M_mem_Mspan (hC n hn)))

/-- An element pointed at `m` contains the monomial of exponent `m`. -/
theorem mem_of_isPointedAt {f : F} (hf : IsPointedAt S m f) {C : Set (ι → ℤ)}
    (hC : f ∈ S.Mspan C) : m ∈ C := by
  obtain ⟨P, hP, rfl⟩ := hf
  by_contra hm
  have h1 : expansion S m P = S.M m + expansion S m (P - 1) := by
    rw [← expansion_one, ← expansion_add, add_sub_cancel]
  have h2 : expansion S m (P - 1) ∈ S.Mspan {m}ᶜ := expansion_mem_Mspan S m fun n hn h => by
    have h3 : S.B *ᵥ (fun j => (n j : ℤ)) = S.B *ᵥ 0 := by
      rw [mulVec_zero]
      exact add_eq_left.1 h
    have h4 : n = 0 := Finsupp.ext fun j => Nat.cast_eq_zero.1 (congrFun (eq_of_mulVec_eq S h3) j)
    rw [mem_support_iff, h4, coeff_sub, hP] at hn
    simp at hn
  have h3 : C ⊆ {m}ᶜ := fun α hα h => hm (Set.mem_singleton_iff.1 h ▸ hα)
  have h4 : S.M m ∈ S.Mspan {m}ᶜ := by
    rw [eq_sub_of_add_eq h1.symm]
    exact Submodule.sub_mem _ (S.Mspan_mono h3 hC) h2
  exact S.M_ne_zero m (S.Mspan_disjoint disjoint_compl_right
    (S.M_mem_Mspan (Set.mem_singleton m)) h4)

/-- **The exponent is determined.**  An element is pointed at one exponent at most. -/
theorem eq_of_isPointedAt {m' : ι → ℤ} {f : F} (h : IsPointedAt S m f) (h' : IsPointedAt S m' f) :
    m = m' := by
  have key : ∀ {m m' : ι → ℤ}, IsPointedAt S m f → IsPointedAt S m' f →
      ∃ n : ex →₀ ℕ, m = m' + S.B *ᵥ fun j => (n j : ℤ) := by
    rintro m m' h ⟨P, -, rfl⟩
    exact mem_of_isPointedAt S m h (C := {α | ∃ n : ex →₀ ℕ, α = m' + S.B *ᵥ fun j => (n j : ℤ)})
      (expansion_mem_Mspan S m' fun n _ => ⟨n, rfl⟩)
  obtain ⟨n, hn⟩ := key h h'
  obtain ⟨n', hn'⟩ := key h' h
  have h1 : S.B *ᵥ ((fun j => (n j : ℤ)) + fun j => (n' j : ℤ)) = S.B *ᵥ 0 := by
    rw [mulVec_add, mulVec_zero, ← add_eq_left (a := m'), ← add_assoc, ← hn]
    exact hn'.symm
  have h2 : (fun j => (n j : ℤ)) = 0 := by
    funext j
    have h3 := congrFun (eq_of_mulVec_eq S h1) j
    simp only [Pi.add_apply, Pi.zero_apply] at h3 ⊢
    omega
  rw [hn, h2, mulVec_zero, add_zero]

/-- **The classical case.**  In a commutative field, for the parameter `1`, the expansion is the
product of `z ^ m` and the value of the polynomial at the variables `z ^ (B e_j)`. -/
theorem expansion_eq_aeval {k : Type*} [CommRing k] {F : Type*} [Field F] [Algebra k F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    (S : Cluster.QuantumSeed (1 : kˣ) F ex) (m : ι → ℤ) (P : MvPolynomial ex k) :
    expansion S m P = S.M m * aeval (fun j => S.M (S.col j)) P := by
  have h1 : ∀ a b, S.M (a + b) = S.M a * S.M b := fun a b => by
    rw [S.M_mul_M, one_zpow, one_smul]
  have h2 : ∀ n : ex →₀ ℕ, S.M (S.B *ᵥ fun j => (n j : ℤ)) = ∏ j, S.M (S.col j) ^ n j := fun n => by
    let f : Multiplicative (ι → ℤ) →* F :=
      { toFun := fun a => S.M a.toAdd, map_one' := S.M_zero, map_mul' := fun a b => h1 _ _ }
    have h3 : (S.B *ᵥ fun j => (n j : ℤ)) = ∑ j, n j • S.col j := by
      ext l
      simp [Matrix.mulVec, dotProduct, Cluster.QuantumSeed.col, mul_comm]
    simp only [h3, S.M_pow]
    exact map_prod f (fun j => Multiplicative.ofAdd (n j • S.col j)) Finset.univ
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [h2, Algebra.smul_def, mul_left_comm]

end Published3.QuantumSeed.PointedTest

end
