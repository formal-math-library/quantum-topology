/-
Tests for the partial order on the monomials of q-characters.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Published2.MonomialOrder
import Canon.QuantumGroup.QuantumAffineMonomialOrder
import Canon.QuantumGroup.QuantumAffineQCharacter.Sanity
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Tests for the partial order on the monomials of q-characters

It is reflexive and transitive, and antisymmetric for a Cartan datum of finite type.  On the
weights of the monomials it induces the order given by the simple roots.  For `sl(2)` the two
monomials of the fundamental module are comparable, while `1` and `Y_a` are not.  The strict order
belonging to it is the one along which the algorithm for q-characters can run.
-/

namespace Published2.MonomialOrder.Sanity

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {m m' m'' : I × ℂˣ →₀ ℤ}

/-- The order is reflexive. -/
theorem isBelow_refl (m : I × ℂˣ →₀ ℤ) : IsBelow C q m m := by
  rw [IsBelow, sub_self]
  exact zero_mem _

/-- The order is transitive. -/
theorem isBelow_trans (h : IsBelow C q m m') (h' : IsBelow C q m' m'') : IsBelow C q m m'' := by
  rw [IsBelow, ← sub_add_sub_cancel m'' m' m]
  exact add_mem h' h

/-- The product with a monomial `A_{i,a}` is above. -/
theorem isBelow_add_aExponent (i : I) (a : ℂˣ) : IsBelow C q m (m + aExponent C q i a) := by
  rw [IsBelow, add_sub_cancel_left]
  exact AddSubmonoid.subset_closure ⟨(i, a), rfl⟩

/-- The order is compatible with products. -/
theorem isBelow_add_right (h : IsBelow C q m m') (n : I × ℂˣ →₀ ℤ) :
    IsBelow C q (m + n) (m' + n) := by
  rwa [IsBelow, add_sub_add_right_eq_sub]

/-- The strict order belonging to it is `QuantumAffine.IsAProductBelow`. -/
theorem isAProductBelow_iff : IsAProductBelow C q m m' ↔ IsBelow C q m m' ∧ m ≠ m' := by
  rw [and_comm, IsBelow, AddSubmonoid.mem_closure_range_iff]
  exact and_congr_right fun _ => exists_congr fun β => by
    rw [sub_eq_iff_eq_add', eq_comm, aProduct]

/-- A product of monomials `A_{i,a}` has the weight `∑ n_i α_i` with `n_i ≥ 0`, and `n = 0` only for
the empty product. -/
theorem exists_weight {x : I × ℂˣ →₀ ℤ}
    (hx : x ∈ AddSubmonoid.closure (Set.range fun y : I × ℂˣ => aExponent C q y.1 y.2)) :
    ∃ n : I → ℕ, (∀ j, Finsupp.mapDomain Prod.fst x j = ∑ i, C.cartan j i * n i) ∧
      (n = 0 → x = 0) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j => ?_, fun h => absurd (congrFun h i) (by simp)⟩
    rw [QuantumAffineQCharacterSanity.aExponent_weight, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  | zero => exact ⟨0, fun j => by simp, fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hn'⟩ := hx
    obtain ⟨k, hk, hk'⟩ := hy
    refine ⟨n + k, fun j => ?_, fun h => ?_⟩
    · rw [Finsupp.mapDomain_add, Finsupp.add_apply, hn, hk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
    · have h0 : ∀ i, n i = 0 ∧ k i = 0 := fun i => by
        have := congrFun h i
        simpa using this
      rw [hn' (funext fun i => (h0 i).1), hk' (funext fun i => (h0 i).2), add_zero]

/-- If `m` is below `m'`, the weight of `m'` is that of `m` plus a sum of simple roots. -/
theorem exists_weight_of_isBelow (h : IsBelow C q m m') :
    ∃ n : I → ℕ, ∀ j, Finsupp.mapDomain Prod.fst m' j =
      Finsupp.mapDomain Prod.fst m j + ∑ i, C.cartan j i * n i := by
  obtain ⟨n, hn, -⟩ := exists_weight h
  refine ⟨n, fun j => ?_⟩
  rw [← hn, ← Finsupp.add_apply, ← Finsupp.mapDomain_add, add_sub_cancel]

/-- In finite type the order is antisymmetric. -/
theorem isBelow_antisymm (hC : C.IsFiniteType) (h : IsBelow C q m m') (h' : IsBelow C q m' m) :
    m = m' := by
  obtain ⟨n, hn, hn'⟩ := exists_weight h
  obtain ⟨k, hk, -⟩ := exists_weight h'
  have h0 : C.cartan.mulVec (fun i => ((n i + k i : ℕ) : ℤ)) = 0 := by
    funext j
    have e : Finsupp.mapDomain Prod.fst (m' - m) j + Finsupp.mapDomain Prod.fst (m - m') j = 0 := by
      rw [← Finsupp.add_apply, ← Finsupp.mapDomain_add, sub_add_sub_cancel, sub_self,
        Finsupp.mapDomain_zero, Finsupp.zero_apply]
    rw [hn, hk, ← Finset.sum_add_distrib] at e
    rw [Pi.zero_apply, ← e]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero hC.det_cartan_pos.ne' h0
  have h2 : n = 0 := funext fun i => by
    have := congrFun h1 i
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this ⊢
    omega
  exact (sub_eq_zero.1 (hn' h2)).symm

/-- For `sl(2)` the lowest monomial `Y_{a q²}⁻¹` of the fundamental module is below the highest one,
`Y_a`. -/
theorem isBelow_fundamental (q a : ℂˣ) : IsBelow (CartanDatum.typeA 1) q
    (-Finsupp.single (0, a * q ^ 2) 1) (Finsupp.single (0, a) 1) := by
  have h := isBelow_add_aExponent (C := CartanDatum.typeA 1) (q := q)
    (m := -Finsupp.single (0, a * q ^ 2) 1) 0 (a * q)
  rwa [QuantumAffineQCharacterSanity.aExponent_slTwo, mul_inv_cancel_right, mul_assoc a q q,
    ← pow_two, neg_add_eq_sub, add_sub_cancel_right] at h

/-- For `sl(2)` the monomials `1` and `Y_a` are not comparable. -/
theorem not_isBelow_single (q a : ℂˣ) :
    ¬ IsBelow (CartanDatum.typeA 1) q 0 (Finsupp.single (0, a) 1) ∧
      ¬ IsBelow (CartanDatum.typeA 1) q (Finsupp.single (0, a) 1) 0 := by
  have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := (CartanDatum.typeA 1).cartan_diag 0
  constructor <;> intro h <;> obtain ⟨n, hn⟩ := exists_weight_of_isBelow h <;>
    · have := hn 0
      simp only [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, Finsupp.single_eq_same,
        Finsupp.zero_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hc]
        at this
      omega

end Published2.MonomialOrder.Sanity
