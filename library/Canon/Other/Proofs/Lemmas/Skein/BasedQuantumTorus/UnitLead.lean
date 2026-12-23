import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Pi

/-!
# Products of elements with unit leading coefficients

An element of a quantum torus has the unit lead `m` if its coefficient at `m` is a unit and all
its exponents are at most `m` componentwise. Unit leads add up under products.
-/

noncomputable section

namespace Canon.BasedQuantumTorus

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {u : Rˣ} {L : Matrix ι ι ℤ}

/-- The coefficient of `x` at `m` is a unit and no exponent of `x` is above `m` at any index. -/
def HasUnitLead (x : BasedQuantumTorus u L) (m : ι → ℤ) : Prop :=
  IsUnit ((basis u L).repr x m) ∧ ∀ a, (basis u L).repr x a ≠ 0 → a ≤ m

/-- A unit multiple keeps a unit lead. -/
theorem HasUnitLead.smul {x : BasedQuantumTorus u L} {m : ι → ℤ} (h : HasUnitLead x m) {c : R}
    (hc : IsUnit c) : HasUnitLead (c • x) m := by
  refine ⟨by simpa using hc.mul h.1, fun a ha => h.2 a fun h0 => ha ?_⟩
  simp [h0]

/-- An element has one unit lead. -/
theorem HasUnitLead.eq [Nontrivial R] {x : BasedQuantumTorus u L} {m n : ι → ℤ}
    (h : HasUnitLead x m) (h' : HasUnitLead x n) : m = n :=
  le_antisymm (h'.2 m h.1.ne_zero) (h.2 n h'.1.ne_zero)

/-- Unit leads add up under products. -/
theorem HasUnitLead.mul {x y : BasedQuantumTorus u L} {m n : ι → ℤ} (h : HasUnitLead x m)
    (h' : HasUnitLead y n) : HasUnitLead (x * y) (m + n) := by
  obtain ⟨hx, hxle⟩ := h
  obtain ⟨hy, hyle⟩ := h'
  classical
  have key : ∀ a, (basis u L).repr (x * y) a =
      ∑ p ∈ ((basis u L).repr x).support ×ˢ ((basis u L).repr y).support,
        if p.1 + p.2 = a then (basis u L).repr x p.1 * (basis u L).repr y p.2 *
          ((u ^ (p.1 ⬝ᵥ L.mulVec p.2) : Rˣ) : R) else 0 := fun a => by
    conv_lhs => rw [← (basis u L).linearCombination_repr x, ← (basis u L).linearCombination_repr y]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
      smul_mul_smul_comm, basis_apply, monomial_mul_monomial, smul_smul, map_sum, map_smul,
      basis_repr_monomial, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_product]
    exact Finset.sum_comm
  refine ⟨?_, fun a ha => ?_⟩
  · rw [key, Finset.sum_eq_single (m, n)]
    · rw [if_pos rfl]
      exact (hx.mul hy).mul (Units.isUnit _)
    · intro p hp hne
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
      refine if_neg fun h => hne ?_
      have h₁ := hxle _ (Finsupp.mem_support_iff.1 h₁)
      have h₂ := hyle _ (Finsupp.mem_support_iff.1 h₂)
      obtain ⟨e₁, e₂⟩ := (add_eq_add_iff_eq_and_eq h₁ h₂).1 h
      exact Prod.ext e₁ e₂
    · intro h
      rw [if_pos rfl]
      rcases not_and_or.1 (fun h' => h (Finset.mem_product.2 h')) with h' | h' <;>
        simp [Finsupp.notMem_support_iff.1 h']
  · rw [key] at ha
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    split_ifs at hne with h
    · exact h ▸ add_le_add (hxle _ (Finsupp.mem_support_iff.1 h₁))
        (hyle _ (Finsupp.mem_support_iff.1 h₂))
    · exact absurd rfl hne

end Canon.BasedQuantumTorus
