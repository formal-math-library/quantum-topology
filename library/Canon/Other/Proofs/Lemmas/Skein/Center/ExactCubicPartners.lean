import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Partners in exact cubic relations

A curve `c` and a curve `δ` meeting it once satisfy `c²δ - (q + q⁻¹) cδc + δc² = a δ` for
`q = ζ²`. When they meet twice the same combination for `q = ζ⁴` agrees with `a δ` only up to a
term that commutes with `c`, and then `cδ - δc` is an exact partner, unless `ζ⁴ = 1`, when `1` is
one.
-/

noncomputable section

namespace Canon.Skein

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- A commutator with a member that commutes with the cubic combination up to `a δ` is an exact
partner. -/
theorem cubic_commutator {c δ : A} {s a : k}
    (h : Commute c (c * c * δ - s • (c * δ * c) + δ * c * c - a • δ)) :
    c * c * (c * δ - δ * c) - s • (c * (c * δ - δ * c) * c) + (c * δ - δ * c) * c * c =
      a • (c * δ - δ * c) := by
  have h' := sub_eq_zero.2 h.eq
  refine sub_eq_zero.1 (Eq.trans ?_ h')
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  abel

/-- Pairwise commuting members, each with a partner meeting it once or twice, have exact partners
in cubic relations with parameters `ζ²` and `ζ⁴`. -/
theorem exists_cubic_partners [Nontrivial A] {κ₁ κ₂ : Type*} (c δ : κ₁ ⊕ κ₂ → A) (ζ : k)
    (honce : ∀ i, δ (.inl i) ≠ 0 ∧ ∃ a : k,
      c (.inl i) * c (.inl i) * δ (.inl i) -
          (ζ ^ 2 + (ζ ^ 2)⁻¹) • (c (.inl i) * δ (.inl i) * c (.inl i)) +
        δ (.inl i) * c (.inl i) * c (.inl i) = a • δ (.inl i))
    (htwice : ∀ i, (ζ ^ 4 ≠ 1 → c (.inr i) * δ (.inr i) ≠ δ (.inr i) * c (.inr i)) ∧ ∃ a : k,
      Commute (c (.inr i)) (c (.inr i) * c (.inr i) * δ (.inr i) -
          (ζ ^ 4 + (ζ ^ 4)⁻¹) • (c (.inr i) * δ (.inr i) * c (.inr i)) +
        δ (.inr i) * c (.inr i) * c (.inr i) - a • δ (.inr i)))
    (hcomm : ∀ i j, i ≠ j → c i * δ j = δ j * c i) (hcc : ∀ i j, c i * c j = c j * c i) :
    ∃ (e : κ₁ ⊕ κ₂ → A) (a : κ₁ ⊕ κ₂ → k), (∀ i, e i ≠ 0) ∧
      (∀ i, c i * c i * e i -
          (Sum.elim (fun _ => ζ ^ 2) (fun _ => ζ ^ 4) i +
              (Sum.elim (fun _ => ζ ^ 2) (fun _ => ζ ^ 4) i)⁻¹) • (c i * e i * c i) +
        e i * c i * c i = a i • e i) ∧
      ∀ i j, i ≠ j → c i * e j = e j * c i := by
  classical
  choose hne a₁ ha₁ using honce
  choose hne₂ a₂ ha₂ using htwice
  refine ⟨Sum.elim (fun i => δ (.inl i))
      (fun i => if ζ ^ 4 = 1 then 1 else c (.inr i) * δ (.inr i) - δ (.inr i) * c (.inr i)),
    Sum.elim a₁ (fun i => if ζ ^ 4 = 1 then 0 else a₂ i), ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hne i
    · simp only [Sum.elim_inr]
      split_ifs with h
      · exact one_ne_zero
      · exact sub_ne_zero.2 (hne₂ i h)
  · rintro (i | i)
    · exact ha₁ i
    · simp only [Sum.elim_inr]
      split_ifs with h
      · rw [h, inv_one, zero_smul, mul_one, one_mul, add_smul, one_smul]
        noncomm_ring
      · exact cubic_commutator (ha₂ i)
  · rintro i (j | j) hij
    · exact hcomm i _ hij
    · simp only [Sum.elim_inr]
      split_ifs with h
      · rw [one_mul, mul_one]
      · rw [mul_sub, sub_mul, ← mul_assoc, hcc i, mul_assoc (c _) (c i), hcomm i _ hij,
          ← mul_assoc (c i) (δ _), hcomm i _ hij, mul_assoc (δ _) (c i), hcc i]
        simp only [mul_assoc]

end Canon.Skein

end
