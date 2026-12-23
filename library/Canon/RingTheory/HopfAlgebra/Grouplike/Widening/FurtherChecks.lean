import Mathlib.RingTheory.Coalgebra.GroupLike

namespace GroupLikeAgreement

open TensorProduct

/-- Over a field `k`, an element `x` of a `k`-coalgebra satisfies Mathlib's `IsGroupLikeElem`
(`ε x = 1` and `Δ x = x ⊗ x`) exactly when it satisfies the printed definition: `x ≠ 0` and
`Δ x = x ⊗ x`. The counit condition follows from the counit axiom `(ε ⊗ id) (Δ x) = 1 ⊗ x`,
which gives `ε x • x = x`, hence `ε x = 1` since `x ≠ 0` and `k` is a field.
Width: Mathlib's predicate is stated over any commutative semiring; the printed one over a field.
Over a ring with zero divisors the two can part (over the zero ring `0` is group-like for Mathlib
and not for the printed definition); over a field they are one.
Catalogue: qt-def-grouplike-element. -/
theorem isGroupLikeElem_iff_ne_zero {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] (x : C) :
    IsGroupLikeElem k x ↔ x ≠ 0 ∧ Coalgebra.comul (R := k) x = x ⊗ₜ[k] x := by
  refine ⟨fun h => ⟨h.ne_zero, h.comul_eq_tmul_self⟩, fun ⟨h0, hc⟩ => ⟨?_, hc⟩⟩
  have h1 := Coalgebra.rTensor_counit_comul (R := k) x
  rw [hc, LinearMap.rTensor_tmul] at h1
  have h2 := congrArg (TensorProduct.lid k C) h1
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h2
  have h3 : (Coalgebra.counit (R := k) x - 1) • x = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h0)

/-- Over a field `k`, an element `x` of a `k`-coalgebra lies in Mathlib's type `GroupLike k C`
of group-like elements exactly when it is nonzero and `Δ x = x ⊗ x`, as in the printed
definition (Mathlib's structure asks `ε x = 1` in place of `x ≠ 0`).
Width: `GroupLike R C` is defined over any commutative semiring `R`; the agreement is stated over
a field, where the two conditions are one; membership is read as lying in the image of the
coercion `GroupLike k C → C`, which is injective.
Catalogue: qt-def-grouplike-element. -/
theorem mem_groupLike_iff_ne_zero {k C} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    (x : C) :
    (∃ g : GroupLike k C, (g : C) = x) ↔ x ≠ 0 ∧ Coalgebra.comul (R := k) x = x ⊗ₜ[k] x := by
  rw [← isGroupLikeElem_iff_ne_zero]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.isGroupLikeElem_val, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end GroupLikeAgreement
