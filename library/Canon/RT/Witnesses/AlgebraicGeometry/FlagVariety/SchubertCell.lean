import Canon.AlgebraicGeometry.FlagVariety.SchubertCell
import Mathlib.SetTheory.Cardinal.Order

namespace RT.Witnesses.AlgebraicGeometry.FlagVariety.SchubertCell

open CoxeterSystem

variable {ι W : Type*} [Group W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)

/-- A Bruhat relation `v ≤ w` is an equality or strictly raises the length. -/
theorem eq_or_length_lt_of_bruhatLE {v w : W} (h : cs.BruhatLE v w) :
    v = w ∨ cs.length v < cs.length w := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨t, -, -, hlt⟩ := hbc
    rcases ih with rfl | h
    · exact Or.inr hlt
    · exact Or.inr (h.trans hlt)

/-- For `Θ = ∅` the chosen representative of the coset of `v` is `v` itself. -/
theorem out_mk_empty (v : W) :
    (Quotient.mk (QuotientGroup.rightRel (cs.parabolicSubgroup ∅)) v).out = v := by
  have h := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out (s := QuotientGroup.rightRel (cs.parabolicSubgroup ∅)) v)
  simp only [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
    Subgroup.mem_bot, mul_inv_eq_one] at h
  exact h.symm

/-- The key of a coset `W_∅ w = {w}`: `(ℓ(w), w)` in `ℕ ×ₗ Cardinal`. -/
noncomputable def lengthKey (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup ∅))) :
    ℕ ×ₗ Cardinal :=
  toLex (cs.length C.out, embeddingToCardinal C.out)

theorem lengthKey_injective : Function.Injective (lengthKey cs) := by
  intro C D h
  have h2 := congrArg (fun p => (ofLex p).2) h
  simp only [lengthKey, ofLex_toLex] at h2
  rw [← Quotient.out_eq C, ← Quotient.out_eq D, embeddingToCardinal.injective h2]

/-- The length-then-tiebreak linear order on `W_∅\W`, for any Coxeter system: it is
Bruhat-compatible. -/
noncomputable def lengthOrder : cs.BruhatCompatibleOrder ∅ where
  order := LinearOrder.lift' (lengthKey cs) (lengthKey_injective cs)
  le_of_bruhatLE v w h := by
    show lengthKey cs _ ≤ lengthKey cs _
    simp only [lengthKey, out_mk_empty]
    rcases eq_or_length_lt_of_bruhatLE cs h with rfl | hlt
    · exact le_rfl
    · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)).le

/-- The Bruhat-compatible linear order on the cosets `W_∅\W = W` of the Weyl group `W = S₃` of
`SL₃` (Coxeter type `A₂`, two simple reflections, `m = 3`): the `B`-orbits on the full flag
variety of `SL₃`, ordered by dimension (length) with ties broken arbitrarily. -/
noncomputable def bruhatCompatibleOrderA₂ :
    (CoxeterMatrix.A 2).toCoxeterSystem.BruhatCompatibleOrder ∅ :=
  lengthOrder _

end RT.Witnesses.AlgebraicGeometry.FlagVariety.SchubertCell
