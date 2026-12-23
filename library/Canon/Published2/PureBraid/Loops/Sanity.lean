/-
Tests for the free subgroup of the last strand and for the conjugates of squares of generators.
-/
import Canon.Lemmas.Braid.PureGenerators
import Canon.Published2.PureBraid.Combing
import Canon.Published2.PureBraid.Loops

/-!
# Tests for `Published2.PureBraid.lastStrandHom` and `Published2.PureBraid.conjSquare`
-/

namespace Published2.PureBraid.LoopsSanity

open Braid

variable {n : ℕ}

/-- The letter `x_k` goes to the full twist of the strand `k` and the last strand. -/
theorem lastStrandHom_of (k : Fin n) :
    (lastStrandHom n (.of k) : BraidGroup (n + 1)) =
      PureBraidGroup.A k.castSucc (Fin.last n) := by
  rw [lastStrandHom, FreeGroup.lift_apply_of]

/-- The homomorphism is the inclusion of the free factor in Artin's combing of the pure braid
group. -/
theorem combingEquiv_lastStrandHom (x : FreeGroup (Fin n)) :
    combingEquiv n (lastStrandHom n x) = SemidirectProduct.inl x := by
  have h : (combingEquiv n).symm.toMonoidHom.comp SemidirectProduct.inl = lastStrandHom n :=
    FreeGroup.ext_hom _ _ fun k => Subtype.ext ((combing_symm_inl_of n k).trans
      (lastStrandHom_of k).symm)
  rw [← h]
  exact (combingEquiv n).apply_symm_apply _

/-- The full twists of the last strand with the others are free generators. -/
theorem lastStrandHom_injective : Function.Injective (lastStrandHom n) := fun x y h =>
  SemidirectProduct.inl_injective ((combingEquiv_lastStrandHom x).symm.trans
    ((congrArg _ h).trans (combingEquiv_lastStrandHom y)))

/-- A pure braid lies in the free subgroup if and only if it becomes trivial when the last strand
is forgotten. -/
theorem mem_range_lastStrandHom (β : ↥(PureBraidGroup (n + 1))) :
    β ∈ (lastStrandHom n).range ↔ (combingEquiv n β).right = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [combingEquiv_lastStrandHom]
    rfl
  · refine fun h => ⟨(combingEquiv n β).left, (combingEquiv n).injective ?_⟩
    rw [combingEquiv_lastStrandHom]
    exact SemidirectProduct.ext rfl h.symm

/-- A braid with a straight strand added lies in the free subgroup only if it is trivial. -/
theorem inclSucc_mem_range (β : ↥(PureBraidGroup n)) :
    PureBraidGroup.inclSucc n β ∈ (lastStrandHom n).range ↔ β = 1 := by
  have h : SemidirectProduct.inr β = combingEquiv n (PureBraidGroup.inclSucc n β) :=
    (combingEquiv n).symm_apply_eq.1 (Subtype.ext (combing_symm_inr n β))
  rw [mem_range_lastStrandHom, ← h, SemidirectProduct.right_inr]

/-- The braid `A_{s, t}` is of the form `u σ_i² u⁻¹`. -/
theorem exists_conjSquare_eq_A {s t : Fin n} (h : s < t) :
    ∃ (u : BraidGroup n) (i : Fin (n - 1)), PureBraidGroup.A s t = conjSquare u i :=
  ⟨_, _, PureBraidGroup.A_of_lt h⟩

/-- For `u = 1` it is the square of the generator. -/
theorem conjSquare_one (i : Fin (n - 1)) :
    (conjSquare 1 i : BraidGroup n) = BraidGroup.σ i ^ 2 := by
  simp [conjSquare]

/-- Conjugation by a braid changes `u`. -/
theorem conj_conjSquare (v u : BraidGroup n) (i : Fin (n - 1)) :
    v * conjSquare u i * v⁻¹ = conjSquare (v * u) i := by
  simp [conjSquare, mul_assoc]

/-- The braids `u σ_i² u⁻¹` generate the pure braid group. -/
theorem closure_conjSquare :
    Subgroup.closure {β | ∃ (u : BraidGroup n) (i : Fin (n - 1)), β = conjSquare u i} = ⊤ := by
  refine Subgroup.map_injective (PureBraidGroup n).subtype_injective ?_
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine le_antisymm (Subgroup.closure_le _ |>.2 ?_) ?_
  · rintro _ ⟨β, -, rfl⟩
    exact β.2
  · refine (PureBraidGroup.closure_A_of_lt n).ge.trans (Subgroup.closure_mono ?_)
    rintro _ ⟨s, t, h, rfl⟩
    obtain ⟨u, i, hu⟩ := exists_conjSquare_eq_A h
    exact ⟨_, ⟨u, i, rfl⟩, hu.symm⟩

/-- The exponent sum is `2`, so none of these braids is trivial. -/
theorem exponentSum_conjSquare (u : BraidGroup n) (i : Fin (n - 1)) :
    BraidGroup.exponentSum n (conjSquare u i) = Multiplicative.ofAdd 2 := by
  simp only [conjSquare, map_mul, map_inv, map_pow, BraidGroup.exponentSum, BraidGroup.lift_σ]
  rw [mul_comm, inv_mul_cancel_left]
  rfl

end Published2.PureBraid.LoopsSanity
