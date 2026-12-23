import Canon.Published3.Braid.LoopExtension
import Canon.Lemmas.Braid.BandInvariants
import Mathlib.Tactic

/-!
# Tests of the braids that fix the first end

The formula of the action in the braid group on one strand more; the semidirect product is
isomorphic to the subgroup `B_{1,n}`, of index `n + 1`; small cases, and the comparison with the
loops of the last strand.
-/

namespace Published3.Braid.LoopExtensionSanity

open _root_.Braid BraidGroup SemidirectProduct

open FreeGroup (of)

variable {n : ℕ}

/-! ### The homomorphism into the braid group -/

/-- The free generator `x_j` goes to the pure braid of the strands `0` and `j + 1`. -/
theorem toBraid_of (j : Fin n) :
    LoopExtension.toBraid n (inl (of j)) = PureBraidGroup.A 0 j.succ := by
  rw [LoopExtension.toBraid, lift_inl, loopToBraid, FreeGroup.lift_apply_of]

/-- The generator `σ i` goes to `σ (i + 1)`. -/
theorem toBraid_σ (i : Fin (n - 1)) :
    LoopExtension.toBraid n (inr (σ i)) = σ ⟨i.val + 1, by omega⟩ := by
  rw [LoopExtension.toBraid, lift_inr, afterFirst, lift_σ]

/-- The formula of the action in the braid group: conjugation by a braid on the strands
`1, …, n` acts on the loops of the strand `0`. -/
theorem toBraid_conj (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    LoopExtension.toBraid n (inr β) * LoopExtension.toBraid n (inl x) *
      (LoopExtension.toBraid n (inr β))⁻¹ = LoopExtension.toBraid n (inl (loopAction n β x)) := by
  rw [← map_mul, ← map_inv, ← map_mul, inl_aut, map_inv]

/-- The loops of the strand `0` and those of the last strand are conjugate: the homomorphism is,
up to the conjugation that carries the last strand to the front, the one used for combing. -/
theorem toBraid_eq_conj (x : LoopExtension n) :
    LoopExtension.toBraid n x =
      (dualGarside (n + 1))⁻¹ * Combing.stabHom n ⟨x.left, x.right⟩ * dualGarside (n + 1) := by
  conv_lhs => rw [← inl_left_mul_inr_right x]
  rw [map_mul, LoopExtension.toBraid, lift_inl, lift_inr, loopToBraid_eq, afterFirst_eq,
    Combing.stabHom_apply]
  group

/-- The semidirect product embeds in the braid group on one strand more. -/
theorem toBraid_injective (n : ℕ) : Function.Injective (LoopExtension.toBraid n) := by
  intro x y h
  rw [toBraid_eq_conj, toBraid_eq_conj] at h
  have h1 := Combing.stabHom_injective n (mul_left_cancel (mul_right_cancel h))
  exact SemidirectProduct.ext (congrArg SemidirectProduct.left h1)
    (congrArg SemidirectProduct.right h1)

/-- A braid lies in `B_{1,n}` if its permutation fixes `0`. -/
theorem mem_fixingFirst {β : BraidGroup (n + 1)} :
    β ∈ fixingFirst n ↔ toPerm (n + 1) β 0 = 0 :=
  Iff.rfl

/-- The image of the semidirect product is `B_{1,n}`. -/
theorem range_toBraid (n : ℕ) : (LoopExtension.toBraid n).range = fixingFirst n := by
  have h0 : toPerm (n + 1) (dualGarside (n + 1)) 0 = Fin.last n :=
    toPerm_dualGarside_apply_zero n.succ_pos
  have h1 : (toPerm (n + 1) (dualGarside (n + 1)))⁻¹ (Fin.last n) = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq, h0]
  ext β
  rw [mem_fixingFirst]
  constructor
  · rintro ⟨x, rfl⟩
    rw [toBraid_eq_conj, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      h0, Combing.toPerm_stabHom_last, h1]
  · intro h
    obtain ⟨x, hx⟩ := Combing.exists_stabHom_eq
      (g := dualGarside (n + 1) * β * (dualGarside (n + 1))⁻¹) (by
        rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h, h0])
    refine ⟨⟨x.left, x.right⟩, ?_⟩
    rw [toBraid_eq_conj]
    change _ * Combing.stabHom n x * _ = β
    rw [hx]
    group

/-- The semidirect product is isomorphic to `B_{1,n}`. -/
noncomputable def equivFixingFirst (n : ℕ) : LoopExtension n ≃* fixingFirst n :=
  (MonoidHom.ofInjective (toBraid_injective n)).trans (MulEquiv.subgroupCongr (range_toBraid n))

/-- The extension `1 → F_n → B_{1,n} → B_n → 1`: pulling out the strand `0` maps `B_{1,n}` onto
`B_n`, the braids on the strands `1, …, n` form a section, and the kernel consists of the loops of
the strand `0`. -/
theorem exists_pullOut (n : ℕ) :
    ∃ p : fixingFirst n →* BraidGroup n,
      (∀ β (h : LoopExtension.toBraid n (inr β) ∈ fixingFirst n), p ⟨_, h⟩ = β) ∧
        ∀ g, p g = 1 ↔ ∃ x : FreeGroup (Fin n), (g : BraidGroup (n + 1)) =
          LoopExtension.toBraid n (inl x) := by
  have he (x : LoopExtension n) (h : LoopExtension.toBraid n x ∈ fixingFirst n) :
      (equivFixingFirst n).symm ⟨_, h⟩ = x :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  refine ⟨rightHom.comp (equivFixingFirst n).symm.toMonoidHom, fun β h => ?_, fun g => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he, rightHom_inr]
  · obtain ⟨x, rfl⟩ := (equivFixingFirst n).surjective g
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    constructor
    · intro h
      have h1 : x = inl x.left * inr x.right := (inl_left_mul_inr_right x).symm
      have h2 : x.right = 1 := h
      rw [h2, map_one, mul_one] at h1
      exact ⟨x.left, congrArg (LoopExtension.toBraid n) h1⟩
    · rintro ⟨y, h⟩
      rw [toBraid_injective n h, rightHom_inl]

/-- The subgroup `B_{1,n}` has index `n + 1` in the braid group on `n + 1` strands. -/
theorem index_fixingFirst (n : ℕ) : (fixingFirst n).index = n + 1 := by
  rw [fixingFirst, Subgroup.index_comap_of_surjective _ (toPerm_surjective (n + 1)),
    MulAction.index_stabilizer_of_transitive, Nat.card_fin]

/-! ### Small cases -/

/-- The generator `σ 0`, which moves the strand `0`, does not lie in `B_{1,n}`. -/
theorem σ_zero_not_mem : σ 0 ∉ fixingFirst 2 := by
  rw [mem_fixingFirst, toPerm_σ]
  decide

/-- The square of `σ 0` and the generator `σ 1` lie in `B_{1,2}`. -/
theorem mem_two : σ 0 ^ 2 ∈ fixingFirst 2 ∧ σ 1 ∈ fixingFirst 2 := by
  rw [mem_fixingFirst, mem_fixingFirst, map_pow, toPerm_σ, toPerm_σ]
  decide

/-- On two strands the free generators `x_0`, `x_1` go to `σ 0 ^ 2` and `σ 1 * σ 0 ^ 2 * σ 1⁻¹`. -/
theorem toBraid_two :
    LoopExtension.toBraid 2 (inl (of 0)) = σ 0 ^ 2 ∧
      LoopExtension.toBraid 2 (inl (of 1)) = σ 1 * σ 0 ^ 2 * (σ 1)⁻¹ := by
  rw [toBraid_of, toBraid_of]
  refine ⟨PureBraidGroup.A_adjacent (n := 3) 0, ?_⟩
  have h := PureBraidGroup.A_succ_right (n := 3) (s := 0) (t := 1) (by decide) (by decide)
  have h1 : PureBraidGroup.A (0 : Fin 3) 1 = σ 0 ^ 2 := PureBraidGroup.A_adjacent (n := 3) 0
  rw [h1] at h
  exact h

end Published3.Braid.LoopExtensionSanity
