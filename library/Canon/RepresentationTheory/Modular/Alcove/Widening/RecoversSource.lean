import Canon.RepresentationTheory.Modular.Alcove.Sanity

namespace AlcoveSanity
open RootPairing

section ReadBack

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- On the source's regime `p > 0`: `β↑ν = ν + nβ` with `n` the smallest positive integer such
that `⟨ν + ρ, β^∨⟩ ≡ -n (mod p)`.
Catalogue: rt-def-wall-crossing-operation. -/
theorem wallCross_eq_add_least {p : ℕ} (hp : 0 < p) (β : ι) (ν : M) :
    ∃ n : ℤ, 0 < n ∧ (p : ℤ) ∣ b.shiftedPairing ν β + n ∧
      (∀ m : ℤ, 0 < m → (p : ℤ) ∣ b.shiftedPairing ν β + m → n ≤ m) ∧
      b.wallCross p β ν = ν + n • P.root β := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg (b.shiftedPairing ν β) hp'.ne'
  have h1 := Int.emod_lt_of_pos (b.shiftedPairing ν β) hp'
  have h2 := Int.emod_add_mul_ediv (b.shiftedPairing ν β) p
  refine ⟨p - b.shiftedPairing ν β % p, by omega,
    ⟨b.shiftedPairing ν β / p + 1, by linear_combination -h2⟩, fun m hm hdvd => ?_, rfl⟩
  obtain ⟨k, hk⟩ := hdvd
  have ht : 0 < k - b.shiftedPairing ν β / p := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

/-- Off the source's regime, at `p = 0`: the coefficient of `β` is `-⟨ν + ρ, β^∨⟩`, of either
sign, so `β↑ν = s_β·ν`.
Catalogue: rt-def-wall-crossing-operation. -/
theorem wallCross_zero_level (β : ι) (ν : M) :
    b.wallCross 0 β ν = ν - b.shiftedPairing ν β • P.root β := by
  rw [Base.wallCross, Nat.cast_zero, Int.emod_zero, zero_sub, neg_smul, sub_eq_add_neg]

end ReadBack

/-- Outside the source's `β ∈ R⁺`: for `SL₂` the negative index `β = -α` flips every hyperplane,
as `β = α` does (`s_{-α} = s_α`).
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
theorem flippedHyperplanes_sl2_neg : (sl2Base ℤ).flippedHyperplanes (-1) = Set.univ := by
  ext H
  simp only [Set.mem_univ, iff_true]
  show ¬ (sl2Base ℤ).IsPos _
  rw [sl2_reflectionPerm, (sl2Base_isPos_iff ℤ _).1 H.isPos]
  exact sl2Base_not_isPos_neg_one ℤ

/-- Off the source's regime and inputs, for `SL₂`: at `p = 0` the coefficient of `α` is `-1` at
`ν = 0` (`α↑0 = -2`) and `0` at `ν = -1`, where the source asks `n > 0`; at `p = 3` the index
`-α` (not positive) gives `0 + 1·(-α) = -2`, not `α↑0 = 4`.
Catalogue: rt-def-wall-crossing-operation. -/
theorem wallCross_sl2_off_regime : (sl2Base ℤ).wallCross 0 1 0 = -2 ∧
    (sl2Base ℤ).wallCross 0 1 (-1) = -1 ∧ (sl2Base ℤ).wallCross 3 (-1) 0 = -2 := by
  simp only [Base.wallCross, sl2_shiftedPairing, sl2_root]
  norm_num

/-- Outside the source's regular weights: on the walls `2` and `-1` of `W_3` for `SL₂`
(`⟨ν + ρ, α^∨⟩ ∈ 3ℤ`) `δ` takes the value of the alcove above the wall: `δ(2) = δ(4) = 1`,
`δ(-1) = δ(0) = 0`.
Catalogue: rt-def-length-function-regular-weights. -/
theorem alcoveLength_sl2_walls : (sl2Base ℤ).alcoveLength 3 2 = 1 ∧
    (sl2Base ℤ).alcoveLength 3 (-1) = 0 := by
  simp only [Base.alcoveLength, sl2Base_filter_isPos, Finset.sum_singleton, sl2_shiftedPairing]
  norm_num

/-- Outside the source's characteristic `p`: over `ℚ` the image of `ℤ` is `ℤ`, so `χ = ½·`
(`⟨α^∨, χ⟩ = 1/2`) is unramified, and `χ = 0` is not.
Catalogue: rt-def-unramified-weight. -/
theorem isUnramified_sl2_rat :
    (sl2Base ℤ).IsUnramified ((AddMonoidHom.mulLeft (1 / 2 : ℚ)).comp (Int.castAddHom ℚ)) ∧
      ¬ (sl2Base ℤ).IsUnramified (k := ℚ) 0 := by
  refine ⟨isUnramified_sl2_of_notMem _ ?_, fun h => ?_⟩
  · rintro ⟨n, hn⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, Int.cast_one,
      AddMonoidHom.coe_mulLeft, mul_one] at hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · rcases h 1 with h | h
    · simp [sl2_rhoPairing] at h
    · exact h ⟨0, by simp⟩

/-- On the source's real form `h*_ℝ`: for `SL₂` over `ℝ` the fundamental alcove is `(0, 1)`.
Catalogue: rt-def-fundamental-alcove. -/
theorem mem_fundamentalAlcove_sl2_real (x : ℝ) :
    x ∈ (sl2Base ℝ).fundamentalAlcove ↔ 0 < x ∧ x < 1 := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_coroot']
  simp

/-- Off the source's regime `p > 0`: at `p = 0` the tested point `(λ + ρ)/0` is `0`, which lies in
no alcove of `SL₂`, so `Alc_B` is empty (at `p = 3` it holds every alcove:
`parabolicAlcoves_sl2_bot`).
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
theorem parabolicAlcoves_sl2_zero_level : (sl2Base ℚ).parabolicAlcoves 0 latticeZ ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun A hA => ?_
  obtain ⟨n, rfl, l, -, -, hx⟩ := hA
  rw [Nat.cast_zero, inv_zero, zero_smul, mem_alcove_sl2] at hx
  have h1 : n 1 < 0 := by exact_mod_cast hx.1
  have h2 : -1 < n 1 := by exact_mod_cast (by linarith [hx.2] : (-1 : ℚ) < n 1)
  omega

end AlcoveSanity
