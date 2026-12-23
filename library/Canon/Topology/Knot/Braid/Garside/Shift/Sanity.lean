import Canon.Topology.Knot.Braid.Garside.Shift
import Mathlib.Data.Fintype.Perm

namespace BraidGroup

/-- `a₂₁ ∈ B_3^+` (0-indexed `(1, 0)`). -/
local notation "a₂₁" => (⟨(⟨1, by decide⟩, ⟨0, by decide⟩), by decide⟩ : BandLetter 3)
/-- `a₃₂ ∈ B_3^+` (0-indexed `(2, 1)`). -/
local notation "a₃₂" => (⟨(⟨2, by decide⟩, ⟨1, by decide⟩), by decide⟩ : BandLetter 3)
/-- `a₃₁ ∈ B_3^+` (0-indexed `(2, 0)`). -/
local notation "a₃₁" => (⟨(⟨2, by decide⟩, ⟨0, by decide⟩), by decide⟩ : BandLetter 3)

/-- `n = 3`: `τ(a₂₁) = a₃₂` (no wraparound). Fails for the shift by `-1`, which gives `a₃₁`, and
for the identity. -/
theorem BandLetter.shift_three_a₂₁ : BandLetter.shift a₂₁ = a₃₂ := by
  have h := BandLetter.val_shift a₂₁
  dsimp only at h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- `n = 3`: `τ(a₃₂) = a₃₁`, the wraparound: `(2, 1) ↦ (finRotate 2, finRotate 1) = (0, 2)`,
re-sorted to `(2, 0)` (the source's `a_{(3+1)(2+1)} = a_{13} = a_{31}`, indices mod 3). Fails for
a shift that fixes or drops the letters at `t = n - 1`, and for the shift by `-1` (`a₂₁`). -/
theorem BandLetter.shift_three_a₃₂ : BandLetter.shift a₃₂ = a₃₁ := by
  have h := BandLetter.val_shift a₃₂
  dsimp only at h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- `n = 3`: `τ⁻¹(a₂₁) = a₃₁`, the source's `τ⁻¹(a_{21}) = a_{10} = a_{13} = a_{31}` (mod 3). Fails
for an inverse built as the shift by `+1` (`a₃₂`). -/
theorem BandLetter.shift_symm_three_a₂₁ : BandLetter.shift.symm a₂₁ = a₃₁ := by
  have h := BandLetter.val_shift_symm a₂₁
  dsimp only at h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- Non-instance, `n = 3`: `τ(a₂₁) ≠ a₂₁`; the shift is not the identity. -/
theorem BandLetter.shift_three_ne : BandLetter.shift a₂₁ ≠ a₂₁ := by
  rw [BandLetter.shift_three_a₂₁]
  decide

/-- `n = 4`, the wraparound with `s ≠ 0`: `τ(a₄₂) = a₃₁` (0-indexed `(3, 1) ↦ (2, 0)`). Fails for a
wraparound that sends `(n - 1, s)` to `(s, 0)` or to `(n - 1, s + 1)`. -/
theorem BandLetter.shift_four_wrap :
    BandLetter.shift (⟨(⟨3, by decide⟩, ⟨1, by decide⟩), by decide⟩ : BandLetter 4) =
      ⟨(⟨2, by decide⟩, ⟨0, by decide⟩), by decide⟩ := by
  have h := BandLetter.val_shift (⟨(⟨3, by decide⟩, ⟨1, by decide⟩), by decide⟩ : BandLetter 4)
  dsimp only at h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- Degenerate case `n = 2`: the only band letter is `a₂₁`, and the shift is the identity. -/
theorem BandLetter.shift_two (a : BandLetter 2) : BandLetter.shift a = a := by
  have h := BandLetter.val_shift a
  have h₀ : (a.1.2 : ℕ) < a.1.1 := a.2
  have h₁ := a.1.1.isLt
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- `n = 3`: `τ³ = id` on band letters (conjugation by `δ³ = Δ²`, which is central). Fails for a
shift of order other than `3` on `B_3`'s letters, e.g. one that fixes `a₃₁`. -/
theorem BandLetter.shift_shift_shift_three (a : BandLetter 3) :
    BandLetter.shift (BandLetter.shift (BandLetter.shift a)) = a := by
  have h₁ := BandLetter.val_shift a
  have h₂ := BandLetter.val_shift (BandLetter.shift a)
  have h₃ := BandLetter.val_shift (BandLetter.shift (BandLetter.shift a))
  have h₀ : (a.1.2 : ℕ) < a.1.1 := a.2
  have hb := a.1.1.isLt
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Agreement with `finRotate`: the shift of `(t, s)` is `(finRotate t, finRotate s)` or, when
that pair is out of order, its swap. -/
theorem BandLetter.shift_eq_finRotate_or {n : ℕ} (a : BandLetter n) :
    ((BandLetter.shift a).1.1 = finRotate n a.1.1 ∧ (BandLetter.shift a).1.2 = finRotate n a.1.2) ∨
      ((BandLetter.shift a).1.1 = finRotate n a.1.2 ∧
        (BandLetter.shift a).1.2 = finRotate n a.1.1) := by
  simp only [BandLetter.shift, Equiv.coe_fn_mk]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The homomorphism `B_3^+ → S_3`, `a_{ts} ↦ (t s)` (a test object: it separates the letters). -/
def PositiveBraidMonoid.swapPermThree : PositiveBraidMonoid 3 →* Equiv.Perm (Fin 3) :=
  PresentedMonoid.lift (fun a => Equiv.swap a.1.1 a.1.2) (by
    intro x y h
    cases h with
    | commute a b h =>
      exfalso
      revert h
      obtain ⟨⟨t, s⟩, hts⟩ := a
      obtain ⟨⟨r, q⟩, hrq⟩ := b
      dsimp only
      revert t s r q
      decide
    | left t s r hts hsr =>
      simp only [map_mul, FreeMonoid.lift_eval_of]
      revert t s r
      decide
    | right t s r hts hsr =>
      simp only [map_mul, FreeMonoid.lift_eval_of]
      revert t s r
      decide
    | outer t s r hts hsr =>
      simp only [map_mul, FreeMonoid.lift_eval_of]
      revert t s r
      decide)

/-- `n = 3`: `τ(a₂₁) = a₃₂` in `B_3^+`. -/
theorem PositiveBraidMonoid.shift_three_of_a₂₁ :
    PositiveBraidMonoid.shift (PresentedMonoid.of BandRelation a₂₁) =
      PresentedMonoid.of BandRelation a₃₂ := by
  rw [PositiveBraidMonoid.shift_of, BandLetter.shift_three_a₂₁]

/-- `n = 3`: `τ⁻¹(a₂₁) = a₃₁` in `B_3^+`. -/
theorem PositiveBraidMonoid.shift_symm_three_of_a₂₁ :
    PositiveBraidMonoid.shift.symm (PresentedMonoid.of BandRelation a₂₁) =
      PresentedMonoid.of BandRelation a₃₁ := by
  rw [PositiveBraidMonoid.shift_symm_of, BandLetter.shift_symm_three_a₂₁]

/-- Non-instance, `n = 3`: `τ(a₂₁) ≠ a₂₁` in `B_3^+` (their images in `S_3` are `(2 1) ≠ (1 0)`);
fails for `τ` the identity automorphism. -/
theorem PositiveBraidMonoid.shift_three_of_ne :
    PositiveBraidMonoid.shift (PresentedMonoid.of BandRelation a₂₁) ≠
      PresentedMonoid.of BandRelation a₂₁ := by
  rw [PositiveBraidMonoid.shift_three_of_a₂₁]
  intro h
  have h' := congrArg PositiveBraidMonoid.swapPermThree h
  simp only [PositiveBraidMonoid.swapPermThree, PresentedMonoid.lift_of] at h'
  revert h'
  decide

/-- `n = 3`: `τ³ = id` on `B_3^+`. -/
theorem PositiveBraidMonoid.shift_shift_shift_three (x : PositiveBraidMonoid 3) :
    PositiveBraidMonoid.shift (PositiveBraidMonoid.shift (PositiveBraidMonoid.shift x)) = x := by
  have h : (PositiveBraidMonoid.shift (n := 3)).toMonoidHom.comp
      ((PositiveBraidMonoid.shift (n := 3)).toMonoidHom.comp
        (PositiveBraidMonoid.shift (n := 3)).toMonoidHom) = MonoidHom.id _ :=
    PresentedMonoid.ext _ fun a => by
      simp [BandLetter.shift_shift_shift_three]
  exact DFunLike.congr_fun h x

/-- Agreement with `PresentedMonoid.lift`: `τ` is induced on words by the letter shift,
`τ [w] = [FreeMonoid.map BandLetter.shift w]`. -/
theorem PositiveBraidMonoid.shift_mk {n : ℕ} (w : FreeMonoid (BandLetter n)) :
    PositiveBraidMonoid.shift (PresentedMonoid.mk BandRelation w) =
      PresentedMonoid.mk BandRelation (FreeMonoid.map BandLetter.shift w) := by
  have h : (PositiveBraidMonoid.shift (n := n)).toMonoidHom.comp (PresentedMonoid.mk BandRelation) =
      (PresentedMonoid.mk BandRelation).comp (FreeMonoid.map (BandLetter.shift (n := n))) :=
    FreeMonoid.hom_eq fun _ => rfl
  exact DFunLike.congr_fun h w

end BraidGroup

