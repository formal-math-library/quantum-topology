import Canon.Algebra.Homology.DerivedCategory.Filtered

open FilteredDerivedCategory

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.Filtered

/-- `n ↦ n + p` on `ℤ̄ = ℤ ∪ {±∞}`, fixing `±∞`. -/
def shiftFun (p : ℤ) : WithBot (WithTop ℤ) → WithBot (WithTop ℤ) :=
  WithBot.map (WithTop.map (· + p))

/-- The shift by `p`, as a monotone map of `ℤ̄`. -/
def shiftOrderHom (p : ℤ) : WithBot (WithTop ℤ) →o WithBot (WithTop ℤ) where
  toFun := shiftFun p
  monotone' := by
    intro a b hab
    induction a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      induction b using WithBot.recBotCoe with
      | bot => exact absurd hab (WithBot.not_coe_le_bot _)
      | coe b =>
        refine WithBot.coe_le_coe.2 ?_
        have hab := WithBot.coe_le_coe.1 hab
        induction b using WithTop.recTopCoe with
        | top => exact le_top
        | coe b =>
          induction a using WithTop.recTopCoe with
          | top => exact absurd hab (WithTop.not_top_le_coe _)
          | coe a =>
            have := WithTop.coe_le_coe.1 hab
            exact WithTop.coe_le_coe.2 (by dsimp only; omega)

/-- The shift reindexing `φ(n) = n + p`, `φ(±∞) = ±∞` of BBD (3.1.2.6): `[φ](K, F) = (K, F[p])`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.6), pdf p. 78. -/
def shift (p : ℤ) : Reindexing where
  toOrderHom := shiftOrderHom p
  continuous_bot := fun c hc ↦ by
    induction c using WithBot.recBotCoe with
    | bot => exact (not_lt_bot hc).elim
    | coe c =>
      induction c using WithTop.recTopCoe with
      | top => exact ⟨0, WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)⟩
      | coe k =>
        exact ⟨k - p - 1, WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by dsimp only; omega))⟩
  continuous_top := fun c hc ↦ by
    induction c using WithBot.recBotCoe with
    | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
    | coe c =>
      induction c using WithTop.recTopCoe with
      | top => exact (lt_irrefl _ hc).elim
      | coe k =>
        exact ⟨k - p + 1, WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by dsimp only; omega))⟩

/-- The shift reindexing by one, `φ(n) = n + 1`, `φ(±∞) = ±∞`, whose `[φ]` is the filtration
shift `(K, F) ↦ (K, F[1])` of BBD (3.1.2.6).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.6), pdf p. 78. -/
def shiftOne : Reindexing := shift 1

/-- The shift by one is not the identity: it sends `0` to `1`. -/
theorem shiftOne_zero :
    shiftOne.toOrderHom ((0 : ℤ) : WithTop ℤ) = (((1 : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) :=
  rfl

end RT.Witnesses.Algebra.Homology.DerivedCategory.Filtered
