import Canon.Published3.Surface.DiamondCondition
import Canon.Lemmas.Links3.Surface.FlagCells
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases

/-!
# Tests for the diamond condition
-/

namespace Published3.DiamondConditionSanity

variable {Φ : Type*}

/-- **Two edges at a corner.** Between a vertex and a face at it there are exactly two edges, if the
corner has two different edges at all. -/
theorem ncard_edges_between (S : FlagSurface Φ) (h : S.HasDiamonds 1) (x : Φ)
    (hx : S.cellOf 1 x ≠ S.cellOf 1 (S.switch 1 x)) :
    {e | ∃ y, S.cellOf 0 y = S.cellOf 0 x ∧ S.cellOf 1 y = e ∧
      S.cellOf 2 y = S.cellOf 2 x}.ncard = 2 := by
  refine Eq.trans (congrArg Set.ncard ?_) (Set.ncard_pair hx)
  ext e
  constructor
  · rintro ⟨y, h0, rfl, h2⟩
    refine (h x y fun j hj => ?_).imp (congrArg _) (congrArg _)
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    exacts [h0.symm, h2.symm]
  · rintro (rfl | rfl)
    · exact ⟨x, rfl, rfl, rfl⟩
    · exact ⟨_, FlagSurface.cellOf_switch (by decide) x, rfl,
        FlagSurface.cellOf_switch (by decide) x⟩

/-- **Two cells between.**  If the condition holds for the cells of all dimensions then there are
exactly two cells of dimension `k` that make a flag with the two other cells of a flag `x`, unless
`k = 2` and the edge of `x` lies on the boundary. -/
theorem ncard_cells_between (S : FlagSurface Φ) (h : ∀ k, S.HasDiamonds k) (k : Fin 3) (x : Φ)
    (hx : S.switch k x ≠ x) :
    {c | ∃ y, (∀ j ≠ k, S.cellOf j y = S.cellOf j x) ∧ S.cellOf k y = c}.ncard = 2 := by
  have hset : {c | ∃ y, (∀ j ≠ k, S.cellOf j y = S.cellOf j x) ∧ S.cellOf k y = c} =
      {S.cellOf k x, S.cellOf k (S.switch k x)} := by
    ext c
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h k x y fun j hj => (hy j hj).symm).imp (congrArg _) (congrArg _)
    · rintro (rfl | rfl)
      · exact ⟨x, fun _ _ => rfl, rfl⟩
      · exact ⟨_, fun j hj => FlagSurface.cellOf_switch hj.symm x, rfl⟩
  rw [hset]
  refine Set.ncard_pair fun he => ?_
  -- otherwise `switch k x` has all cells of `x`, so it is each of the two other neighbours
  have hj : ∀ j, S.switch k x = S.switch j x := fun j => (h j x (S.switch k x) fun i _ => by
    rcases eq_or_ne k i with rfl | hi
    · exact he
    · exact (FlagSurface.cellOf_switch hi x).symm).resolve_left hx
  exact S.switch_two_ne x ((hj 2).symm.trans (hj 0))

/-- **No loops.**  The two ends of an edge are different vertices. -/
theorem cellOf_zero_switch_ne (S : FlagSurface Φ) (h : S.HasDiamonds 2) (x : Φ) :
    S.cellOf 0 (S.switch 0 x) ≠ S.cellOf 0 x := by
  intro h0
  have h1 : ∀ j ≠ 2, S.cellOf j x = S.cellOf j (S.switch 0 x) := fun j hj => by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [h0.symm, (FlagSurface.cellOf_switch (by decide) x).symm]
  exact (h x _ h1).elim (S.switch_zero_ne x) fun h => S.switch_two_ne x h.symm

/-- **No face on both sides.**  An edge inside the surface has different faces on its two sides. -/
theorem cellOf_two_switch_ne (S : FlagSurface Φ) (h : S.HasDiamonds 0) (x : Φ)
    (hx : S.switch 2 x ≠ x) : S.cellOf 2 (S.switch 2 x) ≠ S.cellOf 2 x := by
  intro h0
  have h1 : ∀ j ≠ 0, S.cellOf j x = S.cellOf j (S.switch 2 x) := fun j hj => by
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    exacts [(FlagSurface.cellOf_switch (by decide) x).symm, h0.symm]
  exact (h x _ h1).elim hx (S.switch_two_ne x)

/-- **Polygons.** A single polygon satisfies the diamond conditions if it has two sides or more, and
does not if it has one side, which is a loop. -/
theorem polygon (n : ℕ) [NeZero n] (S : FlagSurface (ZMod n × Bool))
    (h0 : ∀ i, S.switch 0 (i, false) = (i, true)) (h1 : ∀ i, S.switch 1 (i, true) = (i + 1, false))
    (h2 : ∀ x, S.switch 2 x = x) : (∀ k, S.HasDiamonds k) ↔ n ≠ 1 := by
  have h0' : ∀ i e, S.switch 0 (i, e) = (i, !e) := by
    rintro i (_ | _)
    · exact h0 i
    · rw [← h0, S.switch_switch]
      rfl
  have h1' : ∀ i, S.switch 1 (i, false) = (i - 1, true) := fun i => by
    rw [← S.switch_switch 1 (i - 1, true), h1, sub_add_cancel]
  let f : ZMod n × Bool → ZMod n := fun x => if x.2 then x.1 + 1 else x.1
  have hf : ∀ x y, S.cellOf 0 x = S.cellOf 0 y → f x = f y := fun x y =>
    FlagSurface.eq_of_cellOf_eq fun j hj x => by
      obtain ⟨i, e⟩ := x
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · cases e <;> simp [h1, h1', f]
      · rw [h2]
  have hg : ∀ x y, S.cellOf 1 x = S.cellOf 1 y → x.1 = y.1 := fun x y =>
    FlagSurface.eq_of_cellOf_eq fun j hj x => by
      obtain ⟨i, e⟩ := x
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · rw [h0']
      · rw [h2]
  constructor
  · rintro h rfl
    refine cellOf_zero_switch_ne S (h 2) (0, false) ?_
    rw [h0, ← FlagSurface.cellOf_switch (j := 1) (by decide), h1]
    rfl
  · rintro hn k ⟨i, e⟩ ⟨i', e'⟩ hxy
    have h10 : (1 : ZMod n) ≠ 0 := fun h => hn (by
      have : Subsingleton (ZMod n) := subsingleton_of_zero_eq_one h.symm
      exact (Nat.card_zmod n).symm.trans (Nat.card_of_subsingleton 0))
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · obtain rfl : i = i' := hg _ _ (hxy 1 (by decide))
      rw [h0']
      cases e <;> cases e' <;> simp
    · have h := hf _ _ (hxy 0 (by decide))
      cases e <;> cases e' <;> simp only [f, if_true, Bool.false_eq_true, if_false] at h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h1', h, add_sub_cancel_right])
      · exact Or.inr (by rw [h1, h])
      · exact Or.inl (by rw [add_right_cancel h])
    · obtain rfl : i = i' := hg _ _ (hxy 1 (by decide))
      have h := hf _ _ (hxy 0 (by decide))
      cases e <;> cases e' <;> simp [f, h10] at h ⊢

/-- There is such a polygon for every number of sides; so the digon satisfies the condition, and the
polygon with one side does not. -/
theorem exists_polygon (n : ℕ) [NeZero n] :
    ∃ S : FlagSurface (ZMod n × Bool), (∀ i, S.switch 0 (i, false) = (i, true)) ∧
      (∀ i, S.switch 1 (i, true) = (i + 1, false)) ∧ (∀ x, S.switch 2 x = x) ∧
      ((∀ k, S.HasDiamonds k) ↔ n ≠ 1) := by
  let r₀ : Equiv.Perm (ZMod n × Bool) := (Equiv.refl _).prodCongr Equiv.boolNot
  let r₁ : Equiv.Perm (ZMod n × Bool) :=
    { toFun := fun x => if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
      invFun := fun x => if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp }
  let S : FlagSurface (ZMod n × Bool) :=
    { switch := ![r₀, r₁, 1]
      switch_switch := by
        intro k
        fin_cases k
        · rintro ⟨d, b⟩
          simp [r₀]
        · rintro ⟨d, _ | _⟩ <;> simp [r₁]
        · rintro ⟨d, b⟩
          simp
      switch_comm := by rintro ⟨d, b⟩; simp
      switch_zero_ne := by rintro ⟨d, b⟩; simp [r₀]
      switch_one_ne := by rintro ⟨d, _ | _⟩ <;> simp [r₁]
      switch_two_ne := by rintro ⟨d, b⟩; simp [r₀] }
  exact ⟨S, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    polygon n S (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩

end Published3.DiamondConditionSanity
