import Canon.Topology.Knot.Braid.Garside
import Mathlib.Logic.Equiv.Fin.Rotate

namespace BraidGroup

variable {n : ℕ}

/-- Birman–Ko–Lee's index shift on band letters: `a_{ts} ↦ a_{(t+1)(s+1)}`, indices mod `n`
through `finRotate n`, the image pair re-sorted so that its first entry is the larger (so
`a_{n, s} ↦ a_{s+1, 1}` in the source's 1-indexing). Its inverse is the shift by `-1`, through
`(finRotate n).symm`, the source's `τ⁻¹(a_{ts}) = a_{(t-1)(s-1)}`. For `n = 2` it is the identity.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-band-letter-index-shift -/
def BandLetter.shift : BandLetter n ≃ BandLetter n where
  toFun a :=
    if h : finRotate n a.1.2 < finRotate n a.1.1 then ⟨(finRotate n a.1.1, finRotate n a.1.2), h⟩
    else ⟨(finRotate n a.1.2, finRotate n a.1.1),
      lt_of_le_of_ne (not_lt.mp h) ((finRotate n).injective.ne a.2.ne')⟩
  invFun a :=
    if h : (finRotate n).symm a.1.2 < (finRotate n).symm a.1.1 then
      ⟨((finRotate n).symm a.1.1, (finRotate n).symm a.1.2), h⟩
    else ⟨((finRotate n).symm a.1.2, (finRotate n).symm a.1.1),
      lt_of_le_of_ne (not_lt.mp h) ((finRotate n).symm.injective.ne a.2.ne')⟩
  left_inv := by
    rintro ⟨⟨t, s⟩, h⟩
    have h' : s < t := h
    by_cases h₁ : finRotate n s < finRotate n t
    · simp only [dif_pos h₁, Equiv.symm_apply_apply, dif_pos h']
    · simp only [dif_neg h₁, Equiv.symm_apply_apply, dif_neg (lt_asymm h')]
  right_inv := by
    rintro ⟨⟨t, s⟩, h⟩
    have h' : s < t := h
    by_cases h₁ : (finRotate n).symm s < (finRotate n).symm t
    · simp only [dif_pos h₁, Equiv.apply_symm_apply, dif_pos h']
    · simp only [dif_neg h₁, Equiv.apply_symm_apply, dif_neg (lt_asymm h')]

/-- The value of `finRotate n i`: `i + 1`, or `0` when `i = n - 1`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Lemma 2.3 (III) (subscripts mod `n`), p. 7.
Catalogue: qt-def-band-letter-index-shift -/
theorem val_finRotate_cases (i : Fin n) :
    ((i : ℕ) + 1 < n ∧ (finRotate n i : ℕ) = i + 1) ∨ ((i : ℕ) + 1 = n ∧ (finRotate n i : ℕ) = 0) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rcases eq_or_ne i (Fin.last m) with h | h
    · subst h
      right
      simp
    · left
      refine ⟨?_, coe_finRotate_of_ne_last h⟩
      have h' : (i : ℕ) ≠ m := fun e => h (Fin.ext e)
      have := i.isLt
      omega

/-- The shift of `a_{ts}` (0-indexed): `(t + 1, s + 1)` when `t + 1 < n`, and `(s + 1, 0)` when
`t = n - 1` (the wraparound).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-band-letter-index-shift -/
theorem BandLetter.val_shift (a : BandLetter n) :
    ((a.1.1 : ℕ) + 1 < n ∧ ((BandLetter.shift a).1.1 : ℕ) = a.1.1 + 1 ∧
        ((BandLetter.shift a).1.2 : ℕ) = a.1.2 + 1) ∨
      ((a.1.1 : ℕ) + 1 = n ∧ ((BandLetter.shift a).1.1 : ℕ) = a.1.2 + 1 ∧
        ((BandLetter.shift a).1.2 : ℕ) = 0) := by
  have ht := val_finRotate_cases a.1.1
  have hs := val_finRotate_cases a.1.2
  have hlt : (a.1.2 : ℕ) < a.1.1 := a.2
  simp only [BandLetter.shift, Equiv.coe_fn_mk]
  split_ifs with h
  · have h' : (finRotate n a.1.2 : ℕ) < finRotate n a.1.1 := h
    dsimp only
    omega
  · have h' : ¬ (finRotate n a.1.2 : ℕ) < finRotate n a.1.1 := h
    dsimp only
    omega

/-- The inverse shift of `a_{ts}` (0-indexed): `(t - 1, s - 1)` when `s ≠ 0`, and
`(n - 1, t - 1)` when `s = 0` (the wraparound), written additively.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-band-letter-index-shift -/
theorem BandLetter.val_shift_symm (a : BandLetter n) :
    ((a.1.2 : ℕ) ≠ 0 ∧ ((BandLetter.shift.symm a).1.1 : ℕ) + 1 = a.1.1 ∧
        ((BandLetter.shift.symm a).1.2 : ℕ) + 1 = a.1.2) ∨
      ((a.1.2 : ℕ) = 0 ∧ ((BandLetter.shift.symm a).1.1 : ℕ) + 1 = n ∧
        ((BandLetter.shift.symm a).1.2 : ℕ) + 1 = a.1.1) := by
  have ht := val_finRotate_cases ((finRotate n).symm a.1.1)
  have hs := val_finRotate_cases ((finRotate n).symm a.1.2)
  rw [Equiv.apply_symm_apply] at ht hs
  have hlt : (a.1.2 : ℕ) < a.1.1 := a.2
  simp only [BandLetter.shift, Equiv.coe_fn_symm_mk]
  split_ifs with h
  · have h' : ((finRotate n).symm a.1.2 : ℕ) < (finRotate n).symm a.1.1 := h
    dsimp only
    omega
  · have h' : ¬ ((finRotate n).symm a.1.2 : ℕ) < (finRotate n).symm a.1.1 := h
    dsimp only
    omega

/-- BKL's sign condition of (7) in linear form: for `s < t` and `q < r`,
`(t - r)(t - q)(s - r)(s - q) > 0` iff `t, s` both lie inside `(q, r)` or both outside `[q, r]`
(the pair `{t, s}` does not separate `{r, q}`, Remark 2.2).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (7) and Remark 2.2, p. 6.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
theorem bandCommute_sign_iff {t s r q : ℤ} (hst : s < t) (hqr : q < r) :
    0 < (t - r) * (t - q) * (s - r) * (s - q) ↔
      (q < t ∧ t < r ∧ q < s ∧ s < r) ∨ ((t < q ∨ r < t) ∧ (s < q ∨ r < s)) := by
  constructor
  · intro h
    simp only [mul_pos_iff, mul_neg_iff] at h
    omega
  · rw [mul_assoc ((t - r) * (t - q))]
    rintro (⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂⟩)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by omega) (by omega))
        (mul_neg_of_neg_of_pos (by omega) (by omega))
    · refine mul_pos ?_ ?_
      · rcases h₁ with h₁ | h₁
        · exact mul_pos_of_neg_of_neg (by omega) (by omega)
        · exact mul_pos (by omega) (by omega)
      · rcases h₂ with h₂ | h₂
        · exact mul_pos_of_neg_of_neg (by omega) (by omega)
        · exact mul_pos (by omega) (by omega)

/-- A relation between two-letter words gives an equation in `B_n^+`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, p. 6.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
theorem PositiveBraidMonoid.of_mul_of_eq {u v u' v' : BandLetter n}
    (h : BandRelation (FreeMonoid.of u * FreeMonoid.of v) (FreeMonoid.of u' * FreeMonoid.of v')) :
    PresentedMonoid.of BandRelation u * PresentedMonoid.of BandRelation v =
      PresentedMonoid.of BandRelation u' * PresentedMonoid.of BandRelation v' := by
  simp only [PresentedMonoid.of, ← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel h

/-- Relation (8) for three letters `u = a_{TS}`, `v = a_{SR}`, `w = a_{TR}` given by their indices:
`a_{TS} a_{SR} = a_{TR} a_{TS} = a_{SR} a_{TR}` in `B_n^+`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), p. 6.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
theorem PositiveBraidMonoid.of_mul_of_triple (u v w : BandLetter n) (h₁ : u.1.2 = v.1.1)
    (h₂ : w.1.1 = u.1.1) (h₃ : w.1.2 = v.1.2) :
    PresentedMonoid.of BandRelation u * PresentedMonoid.of BandRelation v =
        PresentedMonoid.of BandRelation w * PresentedMonoid.of BandRelation u ∧
      PresentedMonoid.of BandRelation w * PresentedMonoid.of BandRelation u =
        PresentedMonoid.of BandRelation v * PresentedMonoid.of BandRelation w := by
  obtain ⟨⟨T, S⟩, hTS⟩ := u
  obtain ⟨⟨S', R⟩, hSR⟩ := v
  obtain ⟨⟨T', R'⟩, hTR⟩ := w
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  exact ⟨of_mul_of_eq (.left _ _ _ _ _), of_mul_of_eq (.right _ _ _ _ _)⟩

/-- A rotation `x ↦ x - c` mod `n` of indices, with the image pair re-sorted, carries every
relation (7), (8) of `B_n^+` to an equation of `B_n^+`: the condition of (7) is invariant under
rotation, and at a wraparound the three relations of (8) are permuted among themselves.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relations (7), (8), and the prose preceding Theorem 2.4, pp. 6, 8.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
theorem PositiveBraidMonoid.lift_eq_of_rotate (f : BandLetter n → BandLetter n) (c : ℕ)
    (hf : ∀ a : BandLetter n,
      (c ≤ (a.1.2 : ℕ) ∧ ((f a).1.1 : ℕ) + c = a.1.1 ∧ ((f a).1.2 : ℕ) + c = a.1.2) ∨
      ((a.1.1 : ℕ) < c ∧ ((f a).1.1 : ℕ) + c = a.1.1 + n ∧ ((f a).1.2 : ℕ) + c = a.1.2 + n) ∨
      ((a.1.2 : ℕ) < c ∧ c ≤ (a.1.1 : ℕ) ∧ ((f a).1.1 : ℕ) + c = a.1.2 + n ∧
        ((f a).1.2 : ℕ) + c = a.1.1))
    (x y : FreeMonoid (BandLetter n)) (h : BandRelation x y) :
    FreeMonoid.lift (fun a => PresentedMonoid.of BandRelation (f a)) x =
      FreeMonoid.lift (fun a => PresentedMonoid.of BandRelation (f a)) y := by
  have key : ∀ a : BandLetter n, ((a.1.2 : ℕ) < a.1.1 ∧ (a.1.1 : ℕ) < n ∧
      ((f a).1.2 : ℕ) < (f a).1.1 ∧ ((f a).1.1 : ℕ) < n) :=
    fun a => ⟨a.2, a.1.1.isLt, (f a).2, (f a).1.1.isLt⟩
  have triple : ∀ (t s r : Fin n) (hts : s < t) (hsr : r < s),
      PresentedMonoid.of BandRelation (f ⟨(t, s), hts⟩) *
          PresentedMonoid.of BandRelation (f ⟨(s, r), hsr⟩) =
        PresentedMonoid.of BandRelation (f ⟨(t, r), hsr.trans hts⟩) *
          PresentedMonoid.of BandRelation (f ⟨(t, s), hts⟩) ∧
      PresentedMonoid.of BandRelation (f ⟨(t, r), hsr.trans hts⟩) *
          PresentedMonoid.of BandRelation (f ⟨(t, s), hts⟩) =
        PresentedMonoid.of BandRelation (f ⟨(s, r), hsr⟩) *
          PresentedMonoid.of BandRelation (f ⟨(t, r), hsr.trans hts⟩) := by
    intro t s r hts hsr
    have hA := key ⟨(t, s), hts⟩
    have hB := key ⟨(s, r), hsr⟩
    have hC := key ⟨(t, r), hsr.trans hts⟩
    have hA' := hf ⟨(t, s), hts⟩
    have hB' := hf ⟨(s, r), hsr⟩
    have hC' := hf ⟨(t, r), hsr.trans hts⟩
    dsimp only at hA hB hC hA' hB' hC'
    rcases (show (c ≤ (r : ℕ) ∨ (t : ℕ) < c) ∨ ((r : ℕ) < c ∧ c ≤ (s : ℕ)) ∨
        ((s : ℕ) < c ∧ c ≤ (t : ℕ)) by omega) with hc | hc | hc
    · exact PositiveBraidMonoid.of_mul_of_triple _ _ _ (Fin.ext (by omega)) (Fin.ext (by omega))
        (Fin.ext (by omega))
    · obtain ⟨k₁, k₂⟩ := PositiveBraidMonoid.of_mul_of_triple (f ⟨(t, r), hsr.trans hts⟩)
        (f ⟨(t, s), hts⟩) (f ⟨(s, r), hsr⟩) (Fin.ext (by omega)) (Fin.ext (by omega))
        (Fin.ext (by omega))
      exact ⟨(k₁.trans k₂).symm, k₁⟩
    · obtain ⟨k₁, k₂⟩ := PositiveBraidMonoid.of_mul_of_triple (f ⟨(s, r), hsr⟩)
        (f ⟨(t, r), hsr.trans hts⟩) (f ⟨(t, s), hts⟩) (Fin.ext (by omega)) (Fin.ext (by omega))
        (Fin.ext (by omega))
      exact ⟨k₂, (k₁.trans k₂).symm⟩
  cases h with
  | commute a b h =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    refine PositiveBraidMonoid.of_mul_of_eq (BandRelation.commute _ _ ?_)
    have ha := key a
    have hb := key b
    have ha' := hf a
    have hb' := hf b
    have h' := (bandCommute_sign_iff (by omega) (by omega)).mp h
    refine (bandCommute_sign_iff (by omega) (by omega)).mpr ?_
    omega
  | left t s r hts hsr =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    exact (triple t s r hts hsr).1
  | right t s r hts hsr =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    exact (triple t s r hts hsr).2
  | outer t s r hts hsr =>
    simp only [map_mul, FreeMonoid.lift_eval_of]
    exact (triple t s r hts hsr).1.trans (triple t s r hts hsr).2

/-- Birman–Ko–Lee's index-shifting automorphism `τ` of the positive braid monoid `B_n^+`:
`τ(a_{ts}) = a_{(t+1)(s+1)}`, indices mod `n`, induced by `BandLetter.shift`; its inverse is
induced by the inverse letter shift, `τ⁻¹(a_{ts}) = a_{(t-1)(s-1)}`. It is well defined because the
shift and its inverse carry relations (7), (8) to consequences of (7), (8)
(`PositiveBraidMonoid.lift_eq_of_rotate`). Not claimed: that `τ` is the restriction of
conjugation by `δ` on `B_n` (the map `B_n^+ → B_n` is not declared here).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
def PositiveBraidMonoid.shift : PositiveBraidMonoid n ≃* PositiveBraidMonoid n :=
  MonoidHom.toMulEquiv
    (PresentedMonoid.lift (fun a => PresentedMonoid.of BandRelation (BandLetter.shift a))
      (PositiveBraidMonoid.lift_eq_of_rotate BandLetter.shift (n - 1) fun a => by
        have := BandLetter.val_shift a
        have hlt : (a.1.2 : ℕ) < a.1.1 := a.2
        omega))
    (PresentedMonoid.lift (fun a => PresentedMonoid.of BandRelation (BandLetter.shift.symm a))
      (PositiveBraidMonoid.lift_eq_of_rotate BandLetter.shift.symm 1 fun a => by
        have := BandLetter.val_shift_symm a
        have hlt : (a.1.2 : ℕ) < a.1.1 := a.2
        have := a.1.1.isLt
        omega))
    (PresentedMonoid.ext _ fun a => by simp)
    (PresentedMonoid.ext _ fun a => by simp)

/-- `τ(a_{ts}) = a_{(t+1)(s+1)}` on generators.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
@[simp]
theorem PositiveBraidMonoid.shift_of (a : BandLetter n) :
    PositiveBraidMonoid.shift (PresentedMonoid.of BandRelation a) =
      PresentedMonoid.of BandRelation (BandLetter.shift a) :=
  rfl

/-- `τ⁻¹(a_{ts}) = a_{(t-1)(s-1)}` on generators.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4), p. 8.
Catalogue: qt-def-index-shift-of-positive-braid-monoid -/
@[simp]
theorem PositiveBraidMonoid.shift_symm_of (a : BandLetter n) :
    PositiveBraidMonoid.shift.symm (PresentedMonoid.of BandRelation a) =
      PresentedMonoid.of BandRelation (BandLetter.shift.symm a) :=
  rfl

end BraidGroup
