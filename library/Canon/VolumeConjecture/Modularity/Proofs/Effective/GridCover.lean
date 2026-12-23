import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneProgram

/-!
# Covers of boxes of grid steps by halving

A test holds on a cover of a box when it holds on the pieces of some subdivision by halving at a
widest side.  The recursions are raw recursors on natural numbers and lists, for the kernel.

## Main definitions

* `VolumeConjecture.ModularityAux.GridBox.covers`: the cover.

## Main results

* `GridBox.exists_of_covers`: every point of a covered box lies in a piece that passes the test.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

namespace GridBox

/-- The largest width of the sides. -/
noncomputable def maxWidth (b : GridBox) : ℕ :=
  List.rec 0 (fun (I : ℕ × ℕ) _ m => natMax (Nat.sub I.2 I.1) m) b

/-- The box with its first side of width at least `w` halved, handed on computed. -/
noncomputable def halve {α : Type} (upper : Bool) (w : ℕ) (b : GridBox) : (GridBox → α) → α :=
  List.rec (fun k => k []) (fun I rest ih k =>
    natForce I.1 fun l => natForce I.2 fun h =>
    Bool.rec
      (ih fun r => k ((l, h) :: r))
      (natForce (Nat.div (Nat.add l h) 2) fun m =>
        k (Bool.rec ((l, m) :: rest) ((m, h) :: rest) upper))
      (Nat.ble w (Nat.sub h l))) b

/-- The test holds on the pieces of some subdivision by halving. -/
noncomputable def covers (T : GridBox → Bool) : ℕ → GridBox → Bool :=
  fun fuel => Nat.rec T (fun _ ih b => T b || natForce (maxWidth b) fun w =>
    Nat.ble 2 w && (halve false w b ih && halve true w b ih)) fuel

/-- The two halves that are handed on: a point of the box is in one of them, and they stay below
the bounds of the box. -/
theorem exists_halves {w : ℕ} (hw : 1 ≤ w) : ∀ b : GridBox, ∃ l u : GridBox,
    (∀ k : GridBox → Bool, halve false w b k = k l ∧ halve true w b k = k u) ∧
    l.length = b.length ∧ u.length = b.length ∧
    (∀ B, (∀ I ∈ b, I.2 ≤ B) → (∀ I ∈ l, I.2 ≤ B) ∧ ∀ I ∈ u, I.2 ≤ B) ∧
    ∀ f : ℕ → ℝ,
      (∀ i, ((b.getD i (0, 0)).1 : ℝ) ≤ f i ∧ f i ≤ ((b.getD i (0, 0)).2 : ℝ)) →
      (∀ i, ((l.getD i (0, 0)).1 : ℝ) ≤ f i ∧ f i ≤ ((l.getD i (0, 0)).2 : ℝ)) ∨
        ∀ i, ((u.getD i (0, 0)).1 : ℝ) ≤ f i ∧ f i ≤ ((u.getD i (0, 0)).2 : ℝ)
  | [] => ⟨[], [], fun _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ h => ⟨h, h⟩, fun _ h => Or.inl h⟩
  | I :: rest => by
    obtain ⟨l, u, hk, hl, hu, hB, hf⟩ := exists_halves hw rest
    rcases hI : Nat.ble w (Nat.sub I.2 I.1) with _ | _
    · refine ⟨I :: l, I :: u, fun k => ?_, by simp [hl], by simp [hu], fun B h => ?_, fun f h => ?_⟩
      · constructor
        · rw [← (hk fun r => k (I :: r)).1]
          simp only [halve, natForce_eq, hI]
        · rw [← (hk fun r => k (I :: r)).2]
          simp only [halve, natForce_eq, hI]
      · simp only [List.forall_mem_cons] at h ⊢
        exact ⟨⟨h.1, (hB B h.2).1⟩, h.1, (hB B h.2).2⟩
      · rcases hf (fun i => f (i + 1)) (fun i => by simpa using h (i + 1)) with h' | h' <;>
          [left; right] <;> rintro (_ | i) <;>
          first | simpa using h 0 | simpa using h' i
    · set m := (I.1 + I.2) / 2
      refine ⟨(I.1, m) :: rest, (m, I.2) :: rest, fun k => ?_, rfl, rfl, fun B h => ?_,
        fun f h => ?_⟩
      · constructor <;> simp only [halve, natForce_eq, hI] <;> rfl
      · simp only [List.forall_mem_cons] at h ⊢
        rw [Nat.ble_eq, Nat.sub_eq] at hI
        exact ⟨⟨by omega, h.2⟩, h.1, h.2⟩
      · rcases le_total (f 0) m with h' | h' <;> [left; right] <;> rintro (_ | i) <;>
          first
          | exact ⟨by simpa using (h 0).1, by simpa using h'⟩
          | exact ⟨by simpa using h', by simpa using (h 0).2⟩
          | simpa using h (i + 1)

/-- A point of a covered box lies in a piece that passes the test. -/
theorem exists_of_covers {n : ℕ} {T : GridBox → Bool} {x : Fin n → ℝ} :
    ∀ (fuel : ℕ) (b : GridBox), covers T fuel b = true → b.length = n → (∀ I ∈ b, I.2 ≤ 256) →
      b.Mem x → ∃ c, T c = true ∧ c.length = n ∧ (∀ I ∈ c, I.2 ≤ 256) ∧ c.Mem x
  | 0, b, h, hn, hB, hx => ⟨b, h, hn, hB, hx⟩
  | fuel + 1, b, h, hn, hB, hx => by
    replace h : (T b || natForce (maxWidth b) fun w => Nat.ble 2 w &&
        (halve false w b (covers T fuel) && halve true w b (covers T fuel))) = true := h
    rw [natForce_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hw, h1, h2⟩
    · exact ⟨b, h, hn, hB, hx⟩
    obtain ⟨l, u, hk, hl, hu, hb, hf⟩ := exists_halves (one_le_two.trans (Nat.le_of_ble_eq_true hw)) b
    replace h1 : covers T fuel l = true := (hk (covers T fuel)).1.symm.trans h1
    replace h2 : covers T fuel u = true := (hk (covers T fuel)).2.symm.trans h2
    set f : ℕ → ℝ := fun i => if hi : i < n then x ⟨i, hi⟩ * 256 else 0
    have hbf : ∀ i, ((b.getD i (0, 0)).1 : ℝ) ≤ f i ∧ f i ≤ ((b.getD i (0, 0)).2 : ℝ) := fun i => by
      by_cases hi : i < n
      · simpa [f, hi] using hx ⟨i, hi⟩
      · simp [f, hi, List.getElem?_eq_none (hn.trans_le (not_lt.1 hi))]
    rcases hf f hbf with h' | h'
    · exact exists_of_covers fuel l h1 (hl.trans hn) (hb _ hB).1
        fun i => by simpa [f, i.isLt] using h' i
    · exact exists_of_covers fuel u h2 (hu.trans hn) (hb _ hB).2
        fun i => by simpa [f, i.isLt] using h' i

end GridBox

end VolumeConjecture.ModularityAux
