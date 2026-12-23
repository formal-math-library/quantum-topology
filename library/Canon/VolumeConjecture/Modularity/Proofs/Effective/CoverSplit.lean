import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneCertificate

/-!
# Covers from recorded subdivisions

Searching a cover in the kernel spends most of its time on tests that fail, so a certificate
records the subdivision and the test that each piece passes.  A cover passes with any weaker test,
so one test on the torus serves every larger inner box at the same level.

## Main definitions

* `VolumeConjecture.ModularityAux.GridBox.coversBy`: the cover along a recorded subdivision.

## Main results

* `VolumeConjecture.ModularityAux.GridBox.covers_of_recorded`: a cover from a recorded one.
* `PlaneProgram.outerCheck_mono`: the test on the torus off larger boxes.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

namespace GridBox

/-- The continuation of halving may be applied afterwards. -/
theorem halve_apply {α : Type} (upper : Bool) (w : ℕ) (b : GridBox) (k : GridBox → α) :
    halve upper w b k = k (halve upper w b id) := by
  suffices h : ∀ (b : GridBox) (β : Type) (g : β → α) (f : GridBox → β),
      halve upper w b (fun r => g (f r)) = g (halve upper w b f) from h b _ k id
  intro b
  induction b with
  | nil => intros; rfl
  | cons I rest ih =>
    intro β g f
    simp only [halve, natForce_eq]
    cases Nat.ble w (Nat.sub I.2 I.1)
    · simp only [halve, natForce_eq] at ih
      exact ih β g fun r => f (I :: r)
    · rfl

/-- A box is covered when both halves are. -/
theorem covers_of_halves {T : GridBox → Bool} (fuel : ℕ) {b : GridBox}
    (hw : 2 ≤ maxWidth b) (hl : covers T fuel (halve false (maxWidth b) b id) = true)
    (hu : covers T fuel (halve true (maxWidth b) b id) = true) :
    covers T (fuel + 1) b = true := by
  show (T b || natForce (maxWidth b) fun w => Nat.ble 2 w &&
    (halve false w b (covers T fuel) && halve true w b (covers T fuel))) = true
  rw [natForce_eq, halve_apply false, halve_apply true, Nat.ble_eq_true_of_le hw]
  simp [hl, hu]

/-- The cover along a recorded subdivision, two bits a node in preorder from the bottom of `code`:
`1` asks the first test, `2` the second, and anything else halves.  Nothing is tried twice. -/
noncomputable def coversBy (S T : GridBox → Bool) :
    ℕ → GridBox → ℕ → (ℕ → Bool) → Bool :=
  fun fuel => Nat.rec (fun _ _ _ => false)
    (fun _ ih b code k => natForce (Nat.shiftRight code 2) fun rest =>
      Bool.rec
        (Bool.rec
          (natForce (maxWidth b) fun w => Nat.ble 2 w &&
            halve false w b fun l => ih l rest fun rest' => halve true w b fun u => ih u rest' k)
          (T b && k rest)
          (Nat.beq (Nat.land code 3) 2))
        (S b && k rest)
        (Nat.beq (Nat.land code 3) 1)) fuel

/-- A recorded subdivision gives the cover. -/
theorem covers_of_coversBy {S T : GridBox → Bool} :
    ∀ (fuel : ℕ) (b : GridBox) (code : ℕ) (k : ℕ → Bool), coversBy S T fuel b code k = true →
      covers (fun b => S b || T b) fuel b = true ∧ ∃ c, k c = true
  | 0, _, _, _, h => Bool.noConfusion h
  | fuel + 1, b, code, k, h => by
    show ((S b || T b) || natForce (maxWidth b) fun w => Nat.ble 2 w &&
      (halve false w b (covers _ fuel) && halve true w b (covers _ fuel))) = true ∧ _
    replace h : natForce (Nat.shiftRight code 2) (fun rest =>
        Bool.rec
          (Bool.rec
            (natForce (maxWidth b) fun w => Nat.ble 2 w &&
              halve false w b fun l => coversBy S T fuel l rest fun rest' =>
                halve true w b fun u => coversBy S T fuel u rest' k)
            (T b && k rest)
            (Nat.beq (Nat.land code 3) 2))
          (S b && k rest)
          (Nat.beq (Nat.land code 3) 1) : ℕ → Bool) = true := h
    simp only [natForce_eq] at h ⊢
    rw [halve_apply false _ _ (covers _ fuel), halve_apply true _ _ (covers _ fuel)]
    revert h
    rcases Nat.beq (Nat.land code 3) 1 with _ | _
    · rcases Nat.beq (Nat.land code 3) 2 with _ | _ <;> intro h
      · simp only [Bool.and_eq_true, halve_apply false _ _ (fun l => coversBy S T fuel l _ _)] at h
        obtain ⟨hl, c, hc⟩ := covers_of_coversBy fuel _ _ _ h.2
        rw [halve_apply] at hc
        obtain ⟨hu, hk⟩ := covers_of_coversBy fuel _ _ _ hc
        exact ⟨by simp [h.1, hl, hu], hk⟩
      · simp only [Bool.and_eq_true] at h
        exact ⟨by simp [h.1], _, h.2⟩
    · intro h
      simp only [Bool.and_eq_true] at h
      exact ⟨by simp [h.1], _, h.2⟩

/-- The cover from a recorded subdivision. -/
theorem covers_of_recorded {S T : GridBox → Bool} {fuel : ℕ} {b : GridBox} (code : ℕ)
    (h : coversBy S T fuel b code (fun _ => true) = true) :
    covers (fun b => S b || T b) fuel b = true :=
  (covers_of_coversBy fuel b code _ h).1

/-- A cover passes with a weaker test. -/
theorem covers_mono {T T' : GridBox → Bool} (h : ∀ b, T b = true → T' b = true) :
    ∀ (fuel : ℕ) (b : GridBox), covers T fuel b = true → covers T' fuel b = true
  | 0, b, hb => h b hb
  | fuel + 1, b, hb => by
    replace hb : (T b || natForce (maxWidth b) fun w => Nat.ble 2 w &&
      (halve false w b (covers T fuel) && halve true w b (covers T fuel))) = true := hb
    show (T' b || natForce (maxWidth b) fun w => Nat.ble 2 w &&
      (halve false w b (covers T' fuel) && halve true w b (covers T' fuel))) = true
    simp only [natForce_eq, halve_apply false _ _ (covers _ _), halve_apply true _ _ (covers _ _),
      Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
    exact hb.imp (h b) fun hb => ⟨hb.1, covers_mono h _ _ hb.2.1, covers_mono h _ _ hb.2.2⟩

theorem insideCoords_mono {outer outer' : GridBox}
    (h : List.Forall₂ (fun I J : ℕ × ℕ => J.1 ≤ I.1 ∧ I.2 ≤ J.2) outer outer') :
    ∀ b, insideCoords b outer = true → insideCoords b outer' = true := by
  induction h with
  | nil => exact fun b hb => hb
  | cons hIJ _ ih =>
    rintro (_ | ⟨K, b⟩) hb
    · rfl
    · simp only [insideCoords, Bool.and_eq_true, Nat.ble_eq] at hb ⊢
      exact ⟨hIJ.1.trans hb.1, hb.2.1.trans hIJ.2, ih b hb.2.2⟩

end GridBox

namespace PlaneProgram

theorem insideArgs_mono {loP loN hiP hiN : ℕ} {args args' : GridBox}
    (h : List.Forall₂ (fun I J : ℕ × ℕ => J.1 ≤ I.1 ∧ I.2 ≤ J.2) args args') :
    ∀ s, insideArgs args loP loN hiP hiN s = true →
      insideArgs args' loP loN hiP hiN s = true := by
  induction h with
  | nil => exact fun s hs => hs
  | cons hIJ _ ih =>
    intro s hs
    simp only [insideArgs, natForce_eq, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hs ⊢
    exact ⟨by omega, by omega, ih _ hs.2.2⟩

theorem scanColumns_mono : ∀ (cols : List ColumnData) (b : GridBox) {k k' : ColumnCont}
    (_ : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ = true →
      k' a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ = true) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ),
    scanColumns cols b k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ = true →
      scanColumns cols b k' a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ = true
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | C :: cols, I :: b, _, _, h => fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by
    have := scanColumns_mono cols b h
    simp only [scanColumns, natForce_eq] at this ⊢
    exact this _ _ _ _ _ _ _ _ _

/-- The test on the torus off given boxes serves off larger boxes. -/
theorem outerCheck_mono {n : ℕ} {Q : PlaneProgram} {coords coords' args args' : GridBox}
    {level : ℕ}
    (hc : List.Forall₂ (fun I J : ℕ × ℕ => J.1 ≤ I.1 ∧ I.2 ≤ J.2) coords coords')
    (ha : List.Forall₂ (fun I J : ℕ × ℕ => J.1 ≤ I.1 ∧ I.2 ≤ J.2) args args')
    (h : outerCheck n Q coords args level = true) :
    outerCheck n Q coords' args' level = true := by
  refine GridBox.covers_mono (fun b hb => ?_) _ _ h
  simp only [Bool.or_eq_true, inside, Bool.and_eq_true] at hb ⊢
  exact hb.imp_left fun hb => ⟨GridBox.insideCoords_mono hc b hb.1,
    scanColumns_mono _ _ (fun _ _ _ _ _ _ _ _ _ => insideArgs_mono ha _) _ _ _ _ _ _ _ _ _ hb.2⟩

end PlaneProgram

end VolumeConjecture.ModularityAux
