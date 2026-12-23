import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingLevel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LegTurns

/-!
# A turning with its first leg on the right

An extremum whose legs lie flat in the order opposite to their numbering is brought into standard
position by half a turn. The crossing and the curl of the half turn make the extremum with the
opposite end.

## Main results

* `Canon.Skein.RibbonLevel.wordIsotopic_cup_halfTurnedLegs`,
  `Canon.Skein.RibbonLevel.wordIsotopic_halfTurnedLegs_cap`: the half turn exchanges the ends.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The pair turned by an angle, the framing of the first leg standing. -/
def halfTurnedLegs (b : TangleEnd κ) (r φ : ℝ) : Level (Fin 2) :=
  turningLegs r 1 1 φ (drawnAngle b) (drawnAngle b.flip + 2 * φ)

/-- The pair turned so is a turning all along. -/
theorem isTurn_halfTurnedLegs (b : TangleEnd κ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    IsTurn (halfTurnedLegs b r φ 0) (halfTurnedLegs b r φ 1) := by
  have h := isTurn_polar hr one_pos φ (drawnAngle b)
  rw [show 2 * φ - drawnAngle b + π = drawnAngle b.flip + 2 * φ by
    linarith [drawnAngle_add_flip b]] at h
  simpa [halfTurnedLegs, turningLegs] using h

section Words

open Generator in
/-- A minimum with its legs crossed is the minimum of the opposite end with a curl. -/
theorem wordIsotopic_cup_crossed (b : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [] [b.flip, b]
      [⟨[], cup b, []⟩, ⟨[], crossing b b.flip o, []⟩]
      (⟨[], cup b.flip, []⟩ :: (curlWord b.flip !o).map (Slice.whisker · [] [b])) := by
  have hW : IsPath (Coupon := Coupon) [] [⟨[], cup b, []⟩, ⟨[], crossing b b.flip o, []⟩]
      [b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (wordIsotopic_cup_cap_left (Coupon := Coupon) b [b.flip] []).symm.appendLeft hW
  have h₂ := ((wordIsotopic_comm (Coupon := Coupon) hW
    (show IsPath (Coupon := Coupon) [] [⟨[], cup b.flip, []⟩] [b.flip, b] by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).appendRight
    (u := [b.flip, b]) (v := [⟨[b.flip], cap b, [b]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have h₃ := ((wordIsotopic_crossing_cap (Coupon := Coupon) b b.flip o).whisker [] [b]).appendLeft
    (u := []) (v := [⟨[], cup b.flip, []⟩, ⟨[], cup b, [b.flip, b]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₄ := ((WordIsotopic.of_move (s := [b.flip]) (t := [b.flip])
    (Or.inl (Move.curl (Coupon := Coupon) b.flip !o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).symm.whisker []
      [b]).appendLeft (u := []) (v := [⟨[], cup b.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

open Generator in
/-- A maximum with its legs crossed is the maximum of the opposite end with a curl. -/
theorem wordIsotopic_crossed_cap (b : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [b.flip, b] []
      [⟨[], crossing b.flip b o, []⟩, ⟨[], cap b, []⟩]
      ((curlWord b.flip !o).map (Slice.whisker · [] [b]) ++ [⟨[], cap b.flip, []⟩]) := by
  have hW : IsPath (Coupon := Coupon) [b.flip, b]
      [⟨[], crossing b.flip b o, []⟩, ⟨[], cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (wordIsotopic_cup_cap_right (Coupon := Coupon) b [b.flip] []).symm.appendRight hW
  have h₂ := (wordIsotopic_comm (Coupon := Coupon) hW
    (show IsPath (Coupon := Coupon) [b.flip, b] [⟨[], cap b.flip, []⟩] [] by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.appendLeft
    (u := [b.flip, b]) (v := [⟨[b.flip], cup b, [b]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := ((wordIsotopic_loop_curlWord (Coupon := Coupon) b.flip o).whisker [] [b]).appendRight
    (u := []) (v := [⟨[], cap b.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

end Words

section Paths

variable {b : TangleEnd κ} {r : ℝ} (c : ℝ × ℝ)

private theorem listing_two {L : Level (Fin 2)} (hL : IsLevel L)
    (h : (L 0).1.1 < (L 1).1.1 ∨ (L 0).1.1 = (L 1).1.1 ∧ (L 0).1.2 ≤ (L 1).1.2) :
    listing L = [0, 1] :=
  listing_eq L hL (by simp) (fun i => by fin_cases i <;> simp)
    (by simpa [leftOf] using h)

private theorem listing_two' {L : Level (Fin 2)} (hL : IsLevel L)
    (h : (L 1).1.1 < (L 0).1.1) : listing L = [1, 0] :=
  listing_eq L hL (by simp) (fun i => by fin_cases i <;> simp)
    (by simp [leftOf, h])

private theorem continuous_legs {X : Type*} [TopologicalSpace X] {φ α β : X → ℝ}
    (hφ : Continuous φ) (hα : Continuous α) (hβ : Continuous β) :
    Continuous fun x => placed c (turningLegs r 1 1 (φ x) (α x) (β x)) := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact ((continuous_const.add (by unfold polar; fun_prop)).prodMk (by unfold polar; fun_prop) :
      Continuous fun x => (c + -polar r (φ x), polar 1 (α x)))
  · exact ((continuous_const.add (by unfold polar; fun_prop)).prodMk (by unfold polar; fun_prop) :
      Continuous fun x => (c + polar r (φ x), polar 1 (β x)))

private theorem isLevel_legs (hr : 0 < r) (φ α β : ℝ) :
    IsLevel (placed c (turningLegs r 1 1 φ α β)) :=
  have h := isLevel_turningLegs hr one_pos one_pos φ α β
  ⟨fun _ _ e => h.1 (add_left_cancel e), h.2⟩

/-- A half turn with the framings standing crosses the legs, the first leg under the second. -/
private theorem wordIsotopic_crossing_legs (hr : 0 < r) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hrange : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc 0 π) {w : List (Slice κ Coupon)}
    (hw : IsLevelWord (pairEnds b) (fun t =>
      placed c (turningLegs r 1 1 (φ t) (drawnAngle b) (drawnAngle b.flip))) 0 1 w) :
    (φ 0 = 0 → φ 1 = π → WordIsotopic [b, b.flip] [b.flip, b] w
      [⟨[], .crossing b b.flip false, []⟩]) ∧
    (φ 0 = π → φ 1 = 0 → WordIsotopic [b.flip, b] [b, b.flip] w
      [⟨[], .crossing b.flip b true, []⟩]) := by
  set γ := fun t => placed c (turningLegs r 1 1 (φ t) (drawnAngle b) (drawnAngle b.flip)) with hγ
  have hx : ∀ t, (γ t 0).1.1 = c.1 - r * cos (φ t) ∧ (γ t 1).1.1 = c.1 + r * cos (φ t) ∧
      (γ t 0).1.2 = c.2 - r * sin (φ t) ∧ (γ t 1).1.2 = c.2 + r * sin (φ t) := fun t => by
    simp [hγ, placed, turningLegs, polar, sub_eq_add_neg]
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, listing (γ t) = [0, 1] ∨ listing (γ t) = [1, 0] := by
    intro t ht
    obtain ⟨h0, h1, z0, z1⟩ := hx t
    rcases lt_trichotomy (cos (φ t)) 0 with h | h | h
    · exact .inr (listing_two' (isLevel_legs c hr _ _ _) (by rw [h0, h1]; nlinarith))
    · refine .inl (listing_two (isLevel_legs c hr _ _ _) (.inr ⟨?_, ?_⟩))
      · rw [h0, h1, h]; ring
      · rw [z0, z1]
        nlinarith [sin_nonneg_of_mem_Icc (hrange t ht)]
    · exact .inl (listing_two (isLevel_legs c hr _ _ _) (.inl (by rw [h0, h1]; nlinarith)))
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, IsLeft (pairEnds b) (γ t) := fun t _ i => by
    have hd : ∀ x : TangleEnd κ,
        if x.2 = true then (drawnFrame x).1 < 0 else 0 < (drawnFrame x).1 := fun x => by
      cases h : x.2 <;> simp [drawnFrame, h]
    fin_cases i <;> simp [hγ, placed, turningLegs, polar_drawnAngle, pairEnds] <;> exact hd _
  have hov : ∀ t ∈ Icc (0 : ℝ) 1, (γ t 0).1.1 = (γ t 1).1.1 →
      (γ t 0).1.2 < (γ t 1).1.2 := fun t ht h => by
    obtain ⟨h0, h1, z0, z1⟩ := hx t
    rw [h0, h1] at h
    have hc : cos (φ t) = 0 := by nlinarith
    have hs : sin (φ t) = 1 := by
      nlinarith [sin_sq_add_cos_sq (φ t), sin_nonneg_of_mem_Icc (hrange t ht)]
    rw [z0, z1, hs]
    linarith
  have h01 : ∀ t, φ t = 0 → listing (γ t) = [0, 1] := fun t ht => by
    obtain ⟨h0, h1, -, -⟩ := hx t
    refine listing_two (isLevel_legs c hr _ _ _) (.inl ?_)
    rw [h0, h1, ht, cos_zero]; linarith
  have h10 : ∀ t, φ t = π → listing (γ t) = [1, 0] := fun t ht => by
    obtain ⟨h0, h1, -, -⟩ := hx t
    refine listing_two' (isLevel_legs c hr _ _ _) ?_
    rw [h0, h1, ht, cos_pi]; linarith
  have hcont : ∀ i, Continuous fun t => (γ t i).1.1 := fun i => by
    fin_cases i <;> simp [hγ, placed, turningLegs, polar] <;> fun_prop
  refine ⟨fun e0 e1 => ?_, fun e0 e1 => ?_⟩
  · have := (hw.wordIsotopic_crossing (A := []) (B := []) (i := 0) (j := 1) (o := false)
      (hcont 0).continuousOn (hcont 1).continuousOn hleft hl
      (fun t ht h => by simp [(hov t ht h).le]) (h01 0 e0)).2 (h10 1 e1)
    simpa [pairEnds] using this
  · have := (hw.wordIsotopic_crossing (A := []) (B := []) (i := 1) (j := 0) (o := true)
      (hcont 1).continuousOn (hcont 0).continuousOn hleft (fun t ht => (hl t ht).symm)
      (fun t ht h => by simp [hov t ht h.symm]) (h10 0 e0)).2 (h01 1 e1)
    simpa [pairEnds] using this

/-- A full turn of the framing of the second leg, the first lying to its right, gives a curl. -/
private theorem wordIsotopic_winding_second (hr : 0 < r) {θ : ℝ → ℝ} (hθ : Continuous θ) (σ : Bool)
    (h1 : θ 1 - θ 0 = bif σ then -(2 * π) else 2 * π) {w : List (Slice κ Coupon)}
    (hw : IsLevelWord (pairEnds b) (fun t =>
      placed c (turningLegs r 1 1 π (drawnAngle b) (drawnAngle b.flip + θ t))) 0 1 w) :
    WordIsotopic [b.flip, b] [b.flip, b] w
      ((curlWord b.flip σ).map (Slice.whisker · [] [b])) := by
  set γ := fun t => placed c (turningLegs r 1 1 π (drawnAngle b) (drawnAngle b.flip + θ t)) with hγ
  have hl : ∀ t, listing (γ t) = [1, 0] := fun t =>
    listing_two' (isLevel_legs c hr _ _ _) (by simp [hγ, placed, turningLegs, polar]; linarith)
  have hframe : ∀ t, (γ t 0).2 = drawnFrame b ∧
      (γ t 1).2 = polar 1 (drawnAngle b.flip + θ t) := fun t => by
    simp [hγ, placed, turningLegs, polar_drawnAngle]
  let A : Fin 2 → ℝ → ℝ := ![fun _ => frameArg b (drawnFrame b), θ]
  let n : Fin 2 → ℤ := ![0, bif σ then 1 else -1]
  have hper : polar 1 (drawnAngle b.flip + θ 1) = polar 1 (drawnAngle b.flip + θ 0) := by
    rw [show θ 1 = θ 0 + (bif σ then -(2 * π) else 2 * π) by linarith]
    cases σ <;> simp [polar, ← add_assoc, ← sub_eq_add_neg, ← add_sub_assoc]
  have h := hw.wordIsotopic_curlsWord (fun t _ => (hl t).trans (hl 0).symm) (A := A) (m := n)
    (fun i => by fin_cases i <;> simp [A] <;> fun_prop) (fun i t _ => ?_) (fun i => ?_)
  · rw [levelEnds, levelEnds, hl 0, hl 1] at h
    cases σ <;> simpa [curlsWord, n, pairEnds, curlPower] using h
  · fin_cases i
    · exact ⟨0, by simp [A, hframe]⟩
    · obtain ⟨k, hk⟩ := exists_frameArg_polar b.flip one_pos (drawnAngle b.flip + θ t)
      exact ⟨k, by simpa [A, hframe] using hk⟩
  · fin_cases i
    · simp [A, n, hframe]
    · simp [A, n, hframe, hper, h1]
      cases σ <;> simp

/-- The half turn to the opposite order above a minimum gives the minimum of the opposite end. -/
theorem wordIsotopic_cup_halfTurnedLegs (b : TangleEnd κ) (hr : 0 < r) :
    WordIsotopic (Coupon := Coupon) [] [b.flip, b]
      (⟨[], .cup b, []⟩ ::
        levelWord (pairEnds b) (fun t => placed c (halfTurnedLegs b r (π * t))) 0 1)
      [⟨[], .cup b.flip, []⟩] := by
  set H : ℝ × ℝ → Level (Fin 2) := fun x =>
    placed c (turningLegs r 1 1 (π * x.1) (drawnAngle b) (drawnAngle b.flip + 2 * π * x.1 * x.2))
  have hH : Continuous H := continuous_legs c (by fun_prop) (by fun_prop) (by fun_prop)
  have hl : ∀ x, IsLevel (H x) := fun x => isLevel_legs c hr _ _ _
  have sq := wordIsotopic_of_square (Coupon := Coupon) (e' := pairEnds b) hH.continuousOn
    (fun x _ => hl x) fun w hw => wordIsotopic_nil_of_const hw (hl _) fun u _ => by simp [H]
  have hX := (wordIsotopic_crossing_legs (Coupon := Coupon) (b := b) c hr (φ := fun t => π * t)
    (by fun_prop) (fun t ht => ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩)
    (isLevelWord_levelWord zero_le_one
      (continuous_legs c (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
      fun t _ => isLevel_legs c hr _ _ _)).1 (mul_zero π) (mul_one π)
  have hW := wordIsotopic_winding_second (Coupon := Coupon) (b := b) c hr (θ := fun v => 2 * π * v)
    (by fun_prop) false (by simp)
    (isLevelWord_levelWord zero_le_one
      (continuous_legs c (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
      fun t _ => isLevel_legs c hr _ _ _)
  have e₁ : (fun s => H (s, 1)) = fun t => placed c (halfTurnedLegs b r (π * t)) := by
    funext t; simp [H, halfTurnedLegs, mul_assoc]
  have e₂ : (fun s => H (s, 0)) = fun t =>
      placed c (turningLegs r 1 1 (π * t) (drawnAngle b) (drawnAngle b.flip)) := by
    funext t; simp [H]
  have e₃ : (fun u => H (1, u)) = fun v =>
      placed c (turningLegs r 1 1 π (drawnAngle b) (drawnAngle b.flip + 2 * π * v)) := by
    funext v; simp [H]
  have l0 : levelEnds (pairEnds b) (H (0, 1)) = [b, b.flip] := by
    rw [levelEnds,
      listing_two (hl _) (.inl (by simp [H, placed, turningLegs, polar_zero]; linarith))]
    rfl
  have l1 : levelEnds (pairEnds b) (H (1, 1)) = [b.flip, b] := by
    rw [levelEnds, listing_two' (hl _) (by simp [H, placed, turningLegs, polar]; linarith)]
    rfl
  replace sq := sq.cast l0 l1
  rw [e₁, e₂, e₃] at sq
  have hcup : IsPath (Coupon := Coupon) [] [⟨[], .cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have s₁ := (sq.trans (hX.append hW)).appendLeft hcup
  have s₂ := (wordIsotopic_cup_crossed (Coupon := Coupon) b false).appendRight
    (hW.isPath_right)
  have hcup' : IsPath (Coupon := Coupon) [] [⟨[], .cup b.flip, []⟩] [b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have s₃ := ((wordIsotopic_curlWord_cancel (Coupon := Coupon) b.flip true).whisker []
    [b]).appendLeft hcup'
  simp only [List.cons_append, List.nil_append, Bool.not_false, Bool.not_true, List.append_nil,
    List.map_nil] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

/-- The half turn from the opposite order below a maximum gives the maximum of the opposite
end. -/
theorem wordIsotopic_halfTurnedLegs_cap (b : TangleEnd κ) (hr : 0 < r) :
    WordIsotopic (Coupon := Coupon) [b.flip, b] []
      (levelWord (pairEnds b) (fun t => placed c (halfTurnedLegs b r (π * (1 - t)))) 0 1 ++
        [⟨[], .cap b, []⟩])
      [⟨[], .cap b.flip, []⟩] := by
  set H : ℝ × ℝ → Level (Fin 2) := fun x => placed c (turningLegs r 1 1 (π * (1 - x.1))
    (drawnAngle b) (drawnAngle b.flip + 2 * π * (1 - x.1) * (1 - x.2)))
  have hH : Continuous H := continuous_legs c (by fun_prop) (by fun_prop) (by fun_prop)
  have hl : ∀ x, IsLevel (H x) := fun x => isLevel_legs c hr _ _ _
  have hor : ∀ v, IsLevelWord (pairEnds b) (fun s => H (s, v)) 0 1
      (levelWord (Coupon := Coupon) (pairEnds b) (fun s => H (s, v)) 0 1) := fun v =>
    isLevelWord_levelWord zero_le_one (hH.comp (Continuous.prodMk_left v)).continuousOn
      fun _ _ => hl _
  have ver : ∀ s, IsLevelWord (pairEnds b) (fun v => H (s, v)) 0 1
      (levelWord (Coupon := Coupon) (pairEnds b) (fun v => H (s, v)) 0 1) := fun s =>
    isLevelWord_levelWord zero_le_one (hH.comp (Continuous.prodMk_right s)).continuousOn
      fun _ _ => hl _
  have l0 : ∀ v, levelEnds (pairEnds b) (H (0, v)) = [b.flip, b] := fun v => by
    rw [levelEnds, listing_two' (hl _) (by simp [H, placed, turningLegs, polar]; linarith)]
    rfl
  have l1 : ∀ v, levelEnds (pairEnds b) (H (1, v)) = [b, b.flip] := fun v => by
    rw [levelEnds,
      listing_two (hl _) (.inl (by simp [H, placed, turningLegs, polar_zero]; linarith))]
    rfl
  have sq := (wordIsotopic_square zero_le_one zero_le_one hH.continuousOn (fun x _ => hl x)
    (hor 0) (ver 1) (ver 0) (hor 1)).cast (l0 0) (l1 1)
  have hnil := ((wordIsotopic_nil_of_const (ver 1) (hl _) fun v _ => by simp [H]).cast
    (l1 0) (l1 1)).symm.appendLeft
    (by simpa [l0, l1] using (hor 0).isPath :
      IsPath (Coupon := Coupon) [b.flip, b] _ [b, b.flip])
  have e₁ : (fun s => H (s, 0)) = fun t => placed c (halfTurnedLegs b r (π * (1 - t))) := by
    funext t; simp [H, halfTurnedLegs, mul_assoc]
  have e₂ : (fun s => H (s, 1)) = fun t =>
      placed c (turningLegs r 1 1 (π * (1 - t)) (drawnAngle b) (drawnAngle b.flip)) := by
    funext t; simp [H]
  have e₃ : (fun v => H (0, v)) = fun v =>
      placed c (turningLegs r 1 1 π (drawnAngle b) (drawnAngle b.flip + 2 * π * (1 - v))) := by
    funext v; simp [H]
  have hX := (wordIsotopic_crossing_legs (Coupon := Coupon) (b := b) c hr
    (φ := fun t => π * (1 - t)) (by fun_prop)
    (fun t ht => ⟨by nlinarith [pi_pos, ht.2], by nlinarith [pi_pos, ht.1]⟩)
    (by rw [← e₂]; exact hor 1)).2 (by simp) (by simp)
  have hW := wordIsotopic_winding_second (Coupon := Coupon) (b := b) c hr
    (θ := fun v => 2 * π * (1 - v)) (by fun_prop) true (by simp)
    (w := levelWord (pairEnds b) (fun v => H (0, v)) 0 1) (by rw [← e₃]; exact ver 0)
  rw [List.append_nil] at hnil
  replace sq := hnil.trans sq
  rw [e₁] at sq
  have hcap : IsPath (Coupon := Coupon) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hcap' : IsPath (Coupon := Coupon) [b.flip, b] [⟨[], .cap b.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have s₁ := (sq.trans (hW.append hX)).appendRight hcap
  have s₂ := (wordIsotopic_crossed_cap (Coupon := Coupon) b true).appendLeft hW.isPath_right
  have s₃ := ((wordIsotopic_curlWord_cancel (Coupon := Coupon) b.flip true).whisker []
    [b]).appendRight hcap'
  simp only [List.cons_append, List.nil_append, Bool.not_true, List.map_nil,
    List.append_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

end Paths

end Canon.Skein.RibbonLevel

end
