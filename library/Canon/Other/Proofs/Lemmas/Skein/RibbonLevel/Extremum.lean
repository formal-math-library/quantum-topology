import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PairLegs
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Winding

/-!
# Extrema

At a minimum or a maximum the two legs may turn round their point and their framings may wind,
by opposite amounts. A minimum and a maximum absorb such turns, so an extremum may slide along
any path of turnings.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsValid.exists_path_legs_minimum`,
  `Canon.Skein.RibbonLevel.Cluster.IsValid.exists_path_legs_maximum`: the legs are led to the
  standard ones.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

section Absorb

variable (a : TangleEnd κ)

private theorem isPath_cup : IsPath (Coupon := Coupon) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

private theorem isPath_cap : IsPath (Coupon := Coupon) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

private theorem isPath_left (m : ℤ) : IsPath (Coupon := Coupon) [a, a.flip]
    ((curlPower a m).map (Slice.whisker · [] [a.flip])) [a, a.flip] :=
  (isPath_curlPower a m).whisker [] [a.flip]

private theorem isPath_right (m : ℤ) : IsPath (Coupon := Coupon) [a, a.flip]
    ((curlPower a.flip m).map (Slice.whisker · [a] [])) [a, a.flip] := by
  simpa using (isPath_curlPower (Coupon := Coupon) a.flip m).whisker [a] []

private theorem wordIsotopic_left_right (m n : ℤ) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] [a, a.flip]
      ((curlPower a m).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip n).map (Slice.whisker · [a] []))
      ((curlPower a.flip n).map (Slice.whisker · [a] []) ++
        (curlPower a m).map (Slice.whisker · [] [a.flip])) := by
  simpa using wordIsotopic_comm (isPath_curlPower (Coupon := Coupon) a m)
    (isPath_curlPower a.flip n) []

private theorem eq_curlPower_sign (o : Bool) :
    curlPower (Coupon := Coupon) a (bif o then 1 else -1) = curlWord a o := by
  cases o <;> simp [curlPower]

/-- Curls on the first leg of a minimum are curls on the second. -/
theorem wordIsotopic_cup_curlPower (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: (curlPower a m).map (Slice.whisker · [] [a.flip]))
      (⟨[], .cup a, []⟩ :: (curlPower a.flip m).map (Slice.whisker · [a] [])) := by
  have key : ∀ (m : ℤ) (o : Bool), WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: (curlPower a m).map (Slice.whisker · [] [a.flip]))
      (⟨[], .cup a, []⟩ :: (curlPower a.flip m).map (Slice.whisker · [a] [])) →
      WordIsotopic (Coupon := Coupon) [] [a, a.flip]
        (⟨[], .cup a, []⟩ :: (curlPower a ((bif o then 1 else -1) + m)).map
          (Slice.whisker · [] [a.flip]))
        (⟨[], .cup a, []⟩ :: (curlPower a.flip (m + (bif o then 1 else -1))).map
          (Slice.whisker · [a] [])) := by
    intro m o ih
    have h₁ := (((wordIsotopic_curlPower_add (Coupon := Coupon) a
        (bif o then 1 else -1) m).symm).whisker
      [] [a.flip]).appendLeft (isPath_cup a)
    have h₂ := ((eq_curlPower_sign (Coupon := Coupon) a o).symm ▸
      wordIsotopic_cup_curlWord (Coupon := Coupon) a o).appendRight (isPath_left a m)
    rw [← eq_curlPower_sign a.flip o] at h₂
    have h₃ := (wordIsotopic_left_right (Coupon := Coupon) a m
      (bif o then 1 else -1)).symm.appendLeft (isPath_cup a)
    have h₄ := ih.appendRight (isPath_right a (bif o then 1 else -1))
    have h₅ := ((wordIsotopic_curlPower_add (Coupon := Coupon) a.flip m
      (bif o then 1 else -1)).whisker [a] []).appendLeft (isPath_cup a)
    simp only [List.map_append, List.cons_append, List.nil_append]
      at h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  induction m using Int.induction_on with
  | zero => simpa using WordIsotopic.refl (isPath_cup (Coupon := Coupon) a)
  | succ n ih => simpa [add_comm] using key _ true ih
  | pred n ih => simpa [add_comm, sub_eq_add_neg] using key _ false ih

/-- Opposite curls on the legs of a minimum are absorbed. -/
theorem wordIsotopic_cup_curls (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: ((curlPower a m).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip (-m)).map (Slice.whisker · [a] [])))
      [⟨[], .cup a, []⟩] := by
  have h₁ := (wordIsotopic_cup_curlPower (Coupon := Coupon) a m).appendRight (isPath_right a (-m))
  have h₂ := ((wordIsotopic_curlPower_add (Coupon := Coupon) a.flip m (-m)).whisker
    [a] []).appendLeft (isPath_cup a)
  simp only [List.map_append, List.cons_append, List.nil_append, add_neg_cancel, curlPower_zero,
    List.map_nil] at h₁ h₂
  exact h₁.trans h₂

/-- Curls on the first leg of a maximum are curls on the second. -/
theorem wordIsotopic_curlPower_cap (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] []
      ((curlPower a m).map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩])
      ((curlPower a.flip m).map (Slice.whisker · [a] []) ++ [⟨[], .cap a, []⟩]) := by
  have key : ∀ (m : ℤ) (o : Bool), WordIsotopic (Coupon := Coupon) [a, a.flip] []
      ((curlPower a m).map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩])
      ((curlPower a.flip m).map (Slice.whisker · [a] []) ++ [⟨[], .cap a, []⟩]) →
      WordIsotopic (Coupon := Coupon) [a, a.flip] []
        ((curlPower a (m + (bif o then 1 else -1))).map (Slice.whisker · [] [a.flip]) ++
          [⟨[], .cap a, []⟩])
        ((curlPower a.flip ((bif o then 1 else -1) + m)).map (Slice.whisker · [a] []) ++
          [⟨[], .cap a, []⟩]) := by
    intro m o ih
    have h₁ := (((wordIsotopic_curlPower_add (Coupon := Coupon) a m
      (bif o then 1 else -1)).symm).whisker [] [a.flip]).appendRight (isPath_cap a)
    have h₂ := ((eq_curlPower_sign (Coupon := Coupon) a o).symm ▸
      wordIsotopic_curlWord_cap (Coupon := Coupon) a o).appendLeft (isPath_left a m)
    rw [← eq_curlPower_sign a.flip o] at h₂
    have h₃ := (wordIsotopic_left_right (Coupon := Coupon) a m
      (bif o then 1 else -1)).appendRight (isPath_cap a)
    have h₄ := ih.appendLeft (isPath_right a (bif o then 1 else -1))
    have h₅ := ((wordIsotopic_curlPower_add (Coupon := Coupon) a.flip (bif o then 1 else -1)
      m).whisker [a] []).appendRight (isPath_cap a)
    simp only [List.map_append, List.append_assoc, List.cons_append, List.nil_append]
      at h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  induction m using Int.induction_on with
  | zero => simpa using WordIsotopic.refl (isPath_cap (Coupon := Coupon) a)
  | succ n ih => simpa [add_comm] using key _ true ih
  | pred n ih => simpa [add_comm, sub_eq_add_neg] using key _ false ih

/-- Opposite curls on the legs of a maximum are absorbed. -/
theorem wordIsotopic_curls_cap (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] []
      ((curlPower a m).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip (-m)).map (Slice.whisker · [a] []) ++ [⟨[], .cap a, []⟩])
      [⟨[], .cap a, []⟩] := by
  have h₁ := (wordIsotopic_left_right (Coupon := Coupon) a m (-m)).appendRight (isPath_cap a)
  have h₂ := (wordIsotopic_curlPower_cap (Coupon := Coupon) a m).appendLeft (isPath_right a (-m))
  have h₃ := ((wordIsotopic_curlPower_add (Coupon := Coupon) a.flip (-m) m).whisker
    [a] []).appendRight (isPath_cap a)
  simp only [List.map_append, List.append_assoc, neg_add_cancel, curlPower_zero,
    List.map_nil, List.nil_append] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

private theorem isPath_turns (o : Bool) (s : List (TangleEnd κ)) (n : ℕ) :
    IsPath (Coupon := Coupon) s (List.replicate n (fullTurnWord o s)).flatten s := by
  induction n with
  | zero => rfl
  | succ n ih => exact IsPath.append (isPath_fullTurnWord o s) ih

/-- Full turns of the legs of a minimum are absorbed. -/
theorem wordIsotopic_cup_turns (o : Bool) (n : ℕ) :
    WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: (List.replicate n (fullTurnWord o [a, a.flip])).flatten)
      [⟨[], .cup a, []⟩] := by
  induction n with
  | zero => exact .refl (by simpa using isPath_cup a)
  | succ n ih =>
    have h := (wordIsotopic_fullTurnWord_natural o (isPath_cup (Coupon := Coupon) a)).appendRight
      (isPath_turns o [a, a.flip] n)
    have e : fullTurnWord (Coupon := Coupon) o ([] : List (TangleEnd κ)) = [] := rfl
    rw [e] at h
    simp only [List.cons_append, List.nil_append, List.replicate_succ, List.flatten_cons] at h ⊢
    exact h.trans ih

/-- Full turns of the legs of a maximum are absorbed. -/
theorem wordIsotopic_turns_cap (o : Bool) (n : ℕ) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] []
      ((List.replicate n (fullTurnWord o [a, a.flip])).flatten ++ [⟨[], .cap a, []⟩])
      [⟨[], .cap a, []⟩] := by
  induction n with
  | zero => exact .refl (by simpa using isPath_cap a)
  | succ n ih =>
    have h := (wordIsotopic_fullTurnWord_natural o (isPath_cap (Coupon := Coupon) a)).symm
    have h' := ih.appendLeft (isPath_fullTurnWord o [a, a.flip])
    have e : fullTurnWord (Coupon := Coupon) o ([] : List (TangleEnd κ)) = [] := rfl
    rw [e, List.append_nil] at h
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc] at h' ⊢
    exact h'.trans h

end Absorb

namespace Cluster

/-- The legs of a minimum are led through valid clusters to standard ones, the other points and
the point of the event standing. -/
theorem IsValid.exists_path_legs_minimum {a : TangleEnd κ}
    {C : Cluster (Coupon := Coupon) (Event.minimum a) ι} (h : C.IsValid) :
    ∃ γ : ℝ → Cluster (Coupon := Coupon) (Event.minimum a) ι,
      ContinuousOn γ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid) ∧ γ 0 = C ∧
      (∀ s, (γ s).others = C.others ∧ (γ s).centre = C.centre) ∧
      (∀ j, ((γ 1).above j).1.2 = 0 ∧
        ((γ 1).above j).2 = drawnFrame ((Event.minimum (Coupon := Coupon) a).tgt.get j)) ∧
      StrictMono fun j => ((γ 1).above j).1.1 := by
  obtain ⟨P, hP, hP0, hflat, hPs⟩ :=
    IsTurn.exists_path (p := C.above ⟨0, Nat.two_pos⟩) (q := C.above ⟨1, Nat.one_lt_two⟩)
      h.shaped a
  refine ⟨fun s => (C.others, C.centre, C.below, P s),
    (Continuous.prodMk continuous_const (continuous_const.prodMk
      (continuous_const.prodMk hP))).continuousOn, fun s hs => ?_, ?_, fun s => ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨h.isLevel_others, h.ne_centre, h.near_below, fun i j => ?_, (hPs s hs).1⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hPs s hs).2 j) (by norm_num)) ?_
    rcases max_choice ‖(C.above ⟨0, Nat.two_pos⟩).1‖ ‖(C.above ⟨1, Nat.one_lt_two⟩).1‖ with e | e
    · rw [e]; exact h.near_above i ⟨0, Nat.two_pos⟩
    · rw [e]; exact h.near_above i ⟨1, Nat.one_lt_two⟩
  · show (C.others, C.centre, C.below, P 0) = C
    obtain ⟨o, c, b, t⟩ := C
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    show P 0 = t
    rw [hP0]
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · rintro ⟨_ | _ | j, hj⟩
    exacts [⟨hflat.1, hflat.2.2.2.1⟩, ⟨hflat.2.1, hflat.2.2.2.2⟩,
      absurd hj (by simp [Event.tgt])]
  · rintro ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩ hij <;>
      first
        | exact hflat.2.2.1
        | (simp [Event.tgt] at hi hj hij ⊢)

/-- The legs of a maximum are led through valid clusters to standard ones, the other points and
the point of the event standing. -/
theorem IsValid.exists_path_legs_maximum {a : TangleEnd κ}
    {C : Cluster (Coupon := Coupon) (Event.maximum a) ι} (h : C.IsValid) :
    ∃ γ : ℝ → Cluster (Coupon := Coupon) (Event.maximum a) ι,
      ContinuousOn γ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid) ∧ γ 0 = C ∧
      (∀ s, (γ s).others = C.others ∧ (γ s).centre = C.centre) ∧
      (∀ j, ((γ 1).below j).1.2 = 0 ∧
        ((γ 1).below j).2 = drawnFrame ((Event.maximum (Coupon := Coupon) a).src.get j)) ∧
      StrictMono fun j => ((γ 1).below j).1.1 := by
  obtain ⟨P, hP, hP0, hflat, hPs⟩ :=
    IsTurn.exists_path (p := C.below ⟨0, Nat.two_pos⟩) (q := C.below ⟨1, Nat.one_lt_two⟩)
      h.shaped a
  refine ⟨fun s => (C.others, C.centre, P s, C.above),
    (Continuous.prodMk continuous_const (continuous_const.prodMk
      (hP.prodMk continuous_const))).continuousOn, fun s hs => ?_, ?_, fun s => ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨h.isLevel_others, h.ne_centre, fun i j => ?_, h.near_above, (hPs s hs).1⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hPs s hs).2 j) (by norm_num)) ?_
    rcases max_choice ‖(C.below ⟨0, Nat.two_pos⟩).1‖ ‖(C.below ⟨1, Nat.one_lt_two⟩).1‖ with e | e
    · rw [e]; exact h.near_below i ⟨0, Nat.two_pos⟩
    · rw [e]; exact h.near_below i ⟨1, Nat.one_lt_two⟩
  · show (C.others, C.centre, P 0, C.above) = C
    obtain ⟨o, c, b, t⟩ := C
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show P 0 = b
    rw [hP0]
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · rintro ⟨_ | _ | j, hj⟩
    exacts [⟨hflat.1, hflat.2.2.2.1⟩, ⟨hflat.2.1, hflat.2.2.2.2⟩,
      absurd hj (by simp [Event.src])]
  · rintro ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩ hij <;>
      first
        | exact hflat.2.2.1
        | (simp [Event.src] at hi hj hij ⊢)

end Cluster

end Canon.Skein.RibbonLevel

end
