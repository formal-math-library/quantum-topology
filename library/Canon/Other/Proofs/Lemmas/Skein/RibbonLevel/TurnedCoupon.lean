import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# Whole turns of a coupon taken out

Round a coupon the legs may make whole turns about the vertical, one way below and back above.
As functions of a parameter and of the angle the levels form periodic families, so the turns are
moved along the parameter to a standard coupon, and cancel there.

## Main statements

* `Canon.Skein.RibbonLevel.wordIsotopic_turns`: whole turns cancel round a word if single ones do.
* `Canon.Skein.RibbonLevel.wordIsotopic_turns_push`: turns are carried along a path.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {ι' : Type w'} [Fintype ι] [Fintype ι'] {e : ι → TangleEnd κ} {e' : ι' → TangleEnd κ}

/-- The word of a path run through after an affine change of the parameter. -/
private theorem isLevelWord_affine {P : ℝ → Level ι} (hP : Continuous P) (hl : ∀ t, IsLevel (P t))
    {a b : ℝ} (hab : a ≤ b) :
    IsLevelWord e P a b
      (levelWord (Coupon := Coupon) e (fun u => P (a + u * (b - a))) 0 1) := by
  have h := (isLevelWord_levelWord (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
    (hP.comp (f := fun u : ℝ => a + u * (b - a))
        (by fun_prop)).continuousOn fun _ _ => hl _).of_comp
    (φ := fun u : ℝ => a + u * (b - a)) (by fun_prop)
    fun x _ y _ hxy => by nlinarith
  simpa [Function.comp_def] using h

private theorem wordIsotopic_turns_natural {P : ℝ → Level ι} {P' : ℝ → Level ι'}
    (hP : Continuous P) (hl : ∀ t, IsLevel (P t)) (hper : Function.Periodic P 1)
    (hP' : Continuous P') (hl' : ∀ t, IsLevel (P' t)) (hper' : Function.Periodic P' 1)
    {v : List (Slice κ Coupon)}
    (h : WordIsotopic (levelEnds e (P 0)) (levelEnds e' (P' 0))
      (levelWord e (fun u => P (u - 1)) 0 1 ++ (v ++ levelWord e' P' 0 1)) v) (n : ℕ) :
    WordIsotopic (levelEnds e (P 0)) (levelEnds e' (P' 0))
      (levelWord e (fun u => P (n * (u - 1))) 0 1 ++ (v ++ levelWord e' (fun u => P' (n * u)) 0 1))
      v := by
  have hv := h.isPath_right
  have hz : ∀ m : ℕ, P (-(m : ℝ)) = P 0 ∧ P' m = P' 0 := fun m =>
    ⟨by simpa using hper.sub_nat_mul_eq (x := (0 : ℝ)) m,
      by simpa using hper'.nat_mul_eq m⟩
  induction n with
  | zero =>
    have e1 := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e)
      (zero_le_one (α := ℝ)) (γ := fun _ => P 0) continuousOn_const fun _ _ => hl 0) (hl 0)
      fun _ _ => rfl
    have e2 := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e')
      (zero_le_one (α := ℝ)) (γ := fun _ => P' 0) continuousOn_const fun _ _ => hl' 0) (hl' 0)
      fun _ _ => rfl
    simpa using e1.append (e2.appendLeft hv)
  | succ n ih =>
    -- the turns split into those of `n` and one more at the outside
    have a1 : IsLevelWord e P (-(↑(n + 1) : ℝ)) (-(n : ℝ))
        (levelWord (Coupon := Coupon) e (fun u => P (u - 1)) 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e) hP hl
        (a := -(↑(n + 1) : ℝ)) (b := -(n : ℝ)) (by push_cast; linarith)
      have he : (fun u : ℝ => P (-(↑(n + 1) : ℝ) + u * (-(n : ℝ) - -(↑(n + 1) : ℝ)))) =
          fun u => P (u - 1) := funext fun u => by
        rw [← hper.sub_nat_mul_eq (x := u - 1) n]
        push_cast; ring_nf
      rwa [he] at this
    have a2 : IsLevelWord e P (-(n : ℝ)) 0
        (levelWord (Coupon := Coupon) e (fun u => P (n * (u - 1))) 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e) hP hl
        (a := -(n : ℝ)) (b := 0) (by simp)
      have he : (fun u : ℝ => P (-(n : ℝ) + u * (0 - -(n : ℝ)))) = fun u => P (n * (u - 1)) :=
        funext fun u => by ring_nf
      rwa [he] at this
    have a3 : IsLevelWord e P (-(↑(n + 1) : ℝ)) 0
        (levelWord (Coupon := Coupon) e (fun u => P (↑(n + 1) * (u - 1))) 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e) hP hl
        (a := -(↑(n + 1) : ℝ)) (b := 0) (neg_nonpos.2 (Nat.cast_nonneg _))
      have he : (fun u : ℝ => P (-(↑(n + 1) : ℝ) + u * (0 - -(↑(n + 1) : ℝ)))) =
          fun u => P (↑(n + 1) * (u - 1)) := funext fun u => by ring_nf
      rwa [he] at this
    have b1 : IsLevelWord e' P' (n : ℝ) (↑(n + 1) : ℝ)
        (levelWord (Coupon := Coupon) e' P' 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e') hP' hl'
        (a := (n : ℝ)) (b := ↑(n + 1)) (by push_cast; linarith)
      have he : (fun u : ℝ => P' ((n : ℝ) + u * ((↑(n + 1) : ℝ) - n))) = P' := funext fun u => by
        refine Eq.trans ?_ (hper'.nat_mul n u)
        push_cast; ring_nf
      rwa [he] at this
    have b2 : IsLevelWord e' P' 0 (n : ℝ)
        (levelWord (Coupon := Coupon) e' (fun u => P' (n * u)) 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e') hP' hl'
        (a := 0) (b := (n : ℝ)) (by simp)
      have he : (fun u : ℝ => P' (0 + u * ((n : ℝ) - 0))) = fun u => P' (n * u) :=
        funext fun u => by ring_nf
      rwa [he] at this
    have b3 : IsLevelWord e' P' 0 (↑(n + 1) : ℝ)
        (levelWord (Coupon := Coupon) e' (fun u => P' (↑(n + 1) * u)) 0 1) := by
      have := isLevelWord_affine (Coupon := Coupon) (e := e') hP' hl'
        (a := 0) (b := (↑(n + 1) : ℝ)) (Nat.cast_nonneg _)
      have he : (fun u : ℝ => P' (0 + u * ((↑(n + 1) : ℝ) - 0))) =
          fun u => P' (↑(n + 1) * u) := funext fun u => by ring_nf
      rwa [he] at this
    have A := a3.wordIsotopic (a1.append a2)
    have B := b3.wordIsotopic (b2.append b1)
    rw [(hz (n + 1)).1] at A
    rw [(hz (n + 1)).2] at B
    have hT : IsPath (Coupon := Coupon) (levelEnds e (P 0))
        (levelWord e (fun u => P (u - 1)) 0 1) (levelEnds e (P 0)) := by
      have := a1.isPath
      rwa [(hz n).1, (hz (n + 1)).1] at this
    have hT' : IsPath (Coupon := Coupon) (levelEnds e' (P' 0))
        (levelWord e' P' 0 1) (levelEnds e' (P' 0)) := by
      have := b1.isPath
      rwa [(hz n).2, (hz (n + 1)).2] at this
    have step1 := A.append (B.appendLeft hv)
    have step2 := (ih.appendRight hT').appendLeft hT
    simp only [List.append_assoc] at step1 step2 h ⊢
    exact (step1.trans step2).trans h

/-- Whole turns below and above a word cancel if single turns of both senses do. -/
theorem wordIsotopic_turns {P : ℝ → Level ι} {P' : ℝ → Level ι'}
    (hP : Continuous P) (hl : ∀ t, IsLevel (P t)) (hper : Function.Periodic P 1)
    (hP' : Continuous P') (hl' : ∀ t, IsLevel (P' t)) (hper' : Function.Periodic P' 1)
    {v : List (Slice κ Coupon)}
    (h : ∀ σ ∈ ({1, -1} : Set ℝ), WordIsotopic (levelEnds e (P 0)) (levelEnds e' (P' 0))
      (levelWord e (fun u => P (σ * (1 - u))) 0 1 ++
        (v ++ levelWord e' (fun u => P' (σ * u)) 0 1)) v) (m : ℤ) :
    WordIsotopic (levelEnds e (P 0)) (levelEnds e' (P' 0))
      (levelWord e (fun u => P (m * (1 - u))) 0 1 ++
        (v ++ levelWord e' (fun u => P' (m * u)) 0 1)) v := by
  have key : ∀ σ ∈ ({1, -1} : Set ℝ), ∀ n : ℕ, WordIsotopic (levelEnds e (P 0))
      (levelEnds e' (P' 0)) (levelWord e (fun u => P (σ * n * (1 - u))) 0 1 ++
        (v ++ levelWord e' (fun u => P' (σ * n * u)) 0 1)) v := by
    intro σ hσ n
    have hs : Function.Periodic (fun t => P (-σ * t)) 1 ∧
        Function.Periodic (fun t => P' (σ * t)) 1 := by
      rcases hσ with rfl | rfl <;> constructor <;> intro t <;> simp only
      · rw [show -(1 : ℝ) * (t + 1) = -1 * t - 1 by ring, hper.sub_eq]
      · rw [show (1 : ℝ) * (t + 1) = 1 * t + 1 by ring, hper']
      · rw [show -(-1 : ℝ) * (t + 1) = -(-1) * t + 1 by ring, hper]
      · rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring, hper'.sub_eq]
    have := wordIsotopic_turns_natural (e := e) (e' := e') (P := fun t => P (-σ * t))
      (P' := fun t => P' (σ * t)) (hP.comp (continuous_const_mul _)) (fun t => hl _) hs.1
      (hP'.comp (continuous_const_mul _)) (fun t => hl' _) hs.2 (v := v)
      (by
        have e0 : (fun u : ℝ => P (-σ * (u - 1))) = fun u => P (σ * (1 - u)) := by
          funext u; ring_nf
        have := h σ hσ
        rw [← e0] at this
        simpa only [mul_zero] using this) n
    have e1 : (fun u : ℝ => P (-σ * (n * (u - 1)))) = fun u => P (σ * n * (1 - u)) := by
      funext u; ring_nf
    have e2 : (fun u : ℝ => P' (σ * (n * u))) = fun u => P' (σ * n * u) := by
      funext u; ring_nf
    simp only [mul_zero] at this
    rwa [e1, e2] at this
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using key 1 (by simp) n
  · simpa using key (-1) (by simp) n

/-- Turns are carried along a path to its other end, below and back above. -/
theorem wordIsotopic_turns_push {H : ℝ × ℝ → Level ι} {H' : ℝ × ℝ → Level ι'}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hl : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, IsLevel (H x))
    (hper : ∀ s, Function.Periodic (fun t => H (s, t)) 1)
    (hH' : ContinuousOn H' (Icc 0 1 ×ˢ univ))
    (hl' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, IsLevel (H' x))
    (hper' : ∀ s, Function.Periodic (fun t => H' (s, t)) 1) {v : List (Slice κ Coupon)} (m : ℤ)
    (h : WordIsotopic (levelEnds e (H (1, 0))) (levelEnds e' (H' (1, 0)))
      (levelWord e (fun u => H (1, m * (1 - u))) 0 1 ++
        (v ++ levelWord e' (fun u => H' (1, m * u)) 0 1)) v) :
    WordIsotopic (levelEnds e (H (0, 0))) (levelEnds e' (H' (0, 0)))
      (levelWord e (fun u => H (0, m * (1 - u))) 0 1 ++
        ((levelWord e (fun s => H (s, 0)) 0 1 ++ v ++
          levelWord e' (fun s => H' (1 - s, 0)) 0 1) ++
          levelWord e' (fun u => H' (0, m * u)) 0 1))
      (levelWord e (fun s => H (s, 0)) 0 1 ++ v ++
        levelWord e' (fun s => H' (1 - s, 0)) 0 1) := by
  have hm : ∀ s, H (s, (m : ℝ)) = H (s, 0) ∧ H' (s, (m : ℝ)) = H' (s, 0) := fun s =>
    ⟨by simpa using (hper s).int_mul_eq m, by simpa using (hper' s).int_mul_eq m⟩
  set G : ℝ × ℝ → Level ι := fun x => H (x.2, m * (1 - x.1)) with hG
  set G' : ℝ × ℝ → Level ι' := fun x => H' (1 - x.1, m * x.2) with hG'
  have hsub : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ((x.2, (m : ℝ) * (1 - x.1)) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((1 - x.1, (m : ℝ) * x.2) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun x hx =>
    ⟨⟨hx.2, trivial⟩, ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, trivial⟩⟩
  have hcG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) :=
    hH.comp (by fun_prop) fun x hx => (hsub x hx).1
  have hcG' : ContinuousOn G' (Icc 0 1 ×ˢ Icc 0 1) :=
    hH'.comp (by fun_prop) fun x hx => (hsub x hx).2
  have hlG : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (G x) := fun x hx =>
    hl _ (hsub x hx).1
  have hlG' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (G' x) := fun x hx =>
    hl' _ (hsub x hx).2
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have ex : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      IsLevelWord e (fun s => G (s, u)) 0 1
        (levelWord (Coupon := Coupon) e (fun s => G (s, u)) 0 1) ∧
      IsLevelWord e (fun s => G (u, s)) 0 1
        (levelWord (Coupon := Coupon) e (fun s => G (u, s)) 0 1) ∧
      IsLevelWord e' (fun s => G' (s, u)) 0 1
        (levelWord (Coupon := Coupon) e' (fun s => G' (s, u)) 0 1) ∧
      IsLevelWord e' (fun s => G' (u, s)) 0 1
        (levelWord (Coupon := Coupon) e' (fun s => G' (u, s)) 0 1) := fun {u} hu =>
    ⟨isLevelWord_levelWord zero_le_one
        (hcG.comp (Continuous.prodMk_left u).continuousOn fun _ hs => ⟨hs, hu⟩)
        fun _ hs => hlG _ ⟨hs, hu⟩,
      isLevelWord_levelWord zero_le_one
        (hcG.comp (Continuous.prodMk_right u).continuousOn fun _ hs => ⟨hu, hs⟩)
        fun _ hs => hlG _ ⟨hu, hs⟩,
      isLevelWord_levelWord zero_le_one
        (hcG'.comp (Continuous.prodMk_left u).continuousOn fun _ hs => ⟨hs, hu⟩)
        fun _ hs => hlG' _ ⟨hs, hu⟩,
      isLevelWord_levelWord zero_le_one
        (hcG'.comp (Continuous.prodMk_right u).continuousOn fun _ hs => ⟨hu, hs⟩)
        fun _ hs => hlG' _ ⟨hu, hs⟩⟩
  have sq := wordIsotopic_square zero_le_one zero_le_one hcG hlG (ex h0).1 (ex h1).2.1 (ex h0).2.1
    (ex h1).1
  have sq' := wordIsotopic_square zero_le_one zero_le_one hcG' hlG' (ex h0).2.2.1 (ex h1).2.2.2
    (ex h0).2.2.2 (ex h1).2.2.1
  simp only [hG, hG', sub_zero, sub_self, mul_one, mul_zero, hm] at sq sq'
  have hV := isLevelWord_levelWord (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
    (γ := fun s => H (s, 0))
    (hH.comp (Continuous.prodMk_left 0).continuousOn fun _ hs => ⟨hs, trivial⟩)
    fun _ hs => hl _ ⟨hs, trivial⟩
  have hV' : IsLevelWord e' (fun s => H' (1 - s, 0)) 0 1
      (levelWord (Coupon := Coupon) e' (fun s => H' (1 - s, 0)) 0 1) := by
    simpa [hG', hm] using (ex h0).2.2.1
  have hT : IsPath (Coupon := Coupon) (levelEnds e (H (0, 0)))
      (levelWord e (fun u => H (0, m * (1 - u))) 0 1) (levelEnds e (H (0, 0))) := by
    simpa [hG, hm] using (ex h0).1.isPath
  have hP := h.isPath_right
  have t1 := (sq'.appendLeft hP).appendLeft (hT.append hV.isPath)
  have hA : IsPath (Coupon := Coupon) (levelEnds e' (H' (1, 0)))
      (levelWord e' (fun u => H' (1, m * u)) 0 1) (levelEnds e' (H' (1, 0))) := by
    simpa [hG', hm] using (ex h0).2.2.2.isPath
  have hP' : IsPath (Coupon := Coupon) (levelEnds e' (H' (1, 0)))
      (levelWord e' (fun s => H' (1 - s, 0)) 0 1) (levelEnds e' (H' (0, 0))) := by
    simpa using hV'.isPath
  have t2 := sq.appendRight (hP.append (hA.append hP'))
  have t3 := (h.appendRight hP').appendLeft (by simpa using hV.isPath :
    IsPath (Coupon := Coupon) (levelEnds e (H (0, 0))) _ (levelEnds e (H (1, 0))))
  simp only [List.append_assoc] at t1 t2 t3 ⊢
  exact (t1.trans t2).trans t3

end Canon.Skein.RibbonLevel

end
