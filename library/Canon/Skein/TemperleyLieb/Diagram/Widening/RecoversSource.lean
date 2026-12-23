import Canon.Skein.TemperleyLieb.Diagram.Sanity


noncomputable section
open Finset TemperleyLieb
namespace TemperleyLiebDiagramSanity

theorem exists_halfDiagram_left_cut {n : ℕ} (d : NDiagram n) :
    ∃ h : HalfDiagram n, ∀ i j : Fin n,
      h.pair i = j ↔ d.pair (.inl i) = .inl j ∨ (i = j ∧ (d.pair (.inl i)).isRight) := by
  obtain ⟨f, f_inl, f_inr⟩ : ∃ f : Fin n → Fin n,
      (∀ i k, d.pair (.inl i) = .inl k → f i = k) ∧
        ∀ i k, d.pair (.inl i) = .inr k → f i = i :=
    ⟨fun i => Sum.elim id (fun _ => i) (d.pair (.inl i)), fun i k e => by simp [e],
      fun i k e => by simp [e]⟩
  have under : ∀ i j : Fin n, i < j → j < f i →
      ∃ m : Fin n, d.pair (.inl j) = .inl m ∧ i < m ∧ m < f i := by
    intro i j h₁ h₂
    rcases hi : d.pair (.inl i) with k | k
    · rw [f_inl i k hi] at h₂ ⊢
      have hc := d.noncrossing (.inl i) (.inl j)
      rw [hi] at hc
      simp only [NDiagram.position, Sum.elim_inl] at hc
      have hc := hc h₁ h₂
      rcases hj : d.pair (.inl j) with m | m
      · rw [hj] at hc
        simp only [Sum.elim_inl] at hc
        exact ⟨m, rfl, hc.1, hc.2⟩
      · rw [hj] at hc
        simp only [Sum.elim_inr] at hc
        have := m.isLt
        have := k.isLt
        omega
    · rw [f_inr i k hi] at h₂
      exact absurd (h₁.trans h₂) (lt_irrefl _)
  refine ⟨⟨f, fun i => ?_, fun i j h₁ h₂ => ?_, fun i j h₁ h₂ => ?_⟩, fun i j => ?_⟩
  · rcases e : d.pair (.inl i) with k | k
    · rw [f_inl i k e]
      exact f_inl k i (by rw [← e, d.pair_pair])
    · rw [f_inr i k e, f_inr i k e]
  · obtain ⟨m, hm, h₃, h₄⟩ := under i j h₁ h₂
    rw [f_inl j m hm]
    exact ⟨h₃, h₄⟩
  · obtain ⟨m, hm, -, -⟩ := under i j h₁ h₂
    rw [f_inl j m hm]
    intro e
    exact d.pair_ne (.inl j) (by rw [hm, e])
  · show f i = j ↔ _
    rcases e : d.pair (.inl i) with k | k
    · rw [f_inl i k e]
      simp
    · rw [f_inr i k e]
      simp

theorem exists_halfDiagram_right_cut {n : ℕ} (d : NDiagram n) :
    ∃ h : HalfDiagram n, ∀ i j : Fin n,
      h.pair i = j ↔ d.pair (.inr i) = .inr j ∨ (i = j ∧ (d.pair (.inr i)).isLeft) := by
  obtain ⟨h, hh⟩ := exists_halfDiagram_left_cut d.reflect
  refine ⟨h, fun i j => ?_⟩
  rw [hh]
  simp only [NDiagram.reflect, Sum.swap_inl]
  rcases d.pair (.inr i) with k | k <;> simp

theorem exists_left_cut_eq_halfDiagram {n : ℕ} (h : HalfDiagram n) :
    ∃ d : NDiagram n, ∀ i j : Fin n,
      h.pair i = j ↔ d.pair (.inl i) = .inl j ∨ (i = j ∧ (d.pair (.inl i)).isRight) := by
  have below : ∀ i j : Fin n, h.pair i = i → i < j → i < h.pair j := by
    intro i j hi hij
    by_contra hc
    rw [not_lt] at hc
    rcases hc.lt_or_eq with hc | hc
    · exact h.defect_exposed (h.pair j) i hc (by rw [h.pair_pair]; exact hij) hi
    · have := congrArg h.pair hc
      rw [h.pair_pair, hi] at this
      subst this
      exact lt_irrefl _ hij
  obtain ⟨g, gl, gr⟩ : ∃ g : Fin n ⊕ Fin n → Fin n ⊕ Fin n,
      (∀ a, g (.inl a) = if h.pair a = a then .inr a else .inl (h.pair a)) ∧
        ∀ a, g (.inr a) = if h.pair a = a then .inl a else .inr (h.pair a) :=
    ⟨Sum.elim (fun a => if h.pair a = a then .inr a else .inl (h.pair a))
      (fun a => if h.pair a = a then .inl a else .inr (h.pair a)), fun _ => rfl, fun _ => rfl⟩
  have pl : ∀ a : Fin n, NDiagram.position n (.inl a) = a := fun _ => rfl
  have pr : ∀ a : Fin n, NDiagram.position n (.inr a) = 2 * n - 1 - a := fun _ => rfl
  have gg : ∀ x, g (g x) = x := by
    rintro (a | a) <;> by_cases ha : h.pair a = a
    · rw [gl, if_pos ha, gr, if_pos ha]
    · rw [gl, if_neg ha, gl, h.pair_pair, if_neg (fun e => ha e.symm)]
    · rw [gr, if_pos ha, gl, if_pos ha]
    · rw [gr, if_neg ha, gr, h.pair_pair, if_neg (fun e => ha e.symm)]
  have gne : ∀ x, g x ≠ x := by
    rintro (a | a) <;> by_cases ha : h.pair a = a
    · rw [gl, if_pos ha]; exact Sum.inr_ne_inl
    · rw [gl, if_neg ha]; exact fun e => ha (Sum.inl_injective e)
    · rw [gr, if_pos ha]; exact Sum.inl_ne_inr
    · rw [gr, if_neg ha]; exact fun e => ha (Sum.inr_injective e)
  have gnc : ∀ x y, NDiagram.position n x < NDiagram.position n y →
      NDiagram.position n y < NDiagram.position n (g x) →
      NDiagram.position n x < NDiagram.position n (g y) ∧
        NDiagram.position n (g y) < NDiagram.position n (g x) := by
    intro x y h₁ h₂
    rcases x with i | i
    · have := i.isLt
      have := (h.pair i).isLt
      by_cases hi : h.pair i = i
      · rw [gl, if_pos hi, pr] at h₂ ⊢
        rw [pl] at h₁ ⊢
        rcases y with j | j
        · have := j.isLt
          rw [pl] at h₁ h₂
          by_cases hj : h.pair j = j
          · rw [gl, if_pos hj, pr]; omega
          · have := (h.pair j).isLt
            have := below i j hi h₁
            rw [Fin.lt_def] at this
            rw [gl, if_neg hj, pl]; omega
        · have := j.isLt
          rw [pr] at h₁ h₂
          by_cases hj : h.pair j = j
          · rw [gr, if_pos hj, pl]; omega
          · have := (h.pair j).isLt
            have := below i j hi (by rw [Fin.lt_def]; omega)
            rw [Fin.lt_def] at this
            rw [gr, if_neg hj, pr]; omega
      · rw [gl, if_neg hi, pl] at h₂ ⊢
        rw [pl] at h₁ ⊢
        rcases y with j | j
        · rw [pl] at h₁ h₂
          have hc := h.noncrossing i j h₁ h₂
          have hd := h.defect_exposed i j h₁ h₂
          rw [gl, if_neg hd, pl]
          exact hc
        · have := j.isLt
          rw [pr] at h₁ h₂
          exfalso
          omega
    · have := i.isLt
      have := (h.pair i).isLt
      by_cases hi : h.pair i = i
      · rw [gr, if_pos hi, pl] at h₂
        rw [pr] at h₁
        exfalso
        omega
      · rw [gr, if_neg hi, pr] at h₂ ⊢
        rw [pr] at h₁ ⊢
        rcases y with j | j
        · have := j.isLt
          rw [pl] at h₁ h₂
          exfalso
          omega
        · have := j.isLt
          rw [pr] at h₁ h₂
          have hk : h.pair i < j := by rw [Fin.lt_def]; omega
          have hj : j < h.pair (h.pair i) := by rw [h.pair_pair, Fin.lt_def]; omega
          have hc := h.noncrossing (h.pair i) j hk hj
          have hd := h.defect_exposed (h.pair i) j hk hj
          rw [h.pair_pair, Fin.lt_def, Fin.lt_def] at hc
          have := (h.pair j).isLt
          rw [gr, if_neg hd, pr]
          omega
  refine ⟨⟨g, gg, gne, gnc⟩, fun i j => ?_⟩
  show h.pair i = j ↔ g (.inl i) = .inl j ∨ (i = j ∧ (g (.inl i)).isRight)
  rw [gl]
  by_cases hi : h.pair i = i
  · rw [if_pos hi, hi]
    simp
  · rw [if_neg hi]
    simp

theorem halfDiagram_zero_unique :
    Nonempty (HalfDiagram 0) ∧ ∀ h h' : HalfDiagram 0, h = h' :=
  ⟨⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩,
    fun _ _ => HalfDiagram.ext (funext fun i => i.elim0)⟩

end TemperleyLiebDiagramSanity
end
