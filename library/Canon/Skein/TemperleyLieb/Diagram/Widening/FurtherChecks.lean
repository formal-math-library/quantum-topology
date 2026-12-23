import Canon.Skein.TemperleyLieb.Diagram


noncomputable section

namespace TemperleyLiebDiagramFurtherChecks

open Finset TemperleyLieb

variable {n : ℕ}


theorem isThroughLine_iff_pair (d : NDiagram n) (x : Fin n ⊕ Fin n) :
    d.IsThroughLine x ↔ d.IsThroughLine (d.pair x) := by
  unfold NDiagram.IsThroughLine
  rw [d.pair_pair, ne_comm]

theorem pair_inr_eq_inl_iff (d : NDiagram n) (a b : Fin n) :
    d.pair (.inr b) = .inl a ↔ d.pair (.inl a) = .inr b := by
  constructor
  · intro h; rw [← h, d.pair_pair]
  · intro h; rw [← h, d.pair_pair]

theorem card_isThroughLine_inr (d : NDiagram n) :
    (univ.filter fun b : Fin n => (d.pair (.inr b)).isLeft).card =
      (univ.filter fun a : Fin n => (d.pair (.inl a)).isRight).card := by
  refine card_nbij' (fun b => Sum.elim id (fun _ => b) (d.pair (.inr b)))
    (fun a => Sum.elim (fun _ => a) id (d.pair (.inl a))) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    rcases h : d.pair (.inr b) with a | a
    · simp [(pair_inr_eq_inl_iff d a b).mp h]
    · simp [h] at hb
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    rcases h : d.pair (.inl a) with b | b
    · simp [h] at ha
    · simp [(pair_inr_eq_inl_iff d a b).mpr h]
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
    rcases h : d.pair (.inr b) with a | a
    · simp [h, (pair_inr_eq_inl_iff d a b).mp h]
    · simp [h] at hb
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
    rcases h : d.pair (.inl a) with b | b
    · simp [h] at ha
    · simp [h, (pair_inr_eq_inl_iff d a b).mpr h]

open Classical in
theorem card_isThroughLine (d : NDiagram n) :
    (univ.filter fun x => d.IsThroughLine x).card =
      2 * (univ.filter fun a : Fin n => d.IsThroughLine (.inl a)).card := by
  have hl : (univ.filter fun a : Fin n => d.IsThroughLine (.inl a)) =
      univ.filter fun a : Fin n => (d.pair (.inl a)).isRight := by
    ext a
    simp only [mem_filter, mem_univ, true_and, NDiagram.IsThroughLine, Sum.isLeft_inl]
    rcases h : d.pair (.inl a) with b | b <;> simp [h]
  have hr : (univ.filter fun b : Fin n => d.IsThroughLine (.inr b)) =
      univ.filter fun b : Fin n => (d.pair (.inr b)).isLeft := by
    ext b
    simp only [mem_filter, mem_univ, true_and, NDiagram.IsThroughLine, Sum.isLeft_inr]
    rcases h : d.pair (.inr b) with a | a <;> simp [h]
  have hs : (univ.filter fun x => d.IsThroughLine x).card =
      (univ.filter fun a : Fin n => d.IsThroughLine (.inl a)).card +
        (univ.filter fun b : Fin n => d.IsThroughLine (.inr b)).card := by
    simp only [card_filter, Fintype.sum_sum_type]
  rw [hs, hr, hl, card_isThroughLine_inr]
  ring


def leftHalfPair (d : NDiagram n) (i : Fin n) : Fin n :=
  Sum.elim id (fun _ => i) (d.pair (.inl i))

theorem leftHalfPair_of_inl (d : NDiagram n) {i k : Fin n} (h : d.pair (.inl i) = .inl k) :
    leftHalfPair d i = k := by
  simp [leftHalfPair, h]

theorem leftHalfPair_of_inr (d : NDiagram n) {i k : Fin n} (h : d.pair (.inl i) = .inr k) :
    leftHalfPair d i = i := by
  simp [leftHalfPair, h]

theorem leftHalfPair_pair (d : NDiagram n) (i : Fin n) :
    leftHalfPair d (leftHalfPair d i) = i := by
  rcases h : d.pair (.inl i) with k | k
  · rw [leftHalfPair_of_inl d h]
    have hk : d.pair (.inl k) = .inl i := by rw [← h, d.pair_pair]
    exact leftHalfPair_of_inl d hk
  · rw [leftHalfPair_of_inr d h, leftHalfPair_of_inr d h]

theorem leftHalfPair_under (d : NDiagram n) {i j : Fin n} (h₁ : i < j)
    (h₂ : j < leftHalfPair d i) :
    ∃ m : Fin n, d.pair (.inl j) = .inl m ∧ i < m ∧ m < leftHalfPair d i := by
  rcases hi : d.pair (.inl i) with k | k
  · rw [leftHalfPair_of_inl d hi] at h₂ ⊢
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
  · rw [leftHalfPair_of_inr d hi] at h₂
    exact absurd (h₁.trans h₂) (lt_irrefl _)

def leftHalf (d : NDiagram n) : HalfDiagram n where
  pair := leftHalfPair d
  pair_pair := leftHalfPair_pair d
  noncrossing i j h₁ h₂ := by
    obtain ⟨m, hm, h₃, h₄⟩ := leftHalfPair_under d h₁ h₂
    rw [leftHalfPair_of_inl d hm]
    exact ⟨h₃, h₄⟩
  defect_exposed i j h₁ h₂ := by
    obtain ⟨m, hm, -, -⟩ := leftHalfPair_under d h₁ h₂
    rw [leftHalfPair_of_inl d hm]
    intro e
    exact d.pair_ne (.inl j) (by rw [hm, e])

theorem mem_defects_leftHalf_iff (d : NDiagram n) (a : Fin n) :
    a ∈ (leftHalf d).defects ↔ d.IsThroughLine (.inl a) := by
  simp only [HalfDiagram.defects, mem_filter, mem_univ, true_and, NDiagram.IsThroughLine,
    Sum.isLeft_inl]
  change leftHalfPair d a = a ↔ _
  rcases h : d.pair (.inl a) with k | k
  · rw [leftHalfPair_of_inl d h]
    simp only [Sum.isLeft_inl, ne_eq, not_true_eq_false, iff_false]
    intro e
    exact d.pair_ne (.inl a) (by rw [h, e])
  · simp [leftHalfPair_of_inr d h]

open Classical in
theorem card_defects_leftHalf (d : NDiagram n) :
    (leftHalf d).defects.card = (univ.filter fun a : Fin n => d.IsThroughLine (.inl a)).card := by
  congr 1
  ext a
  rw [mem_defects_leftHalf_iff]
  simp

theorem lt_pair_of_defect (h : HalfDiagram n) {i j : Fin n} (hi : h.pair i = i)
    (hij : i < j) : i < h.pair j := by
  by_contra hc
  rw [not_lt] at hc
  rcases hc.lt_or_eq with hc | hc
  · exact h.defect_exposed (h.pair j) i hc (by rw [h.pair_pair]; exact hij) hi
  · have := congrArg h.pair hc
    rw [h.pair_pair, hi] at this
    subst this
    exact lt_irrefl _ hij

def gluePair (h : HalfDiagram n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  Sum.elim (fun i => if h.pair i = i then .inr i else .inl (h.pair i))
    (fun i => if h.pair i = i then .inl i else .inr (h.pair i))

theorem gluePair_gluePair (h : HalfDiagram n) (x : Fin n ⊕ Fin n) :
    gluePair h (gluePair h x) = x := by
  rcases x with i | i <;> by_cases hi : h.pair i = i
  · simp [gluePair, hi]
  · simp [gluePair, hi, h.pair_pair, Ne.symm hi]
  · simp [gluePair, hi]
  · simp [gluePair, hi, h.pair_pair, Ne.symm hi]

theorem gluePair_ne (h : HalfDiagram n) (x : Fin n ⊕ Fin n) : gluePair h x ≠ x := by
  rcases x with i | i <;> by_cases hi : h.pair i = i <;> simp [gluePair, hi]

theorem gluePair_noncrossing (h : HalfDiagram n) (x y : Fin n ⊕ Fin n)
    (h₁ : NDiagram.position n x < NDiagram.position n y)
    (h₂ : NDiagram.position n y < NDiagram.position n (gluePair h x)) :
    NDiagram.position n x < NDiagram.position n (gluePair h y) ∧
      NDiagram.position n (gluePair h y) < NDiagram.position n (gluePair h x) := by
  have pl : ∀ a : Fin n, NDiagram.position n (.inl a) = a := fun _ => rfl
  have pr : ∀ a : Fin n, NDiagram.position n (.inr a) = 2 * n - 1 - a := fun _ => rfl
  have gl : ∀ a : Fin n, gluePair h (.inl a) =
      if h.pair a = a then .inr a else .inl (h.pair a) := fun _ => rfl
  have gr : ∀ a : Fin n, gluePair h (.inr a) =
      if h.pair a = a then .inl a else .inr (h.pair a) := fun _ => rfl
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
          have := lt_pair_of_defect h hi h₁
          rw [Fin.lt_def] at this
          rw [gl, if_neg hj, pl]; omega
      · have := j.isLt
        rw [pr] at h₁ h₂
        by_cases hj : h.pair j = j
        · rw [gr, if_pos hj, pl]; omega
        · have := (h.pair j).isLt
          have := lt_pair_of_defect h hi (j := j) (by rw [Fin.lt_def]; omega)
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

def glue (h : HalfDiagram n) : NDiagram n where
  pair := gluePair h
  pair_pair := gluePair_gluePair h
  pair_ne := gluePair_ne h
  noncrossing := gluePair_noncrossing h

theorem leftHalf_glue (h : HalfDiagram n) : leftHalf (glue h) = h := by
  refine HalfDiagram.ext (funext fun i => ?_)
  change leftHalfPair (glue h) i = h.pair i
  by_cases hi : h.pair i = i
  · simp [leftHalfPair, glue, gluePair, hi]
  · simp [leftHalfPair, glue, gluePair, hi]

theorem leftHalf_surjective : Function.Surjective (leftHalf (n := n)) :=
  fun h => ⟨glue h, leftHalf_glue h⟩

end TemperleyLiebDiagramFurtherChecks
