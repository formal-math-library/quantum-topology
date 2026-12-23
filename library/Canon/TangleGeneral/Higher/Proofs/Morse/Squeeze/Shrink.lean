import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze

/-!
# Intervals shrunk in the last directions

About a moving point the intervals of the last time are shrunk by one rate and those of the last
`j` directions before it, the rows, by another; the others stay.  The new boxes lie in the given
ones, keep the point, and all is natural in the simplices.

## Main definitions

* `TangleGeneral.Higher.rowRate d j Rl Rr`: the rate of each direction.
* `TangleGeneral.Higher.shrinkRows`: the shrunk intervals.

## Main results

* `TangleGeneral.Higher.boxFamily_shrinkRows_subset`, `mem_boxFamily_shrinkRows`: boxes.
* `TangleGeneral.Higher.shrinkRows_spatial`, `shrinkRows_of_forall_eq_one`: naturality, rates one.
-/

open Set HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {d j l m : ℕ} {K : Fin (d + 1) → ℕ}

/-- The first of the last `j` directions before the last time. -/
def firstRow (d j : ℕ) : Fin (d + 1) := ⟨d - j, by omega⟩

/-- The rate of a direction: `Rl` for the last time, `Rr` for the rows and one for the others. -/
def rowRate (d j : ℕ) (Rl Rr : ExtSimplex l → ℝ) (i : Fin (d + 1)) : ExtSimplex l → ℝ :=
  if i = Fin.last d then Rl else if firstRow d j ≤ i then Rr else fun _ ↦ 1

variable {Rl Rr : ExtSimplex l → ℝ}

/-- The rate of the last time. -/
theorem rowRate_last : rowRate d j Rl Rr (Fin.last d) = Rl :=
  if_pos rfl

/-- The rate of a row. -/
theorem rowRate_row {i : Fin (d + 1)} (h : firstRow d j ≤ i) (hi : i ≠ Fin.last d) :
    rowRate d j Rl Rr i = Rr := by
  rw [rowRate, if_neg hi, if_pos h]

/-- The other directions keep their intervals. -/
theorem rowRate_of_lt {i : Fin (d + 1)} (h : i < firstRow d j) :
    rowRate d j Rl Rr i = fun _ ↦ 1 := by
  rw [rowRate, if_neg (h.trans_le (Fin.le_last _)).ne, if_neg h.not_ge]

/-- The rates are positive and at most one. -/
theorem rowRate_mem (hl : ∀ s, Rl s ∈ Ioc (0 : ℝ) 1) (hr : ∀ s, Rr s ∈ Ioc (0 : ℝ) 1)
    (i : Fin (d + 1)) (s : ExtSimplex l) : rowRate d j Rl Rr i s ∈ Ioc (0 : ℝ) 1 := by
  unfold rowRate
  split_ifs
  exacts [hl s, hr s, ⟨zero_lt_one, le_rfl⟩]

/-- The rates are smooth. -/
theorem isSmooth_rowRate (hl : ExtSimplex.IsSmooth Rl) (hr : ExtSimplex.IsSmooth Rr)
    (i : Fin (d + 1)) : ExtSimplex.IsSmooth (rowRate d j Rl Rr i) := by
  unfold rowRate
  split_ifs
  exacts [hl, hr, ExtSimplex.isSmooth_const 1]

/-- Rates pull back. -/
theorem rowRate_comp (f : ExtSimplex m → ExtSimplex l) (i : Fin (d + 1)) :
    rowRate d j (Rl ∘ f) (Rr ∘ f) i = rowRate d j Rl Rr i ∘ f := by
  unfold rowRate
  split_ifs <;> rfl

variable (I : ∀ i, IntSimplex (K i) l) (j : ℕ) (p : ExtSimplex l → Fin (d + 1) → ℝ)
  (hp : ∀ i, ExtSimplex.IsSmooth fun s ↦ p s i) (hRl : ExtSimplex.IsSmooth Rl)
  (hRr : ExtSimplex.IsSmooth Rr) (hl : ∀ s, Rl s ∈ Ioc (0 : ℝ) 1)
  (hr : ∀ s, Rr s ∈ Ioc (0 : ℝ) 1)

/-- **The intervals shrunk about a moving point**: the last time by `Rl`, the rows by `Rr`. -/
def shrinkRows : ∀ i, IntSimplex (K i) l := fun i ↦
  shrinkTimes (I i) (fun s ↦ p s i) (rowRate d j Rl Rr i) (hp i) (isSmooth_rowRate hRl hRr i)
    fun s ↦ (rowRate_mem hl hr i s).1

/-- The left ends. -/
theorem shrinkRows_a (i : Fin (d + 1)) (a : Fin (K i + 1)) (s : ExtSimplex l) :
    (shrinkRows I j p hp hRl hRr hl hr i).a a s =
      p s i + rowRate d j Rl Rr i s * ((I i).a a s - p s i) :=
  rfl

/-- The right ends. -/
theorem shrinkRows_b (i : Fin (d + 1)) (a : Fin (K i + 1)) (s : ExtSimplex l) :
    (shrinkRows I j p hp hRl hRr hl hr i).b a s =
      p s i + rowRate d j Rl Rr i s * ((I i).b a s - p s i) :=
  rfl

variable {I j p}

/-- The point stays in the boxes. -/
theorem mem_boxFamily_shrinkRows {s : ExtSimplex l} (hI : (p s, s) ∈ boxFamily I) :
    (p s, s) ∈ boxFamily (shrinkRows I j p hp hRl hRr hl hr) := fun i ↦ by
  obtain ⟨h₁, h₂⟩ := hI i
  have h₁ : (I i).a 0 s < p s i := h₁
  have h₂ : p s i < (I i).b (Fin.last _) s := h₂
  have := (rowRate_mem (j := j) hl hr i s).1
  simp only [shrinkRows_a, shrinkRows_b]
  constructor <;> nlinarith

/-- The new boxes lie in the given ones when the point does. -/
theorem boxFamily_shrinkRows_subset (hI : ∀ s, (p s, s) ∈ boxFamily I) :
    boxFamily (shrinkRows I j p hp hRl hRr hl hr) ⊆ boxFamily I := fun q hq i ↦ by
  obtain ⟨h₁, h₂⟩ := hI q.2 i
  have h₁ : (I i).a 0 q.2 < p q.2 i := h₁
  have h₂ : p q.2 i < (I i).b (Fin.last _) q.2 := h₂
  obtain ⟨h₃, h₄⟩ := hq i
  simp only [shrinkRows_a, shrinkRows_b] at h₃ h₄
  obtain ⟨h₀, h'⟩ := rowRate_mem (j := j) hl hr i q.2
  constructor <;> nlinarith

/-- At rates one nothing changes. -/
theorem shrinkRows_of_forall_eq_one (h1 : ∀ s, Rl s = 1) (h1' : ∀ s, Rr s = 1) :
    shrinkRows I j p hp hRl hRr hl hr = I := funext fun i ↦ by
  have e : ∀ s, rowRate d j Rl Rr i s = 1 := fun s ↦ by
    unfold rowRate
    split_ifs
    exacts [h1 s, h1' s, rfl]
  ext a s <;> simp [shrinkRows, shrinkTimes, e]

/-- **Shrinking commutes with pulling back.** -/
theorem shrinkRows_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i ↦ (shrinkRows I j p hp hRl hRr hl hr i).spatial f) =
      shrinkRows (fun i ↦ (I i).spatial f) j (p ∘ ExtSimplex.map f) (fun i ↦ (hp i).comp_map f)
        (hRl.comp_map f) (hRr.comp_map f) (fun _ ↦ hl _) fun _ ↦ hr _ := funext fun i ↦ by
  have e := congrFun (rowRate_comp (j := j) (Rl := Rl) (Rr := Rr) (ExtSimplex.map f) i)
  simp only [Function.comp_def] at e
  ext a s <;> simp [shrinkRows, shrinkTimes, e, IntSimplex.spatial]

end TangleGeneral.Higher
