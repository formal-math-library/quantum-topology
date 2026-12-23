import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsIn

/-!
# The corners of walls in

Walls over a wide window of the last time are walls over any intervals of the last time within it.
So a member between such walls over far intervals is so with either last times, and the given
intervals are inwards from the far ones when each of these is beyond its given one on its side.

## Main results

* `TangleGeneral.Higher.IsWalled.withLast`: a narrower window.
* `TangleGeneral.Higher.exists_wallsIn_corners`: **the corners of walls in.**
-/

open Set Function HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {side : ∀ i, Fin (K i + 1) → Bool} {M : BoxMember k n K} {B : WallBudget}

/-- **Walls over other intervals of the last time within the window.** -/
theorem IsWalled.withLast (h : IsWalled p side B M) {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (hlo : ∀ i, i ≠ Fin.last (k + n) → lo i = M.lo i)
    (hhi : ∀ i, i ≠ Fin.last (k + n) → hi i = M.hi i)
    (hl : M.lo (Fin.last (k + n)) 0 ≤ lo (Fin.last (k + n)) 0)
    (hh : hi (Fin.last (k + n)) (Fin.last _) ≤ M.hi (Fin.last (k + n)) (Fin.last _)) :
    IsWalled p side B { M with lo := lo, hi := hi } := by
  have e : ∀ r : Fin (k + n), r.castSucc ≠ Fin.last (k + n) := fun r ↦ (Fin.castSucc_lt_last r).ne
  exact
  { pos := h.pos
    centre_axis := h.centre_axis
    speed_axis := h.speed_axis
    across_axis := h.across_axis
    onto := h.onto
    symm := h.symm
    steep_pos := h.steep_pos
    gap_nonneg := h.gap_nonneg
    axis_span := fun r hr ↦ by simpa [hlo _ (e r), hhi _ (e r)] using h.axis_span r hr
    row_span := fun r hr X hX ↦ by
      simpa [hlo _ (e r), hhi _ (e r), BoxMember.base] using h.row_span r hr X hX
    high := fun X hX ↦ ⟨(sub_le_sub_right hh _).trans (h.high X hX).1,
      (sub_le_sub_left hl _).trans (h.high X hX).2⟩
    rise := fun X hX ↦ (sub_le_sub_left hl _).trans (h.rise X hX)
    row := fun r hr j X hX ↦ by
      simpa [hlo _ (e r), hhi _ (e r), BoxMember.base] using h.row r hr j X hX
    avoid := fun r hr j X hX ↦ by
      simpa [hlo _ (e r), hhi _ (e r), BoxMember.base] using h.avoid r hr j X hX
    neg := h.neg
    confined := h.confined }

variable {l : ℕ} {J₀ J₁ : ∀ i, IntSimplex (K i) l} {s : ExtSimplex l}

/-- **The given intervals are inwards** from far ones beyond them on their sides, with intervals on
both sides in each direction before the last time. -/
theorem isOutward_of_beyond
    (hends : ∀ i, i ≠ Fin.last (k + n) → side i 0 = false ∧ side i (Fin.last _) = true)
    (hup : ∀ i j, i ≠ Fin.last (k + n) → side i j = true → (J₁ i).b j s ≤ (J₀ i).a j s)
    (hdown : ∀ i j, i ≠ Fin.last (k + n) → side i j = false → (J₀ i).b j s ≤ (J₁ i).a j s) :
    IsOutward side (fun i j ↦ (J₁ i).a j s) (fun i j ↦ (J₁ i).b j s)
      (Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
        fun j ↦ (J₁ (Fin.last (k + n))).a j s)
      (Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
        fun j ↦ (J₁ (Fin.last (k + n))).b j s) := by
  refine ⟨fun i j hj ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_, fun j ↦ by simp, fun j ↦ by simp⟩ <;>
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi <;> simp [*]
  · exact ((J₁ i).lt j s).le.trans (hup i j hi hj)
  · exact (hdown i j hi hj).trans ((J₁ i).lt j s).le
  · obtain ⟨h₀, h₁⟩ := hends i hi
    exact ⟨((J₀ i).lt 0 s).le.trans (hdown i 0 hi h₀),
      (hup i _ hi h₁).trans ((J₀ i).lt _ s).le⟩

/-- **The corners of walls in**, from walls over a wide window over the far intervals and walls
over the given ones. -/
theorem exists_wallsIn_corners {B₀ : WallBudget} {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (hwide : IsWalled p side B { M with lo := lo, hi := hi })
    (hlo : ∀ i, i ≠ Fin.last (k + n) → lo i = fun j ↦ (J₀ i).a j s)
    (hhi : ∀ i, i ≠ Fin.last (k + n) → hi i = fun j ↦ (J₀ i).b j s)
    (hwindow : ∀ J ∈ ({J₀, J₁} : Set _),
      lo (Fin.last (k + n)) 0 ≤ (J (Fin.last (k + n))).a 0 s ∧
        (J (Fin.last (k + n))).b (Fin.last _) s ≤ hi (Fin.last (k + n)) (Fin.last _))
    (hfold : IsWalledFold side
      { M with lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s })
    (hend : IsWalled p side B₀
      { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s })
    (hendFold : IsWalledFold side
      { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s })
    (hends : ∀ i, i ≠ Fin.last (k + n) → side i 0 = false ∧ side i (Fin.last _) = true)
    (hup : ∀ i j, i ≠ Fin.last (k + n) → side i j = true → (J₁ i).b j s ≤ (J₀ i).a j s)
    (hdown : ∀ i j, i ≠ Fin.last (k + n) → side i j = false → (J₀ i).b j s ≤ (J₁ i).a j s) :
    let lo' := Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
      fun j ↦ (J₁ (Fin.last (k + n))).a j s
    let hi' := Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
      fun j ↦ (J₁ (Fin.last (k + n))).b j s
    (IsWalled p side B { M with lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s } ∧
      IsWalledFold side { M with lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s }) ∧
    (IsWalled p side B { M with lo := lo', hi := hi' } ∧
      IsWalledFold side { M with lo := lo', hi := hi' }) ∧
    (IsWalled p side B₀ { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s } ∧
      IsWalledFold side { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s }) ∧
    IsOutward side (fun i j ↦ (J₁ i).a j s) (fun i j ↦ (J₁ i).b j s) lo' hi' := by
  intro lo' hi'
  have h₀ := hwindow J₀ (mem_insert _ _)
  have h₁ := hwindow J₁ (mem_insert_of_mem _ rfl)
  have ho := isOutward_of_beyond hends hup hdown
  refine ⟨⟨hwide.withLast (fun i hne ↦ (hlo i hne).symm) (fun i hne ↦ (hhi i hne).symm) h₀.1 h₀.2,
    hfold⟩, ⟨hwide.withLast (fun i hne ↦ by simp [lo', hlo i hne, hne])
      (fun i hne ↦ by simp [hi', hhi i hne, hne]) (by simpa [lo'] using h₁.1)
      (by simpa [hi'] using h₁.2), ?_⟩, ⟨hend, hendFold⟩, ho⟩
  -- over the far intervals the fold of the given ones holds
  refine ⟨fun r hr j X ↦ ?_, fun X hX j ↦ by simpa [lo', hi'] using hendFold.last X hX j⟩
  have hne : r.castSucc ≠ Fin.last (k + n) := (Fin.castSucc_lt_last r).ne
  simp only [lo', hi', Function.update_self, Function.update_of_ne hne]
  exact ⟨fun e hX ↦ (hendFold.first r hr j X).1 e
      ((((J₁ r.castSucc).lt j s).le.trans (hup _ j hne e)).trans hX),
    fun e hX ↦ (hendFold.first r hr j X).2 e
      (hX.trans ((hdown _ j hne e).trans ((J₁ r.castSucc).lt j s).le))⟩

end TangleGeneral.Higher
