import Canon.Published.Young.TableauOfSize
import Mathlib

/-!
# Tests for the standard Young tableaux with a given number of cells

* The shape of a tableau with `n` cells has `n` cells.
* A tableau is the same as the list of its cells, in the order of their numbers. The lists that occur
  are those without repetitions in which every cell comes after all cells above it and to its left,
  which are the paths in Young's lattice.
* There are `1, 1, 2, 4` standard Young tableaux with `0, 1, 2, 3` cells, as many as involutions in
  the symmetric group.
-/

namespace Published.Young

namespace TableauOfSizeSanity

variable {n : ℕ}

/-- The cell with the number `k` of a standard Young tableau. -/
def cell (t : TableauOfSize n) (k : Fin n) : ℕ × ℕ :=
  (t.filling.1.symm k).1

/-- The shape of a standard Young tableau consists of its cells. -/
theorem mem_shape_iff (t : TableauOfSize n) (c : ℕ × ℕ) : c ∈ t.shape ↔ ∃ k, cell t k = c := by
  refine ⟨fun h => ⟨t.filling.1 ⟨c, h⟩, by simp [cell]⟩, ?_⟩
  rintro ⟨k, rfl⟩
  exact (t.filling.1.symm k).2

/-- Property. The shape of a standard Young tableau with `n` cells has `n` cells. -/
theorem card_shape (t : TableauOfSize n) : t.shape.card = n := by
  simpa using Fintype.card_congr t.filling.1

/-- Property. A standard Young tableau is determined by the list of its cells. -/
theorem cell_injective : Function.Injective (cell (n := n)) := by
  rintro ⟨μ, f⟩ ⟨ν, g⟩ h
  obtain rfl : μ = ν := by
    ext c
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shape_iff ⟨μ, f⟩, mem_shape_iff ⟨ν, g⟩,
      h]
  congr 1
  exact Subtype.ext (Equiv.symm_bijective.1 (Equiv.ext fun k => Subtype.ext (congrFun h k)))

/-- A list of cells without repetitions in which every cell comes after all cells above it and to its
left. -/
def IsPath (f : Fin n → ℕ × ℕ) : Prop :=
  Function.Injective f ∧ ∀ k d, d ≤ f k → ∃ j ≤ k, f j = d

/-- Property. The standard Young tableaux are the paths in Young's lattice. -/
theorem range_cell : Set.range (cell (n := n)) = {f | IsPath f} := by
  ext f
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨fun i j h => t.filling.1.symm.injective (Subtype.ext h), fun k d hd => ?_⟩
    have hk : cell t k ∈ t.shape := (mem_shape_iff t _).2 ⟨k, rfl⟩
    have h1 : (d.1, (cell t k).2) ∈ t.shape := t.shape.isLowerSet ⟨hd.1, le_rfl⟩ hk
    have h2 : d ∈ t.shape := t.shape.isLowerSet hd hk
    refine ⟨t.filling.1 ⟨d, h2⟩, ?_, by simp [cell]⟩
    have e : t.filling.1 ⟨cell t k, hk⟩ = k := t.filling.1.apply_symm_apply k
    have e1 : t.filling.1 ⟨d, h2⟩ ≤ t.filling.1 ⟨_, h1⟩ := by
      rcases hd.2.lt_or_eq with h | h
      · exact (t.filling.2.1 ⟨d, h2⟩ ⟨_, h1⟩ rfl h).le
      · exact le_of_eq (congrArg _ (Subtype.ext (Prod.ext rfl h)))
    have e2 : t.filling.1 ⟨_, h1⟩ ≤ t.filling.1 ⟨cell t k, hk⟩ := by
      rcases hd.1.lt_or_eq with h | h
      · exact (t.filling.2.2 ⟨_, h1⟩ ⟨_, hk⟩ rfl h).le
      · exact le_of_eq (congrArg _ (Subtype.ext (Prod.ext h rfl)))
    exact e ▸ e1.trans e2
  · rintro ⟨hf, h⟩
    let μ : YoungDiagram := ⟨Finset.univ.image f, fun c d hdc hc => by
      obtain ⟨k, rfl⟩ : ∃ k, f k = c := by simpa using hc
      obtain ⟨j, -, rfl⟩ := h k d hdc
      simp⟩
    let e : Fin n ≃ μ.cells := Equiv.ofBijective (fun k => ⟨f k, by simp [μ]⟩)
      ⟨fun i j hij => hf (congrArg Subtype.val hij), fun ⟨c, hc⟩ => by
        obtain ⟨k, rfl⟩ : ∃ k, f k = c := by simpa [μ] using hc
        exact ⟨k, rfl⟩⟩
    have he (c d : μ.cells) (hcd : c.1 ≤ d.1) (hne : c ≠ d) : e.symm c < e.symm d := by
      obtain ⟨i, rfl⟩ := e.surjective c
      obtain ⟨k, rfl⟩ := e.surjective d
      obtain ⟨j, hjk, hj⟩ := h k _ hcd
      obtain rfl : j = i := hf hj
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hjk.lt_of_ne fun h => hne (congrArg e h)
    exact ⟨⟨μ, e.symm, fun c d h1 h2 => he c d ⟨h1.le, h2.le⟩ fun h => h2.ne (by rw [h]),
      fun c d h1 h2 => he c d ⟨h2.le, h1.le⟩ fun h => h2.ne (by rw [h])⟩, rfl⟩

/-- The cell with the number `k` lies in one of the first `k + 1` rows and columns. -/
theorem IsPath.le {f : Fin n → ℕ × ℕ} (hf : IsPath f) (k : Fin n) :
    (f k).1 ≤ k ∧ (f k).2 ≤ k := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have h (d : ℕ × ℕ) (hd : d ≤ f k) (hne : d ≠ f k) : d.1 < k ∧ d.2 < k := by
      obtain ⟨j, hj, rfl⟩ := hf.2 k d hd
      have hjk : j < k := hj.lt_of_ne fun h => hne (congrArg f h)
      exact ⟨(ih j hjk).1.trans_lt hjk, (ih j hjk).2.trans_lt hjk⟩
    constructor
    · by_contra! hlt
      exact absurd (h (k, (f k).2) ⟨hlt.le, le_rfl⟩ fun e => hlt.ne (congrArg Prod.fst e)).1
        (lt_irrefl _)
    · by_contra! hlt
      exact absurd (h ((f k).1, k) ⟨le_rfl, hlt.le⟩ fun e => hlt.ne (congrArg Prod.snd e)).2
        (lt_irrefl _)

/-- The standard Young tableaux with `n` cells are as many as the paths in a square. -/
theorem card_eq (n : ℕ) : Nat.card (TableauOfSize n) =
    Fintype.card {f : Fin n → Fin n × Fin n //
      (∀ i j, f i = f j → i = j) ∧ ∀ k d, d ≤ f k → ∃ j ≤ k, f j = d} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.ofInjective cell cell_injective).trans
    ((Equiv.setCongr range_cell).trans (Equiv.ofBijective (fun f => ⟨fun k =>
      (⟨(f.1 k).1, (f.2.le k).1.trans_lt k.2⟩, ⟨(f.1 k).2, (f.2.le k).2.trans_lt k.2⟩), ?_, ?_⟩)
      ⟨?_, ?_⟩)))
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact f.2.1 (Prod.ext h.1 h.2)
  · rintro k ⟨a, b⟩ hd
    obtain ⟨j, hj, h⟩ := f.2.2 k (a, b) hd
    exact ⟨j, hj, Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  · intro f g h
    refine Subtype.ext (funext fun k => ?_)
    have := congrFun (congrArg Subtype.val h) k
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact Prod.ext this.1 this.2
  · rintro ⟨g, h1, h2⟩
    refine ⟨⟨fun k => ((g k).1, (g k).2), fun i j h => h1 i j ?_, fun k d hd => ?_⟩, rfl⟩
    · simp only [Prod.mk.injEq, Fin.val_inj] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨j, hj, h⟩ := h2 k (⟨d.1, hd.1.trans_lt (g k).1.2⟩, ⟨d.2, hd.2.trans_lt (g k).2.2⟩) hd
      exact ⟨j, hj, by simp [h]⟩

/-- Value. There are `1, 1, 2, 4` standard Young tableaux with `0, 1, 2, 3` cells. -/
theorem card_values : Nat.card (TableauOfSize 0) = 1 ∧ Nat.card (TableauOfSize 1) = 1 ∧
    Nat.card (TableauOfSize 2) = 2 ∧ Nat.card (TableauOfSize 3) = 4 := by
  simp only [card_eq]
  decide +kernel

end TableauOfSizeSanity

end Published.Young
