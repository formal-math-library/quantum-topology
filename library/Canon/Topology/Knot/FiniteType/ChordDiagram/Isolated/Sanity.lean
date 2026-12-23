import Canon.Topology.Knot.FiniteType.ChordDiagram.Isolated
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

namespace CircularChordDiagramIsolatedSanity

open CircularChordDiagram

/-- The diagram `{0, 3}, {1, 2}` of two chords that do not intersect. -/
def nested : Pairing 2 :=
  ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2, by decide⟩

/-- The diagram `{0, 2}, {1, 3}` of two crossing chords. -/
def crossed : Pairing 2 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3, by decide⟩

/-- The diagram `{0, 3}, {1, 2}, {4, 5}`: `{0, 3}` does not join neighbouring points. -/
def separating : Pairing 3 :=
  ⟨Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (4 : Fin 6) 5, by decide⟩

/-- The diagram `{0, 1}, {2, 4}, {3, 5}`: one isolated chord beside two crossing ones. -/
def mixed : Pairing 3 :=
  ⟨Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5, by decide⟩

instance {n : ℕ} (σ : Pairing n) (x : Fin (2 * n)) : Decidable (σ.CrossesNone x) := by
  unfold Pairing.CrossesNone Pairing.InArc
  infer_instance

theorem isIsolated_mk {n : ℕ} (σ : Pairing n) (x : Fin (2 * n)) :
    Marked.IsIsolated (Quot.mk _ (σ, x)) ↔ σ.CrossesNone x :=
  Iff.rfl

/-- The only chord of a diagram of order one is isolated. -/
theorem isIsolated_of_order_one (D : Marked 1) : D.IsIsolated := by
  induction D using Quot.ind with
  | mk p =>
    intro y h₁ h₂
    have h := p.1.2.2 p.2
    change p.1.toPerm p.2 ≠ p.2 at h
    simp only [ne_eq, Fin.ext_iff] at h h₁ h₂
    omega

/-- Both chords of the nested diagram of order two are isolated. -/
theorem nested_isIsolated (x : Fin (2 * 2)) : Marked.IsIsolated (Quot.mk _ (nested, x)) := by
  rw [isIsolated_mk]
  revert x
  decide

/-- Neither chord of the crossed diagram of order two is isolated, whichever end names it. -/
theorem crossed_not_isIsolated (x : Fin (2 * 2)) :
    ¬ Marked.IsIsolated (Quot.mk _ (crossed, x)) := by
  rw [isIsolated_mk]
  revert x
  decide

/-- A chord with chords on both sides of it is isolated. -/
theorem separating_isIsolated : Marked.IsIsolated (Quot.mk _ (separating, (0 : Fin 6))) := by
  rw [isIsolated_mk]
  decide

/-- Being isolated concerns the chosen chord only: one diagram has chords of both kinds. -/
theorem mixed_isIsolated_iff (x : Fin (2 * 3)) :
    Marked.IsIsolated (Quot.mk _ (mixed, x)) ↔ x.val < 2 := by
  rw [isIsolated_mk]
  revert x
  decide

/-- A chord that joins two neighbouring points of the circle is isolated. -/
theorem isIsolated_of_toPerm_eq_finRotate {n : ℕ} (σ : Pairing n) (x : Fin (2 * n))
    (h : σ.toPerm x = finRotate _ x) : Marked.IsIsolated (Quot.mk _ (σ, x)) := by
  have e : (finRotate (2 * n) x).val = if x.val + 1 = 2 * n then 0 else x.val + 1 := by
    clear h
    have hx := x.isLt
    generalize hN : 2 * n = N at x hx
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega
  intro y h₁ h₂
  have k₁ : σ.toPerm y ≠ x := fun k => h₂ (by rw [← k, Pairing.toPerm_toPerm])
  have k₂ : σ.toPerm y ≠ σ.toPerm x := fun k => h₁ (σ.toPerm.injective k)
  simp only [Pairing.InArc, h, Fin.lt_def, Fin.coe_min, Fin.coe_max, e, ne_eq, Fin.ext_iff] at *
  have := y.isLt; have := (σ.toPerm y).isLt; have := x.isLt
  split_ifs at * <;> omega

/-- Crossing is mutual: a chord that is not isolated comes with another that is not isolated. -/
theorem exists_not_isIsolated {n : ℕ} (σ : Pairing n) (x : Fin (2 * n))
    (h : ¬ Marked.IsIsolated (Quot.mk _ (σ, x))) :
    ∃ y, y ≠ x ∧ y ≠ σ.toPerm x ∧ ¬ Marked.IsIsolated (Quot.mk _ (σ, y)) := by
  simp only [isIsolated_mk, Pairing.CrossesNone, not_forall] at h
  obtain ⟨y, h₁, h₂, h₃⟩ := h
  refine ⟨y, h₁, h₂, fun H => h₃ ?_⟩
  have k₁ : σ.toPerm y ≠ x := fun k => h₂ (by rw [← k, Pairing.toPerm_toPerm])
  have k₂ : σ.toPerm y ≠ σ.toPerm x := fun k => h₁ (σ.toPerm.injective k)
  have k₃ : σ.toPerm x ≠ x := σ.2.2 x
  have k₄ : σ.toPerm y ≠ y := σ.2.2 y
  have H' := H x h₁.symm k₁.symm
  simp only [Pairing.InArc, Fin.lt_def, Fin.coe_min, Fin.coe_max, ne_eq, Fin.ext_iff] at *
  omega

/-- Moving the base point gives the same diagram with the same chord. -/
theorem crossed_rotate_not_isIsolated :
    ¬ Marked.IsIsolated (Quot.mk _ (crossed.rotate, finRotate _ (0 : Fin (2 * 2)))) := by
  rw [isIsolated_mk]
  decide

end CircularChordDiagramIsolatedSanity
