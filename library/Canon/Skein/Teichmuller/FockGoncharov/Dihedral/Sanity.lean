import Canon.Skein.Teichmuller.FockGoncharov.Dihedral
import Mathlib.Order.Fin.Basic

/-!
# Tests for reversed cyclic orders and cyclically ordered quadruples

The model is `Fin n` with the cyclic order `0, 1, …, n - 1` around the circle
(`LinearOrder.toCircularOrder`).
-/

namespace CircularOrder.DihedralSanity

variable {α : Type*}

/-- The standard cyclic order `0, 1, …, n - 1` on `Fin n`. -/
abbrev std (n : ℕ) : CircularOrder (Fin n) := LinearOrder.toCircularOrder (Fin n)

/-- Strict betweenness for the standard order, spelled out with `<`. -/
theorem sbtw_std_iff (n : ℕ) (a b c : Fin n) :
    (std n).sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b :=
  Iff.rfl

/-- Characterisation: `b` is strictly between `a` and `c` for the reversed order exactly when it is
strictly between `c` and `a` for the given one. -/
theorem sbtw_reverse_iff (o : CircularOrder α) (a b c : α) :
    o.reverse.sbtw a b c ↔ o.sbtw c b a :=
  Iff.rfl

/-- Characterisation: the same for weak betweenness. -/
theorem btw_reverse_iff (o : CircularOrder α) (a b c : α) :
    o.reverse.btw a b c ↔ o.btw c b a :=
  Iff.rfl

/-- Reversing twice gives back the cyclic order. -/
theorem reverse_reverse (o : CircularOrder α) : o.reverse.reverse = o :=
  rfl

/-- On three points `0, 1, 2` is an oriented triple of the standard order and not of its
reverse, for which `2, 1, 0` is one. -/
theorem std_three_sbtw :
    (std 3).sbtw 0 1 2 ∧ ¬ (std 3).reverse.sbtw 0 1 2 ∧ (std 3).reverse.sbtw 2 1 0 :=
  ⟨(sbtw_std_iff 3 0 1 2).2 (by decide), fun h => absurd ((sbtw_std_iff 3 2 1 0).1 h) (by decide),
    (sbtw_std_iff 3 0 1 2).2 (by decide)⟩

/-- Non-instance: on three points the reversed order is another cyclic order. -/
theorem reverse_std_three_ne : (std 3).reverse ≠ std 3 := fun h =>
  std_three_sbtw.2.1 (h ▸ std_three_sbtw.1)

/-- Degenerate case: a cyclic order on a type with at most two elements has no oriented triple,
and neither has its reverse. -/
theorem not_sbtw_of_card_le_two [Fintype α] (h : Fintype.card α ≤ 2) (o : CircularOrder α)
    (a b c : α) : ¬ o.sbtw a b c ∧ ¬ o.reverse.sbtw a b c := by
  let := o
  have key : ∀ x y z : α, ¬ sbtw x y z := fun x y z hs => by
    have hxy : x ≠ y := fun e => sbtw_irrefl_left (e ▸ hs)
    have hyz : y ≠ z := fun e => sbtw_irrefl_right (e ▸ hs)
    have hxz : x ≠ z := fun e => sbtw_irrefl_left_right (e ▸ hs)
    have h3 : 3 ≤ Fintype.card α := by
      classical
      have hc : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hyz
        · simp [hxy, hxz]
      exact hc ▸ Finset.card_le_univ _
    omega
  exact ⟨key a b c, key c b a⟩

/-- A cyclically ordered quadruple of the standard order, spelled out with `<`. -/
theorem isCyclicQuadruple_std_iff (n : ℕ) (a b c d : Fin n) :
    (std n).IsCyclicQuadruple a b c d ↔
      (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) ∧
      (b < c ∧ c < d ∨ c < d ∧ d < b ∨ d < b ∧ b < c) ∧
      (c < d ∧ d < a ∨ d < a ∧ a < c ∨ a < c ∧ c < d) ∧
      (d < a ∧ a < b ∨ a < b ∧ b < d ∨ b < d ∧ d < a) :=
  Iff.rfl

/-- `(0, 1, 2, 3)` is cyclically ordered on the standard four-point circle. -/
theorem isCyclicQuadruple_std_four : (std 4).IsCyclicQuadruple 0 1 2 3 :=
  (isCyclicQuadruple_std_iff 4 0 1 2 3).2 (by decide)

/-- Non-instance: `(0, 2, 1, 3)` crosses itself, so it is not cyclically ordered. -/
theorem not_isCyclicQuadruple_std_four_crossed : ¬ (std 4).IsCyclicQuadruple 0 2 1 3 :=
  fun h => absurd ((isCyclicQuadruple_std_iff 4 0 2 1 3).1 h) (by decide)

/-- Non-instance: a quadruple with a repeated point is not cyclically ordered, although two of
its consecutive triples are oriented. -/
theorem not_isCyclicQuadruple_std_four_repeated :
    ¬ (std 4).IsCyclicQuadruple 0 1 2 0 ∧ (std 4).sbtw 0 1 2 ∧ (std 4).sbtw 1 2 0 :=
  ⟨fun h => absurd ((isCyclicQuadruple_std_iff 4 0 1 2 0).1 h) (by decide),
    (sbtw_std_iff 4 0 1 2).2 (by decide), (sbtw_std_iff 4 1 2 0).2 (by decide)⟩

/-- Characterisation: a cyclically ordered quadruple may be rotated. -/
theorem IsCyclicQuadruple.rotate {o : CircularOrder α} {a b c d : α}
    (h : o.IsCyclicQuadruple a b c d) : o.IsCyclicQuadruple b c d a :=
  ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩

/-- Characterisation: the quadruples of the reversed order are the reversed quadruples. -/
theorem isCyclicQuadruple_reverse_iff (o : CircularOrder α) (a b c d : α) :
    o.reverse.IsCyclicQuadruple a b c d ↔ o.IsCyclicQuadruple d c b a :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩⟩

/-- `(3, 2, 1, 0)` is cyclically ordered for the reversed four-point circle and not for the
standard one. -/
theorem isCyclicQuadruple_reverse_std_four :
    (std 4).reverse.IsCyclicQuadruple 3 2 1 0 ∧ ¬ (std 4).IsCyclicQuadruple 3 2 1 0 :=
  ⟨(isCyclicQuadruple_reverse_iff _ _ _ _ _).2 isCyclicQuadruple_std_four,
    fun h => absurd ((isCyclicQuadruple_std_iff 4 3 2 1 0).1 h) (by decide)⟩

/-- The four points of a cyclically ordered quadruple are distinct. -/
theorem IsCyclicQuadruple.pairwise_ne {o : CircularOrder α} {a b c d : α}
    (h : o.IsCyclicQuadruple a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  let := o
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact sbtw_irrefl_left (a := a) (b := c) (e ▸ h₁)
  · exact sbtw_irrefl_left_right (a := a) (b := b) (e ▸ h₁)
  · exact sbtw_irrefl_right (a := c) (b := a) (e ▸ h₃)
  · exact sbtw_irrefl_right (a := a) (b := b) (e ▸ h₁)
  · exact sbtw_irrefl_left_right (a := b) (b := c) (e ▸ h₂)
  · exact sbtw_irrefl_right (a := b) (b := c) (e ▸ h₂)

/-- Characterisation: in a cyclically ordered quadruple the diagonals interlace: `c` and `d` are
met in this order after `a`, and `d` and `a` after `b`. -/
theorem IsCyclicQuadruple.sbtw_diagonal {o : CircularOrder α} {a b c d : α}
    (h : o.IsCyclicQuadruple a b c d) : o.sbtw a c d ∧ o.sbtw b d a :=
  let _ := o
  ⟨h.2.2.1.cyclic_right, h.2.2.2.cyclic_right⟩

end CircularOrder.DihedralSanity
