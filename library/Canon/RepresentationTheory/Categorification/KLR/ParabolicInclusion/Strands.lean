import Canon.RepresentationTheory.Categorification.KLR.Grothendieck
import Canon.RepresentationTheory.Categorification.KLR.Prelude


noncomputable section

open QuiverHecke

namespace QuiverHecke

variable {k : Type*} [CommRing k] {I : Type*} {m m' n : ℕ} (hd : m + m' = n)

abbrev juxt (i : Fin m → I) (j : Fin m' → I) : Fin n → I := Fin.append i j ∘ Fin.cast hd.symm

abbrev leftPos (a : Fin m) : Fin n := Fin.cast hd (Fin.castAdd m' a)

abbrev rightPos (b : Fin m') : Fin n := Fin.cast hd (Fin.natAdd m b)

abbrev leftCr (c : Fin (m - 1)) : Fin (n - 1) := ⟨c, by have := c.isLt; omega⟩

abbrev rightCr (c : Fin (m' - 1)) : Fin (n - 1) := ⟨m + c, by have := c.isLt; omega⟩

theorem juxt_leftPos (i : Fin m → I) (j : Fin m' → I) (a : Fin m) :
    juxt hd i j (leftPos hd a) = i a :=
  Fin.append_left i j a

theorem juxt_rightPos (i : Fin m → I) (j : Fin m' → I) (b : Fin m') :
    juxt hd i j (rightPos hd b) = j b :=
  Fin.append_right i j b

theorem pos_cases (x : Fin n) : (∃ a, x = leftPos hd a) ∨ ∃ b, x = rightPos hd b := by
  by_cases hx : x.1 < m
  · exact Or.inl ⟨⟨x, hx⟩, Fin.ext rfl⟩
  · have := x.isLt
    exact Or.inr ⟨⟨x - m, by omega⟩, Fin.ext (show x.1 = m + (x.1 - m) by omega)⟩

theorem juxt_inj {i i' : Fin m → I} {j j' : Fin m' → I} (e : juxt hd i j = juxt hd i' j') :
    i = i' ∧ j = j' := by
  refine ⟨funext fun a => ?_, funext fun b => ?_⟩
  · rw [← juxt_leftPos hd i j a, ← juxt_leftPos hd i' j' a, e]
  · rw [← juxt_rightPos hd i j b, ← juxt_rightPos hd i' j' b, e]

theorem leftPos_injective : Function.Injective (leftPos (m := m) (m' := m') hd) :=
  fun _ _ e => by
    have h := congrArg Fin.val e
    exact Fin.ext h

theorem rightPos_injective : Function.Injective (rightPos (m := m) (m' := m') hd) :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem lft_leftCr (c : Fin (m - 1)) : lft (leftCr (m' := m') hd c) = leftPos hd (lft c) := rfl

theorem rgt_leftCr (c : Fin (m - 1)) : rgt (leftCr (m' := m') hd c) = leftPos hd (rgt c) := rfl

theorem lft_rightCr (c : Fin (m' - 1)) : lft (rightCr (m := m) hd c) = rightPos hd (lft c) := rfl

theorem rgt_rightCr (c : Fin (m' - 1)) : rgt (rightCr (m := m) hd c) = rightPos hd (rgt c) :=
  Fin.ext (show m + c.1 + 1 = m + (c.1 + 1) from Nat.add_assoc _ _ _)

theorem sw_leftCr_leftPos (c : Fin (m - 1)) (a : Fin m) :
    sw (leftCr (m' := m') hd c) (leftPos hd a) = leftPos hd (sw c a) := by
  rw [sw, lft_leftCr, rgt_leftCr]
  exact (leftPos_injective hd).swap_apply _ _ _

theorem sw_rightCr_rightPos (c : Fin (m' - 1)) (b : Fin m') :
    sw (rightCr (m := m) hd c) (rightPos hd b) = rightPos hd (sw c b) := by
  rw [sw, lft_rightCr, rgt_rightCr]
  exact (rightPos_injective hd).swap_apply _ _ _

theorem sw_leftCr_rightPos (c : Fin (m - 1)) (b : Fin m') :
    sw (leftCr hd c) (rightPos hd b) = rightPos hd b := by
  have := c.isLt
  refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_)
  · exact absurd (congrArg Fin.val e) (show m + b.1 ≠ c.1 by omega)
  · exact absurd (congrArg Fin.val e) (show m + b.1 ≠ c.1 + 1 by omega)

theorem sw_rightCr_leftPos (c : Fin (m' - 1)) (a : Fin m) :
    sw (rightCr hd c) (leftPos hd a) = leftPos hd a := by
  have := a.isLt
  refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_)
  · exact absurd (congrArg Fin.val e) (show a.1 ≠ m + c.1 by omega)
  · exact absurd (congrArg Fin.val e) (show a.1 ≠ m + c.1 + 1 by omega)

theorem juxt_comp_sw_left (i : Fin m → I) (j : Fin m' → I) (c : Fin (m - 1)) :
    juxt hd (i ∘ sw c) j = juxt hd i j ∘ sw (leftCr hd c) := by
  funext x
  rcases pos_cases hd x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change _ = juxt hd i j (sw (leftCr hd c) (leftPos hd a))
    rw [juxt_leftPos, sw_leftCr_leftPos, juxt_leftPos, Function.comp_apply]
  · change _ = juxt hd i j (sw (leftCr hd c) (rightPos hd b))
    rw [juxt_rightPos, sw_leftCr_rightPos, juxt_rightPos]

theorem juxt_comp_sw_right (i : Fin m → I) (j : Fin m' → I) (c : Fin (m' - 1)) :
    juxt hd i (j ∘ sw c) = juxt hd i j ∘ sw (rightCr hd c) := by
  funext x
  rcases pos_cases hd x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change _ = juxt hd i j (sw (rightCr hd c) (leftPos hd a))
    rw [juxt_leftPos, sw_rightCr_leftPos, juxt_leftPos]
  · change _ = juxt hd i j (sw (rightCr hd c) (rightPos hd b))
    rw [juxt_rightPos, sw_rightCr_rightPos, juxt_rightPos, Function.comp_apply]

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

end QuiverHecke
