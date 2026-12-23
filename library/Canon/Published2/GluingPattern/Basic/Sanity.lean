/-
Tests for `Canon.Published2.GluingPattern.Basic`.
-/
import Canon.Published2.GluingPattern.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for gluing patterns

* Without boundary triangles a gluing pattern is a gluing of tetrahedra as in `TetrahedralGluing`.
* One tetrahedron with its four faces on the boundary is a gluing pattern.
* The pattern of one tetrahedron two of whose faces are glued to each other has two boundary
  triangles.
* An edge may be glued to itself in reverse.
* The number of faces and boundary triangles is even, so that one tetrahedron cannot have exactly
  one boundary triangle.
-/

namespace Published2.GluingPattern.BasicSanity

open Published2 GluingPattern

universe u

/-- A gluing pattern without boundary is a gluing of tetrahedra. -/
def equivTetrahedralGluing (τ : Type u) : GluingPattern τ Empty ≃ TetrahedralGluing τ where
  toFun P :=
    { partner := fun f => (P.partner (.inl f)).elim id nofun
      vertexMap := fun f => P.vertexMap (.inl f)
      partner_partner := fun f => by
        have := P.partner_partner (.inl f)
        generalize P.partner (.inl f) = g at this ⊢
        rcases g with g | ⟨⟨⟩⟩
        simp [this]
      partner_ne := fun f => by
        have := P.partner_ne (.inl f)
        generalize P.partner (.inl f) = g at this ⊢
        rcases g with g | ⟨⟨⟩⟩
        exact fun h => this (congrArg _ h)
      vertexMap_self := fun f => by
        have := P.vertexMap_apex (.inl f)
        generalize P.partner (.inl f) = g at this ⊢
        rcases g with g | ⟨⟨⟩⟩
        exact this
      vertexMap_partner := fun f => by
        have := P.vertexMap_partner (.inl f)
        generalize P.partner (.inl f) = g at this ⊢
        rcases g with g | ⟨⟨⟩⟩
        exact this }
  invFun K :=
    { partner := Sum.elim (fun f => .inl (K.partner f)) nofun
      vertexMap := Sum.elim K.vertexMap nofun
      partner_partner := by rintro (f | ⟨⟨⟩⟩); exact congrArg _ (K.partner_partner f)
      partner_ne := by rintro (f | ⟨⟨⟩⟩); exact fun h => K.partner_ne f (Sum.inl_injective h)
      vertexMap_apex := by rintro (f | ⟨⟨⟩⟩); exact K.vertexMap_self f
      vertexMap_partner := by rintro (f | ⟨⟨⟩⟩); exact K.vertexMap_partner f }
  left_inv P := by
    obtain ⟨p, v, -, -, -, -⟩ := P
    simp only [GluingPattern.mk.injEq]
    refine ⟨funext ?_, funext ?_⟩
    · rintro (f | ⟨⟨⟩⟩)
      change Sum.inl ((p (.inl f)).elim id nofun) = _
      generalize p (.inl f) = g
      rcases g with g | ⟨⟨⟩⟩
      rfl
    · rintro (f | ⟨⟨⟩⟩)
      rfl
  right_inv K := rfl

/-- One tetrahedron, all of whose faces are on the boundary. -/
def single : GluingPattern Unit (Fin 4) where
  partner := Sum.elim (fun f => .inr f.2) fun a => .inl ((), a)
  vertexMap := Sum.elim (fun f => Equiv.swap f.2 3) fun a => Equiv.swap a 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- One tetrahedron with two of its faces folded together. -/
def folded : GluingPattern Unit (Fin 2) where
  partner := Sum.elim (fun f => ![.inr 0, .inr 1, .inl ((), 3), .inl ((), 2)] f.2)
    fun b => .inl ((), b.castLE (by decide))
  vertexMap := Sum.elim (fun f => Equiv.swap f.2 (if f.2 = 3 then 2 else 3))
    fun b => Equiv.swap (b.castLE (by decide)) 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_apex := by decide
  vertexMap_partner := by decide

/-- An edge may be glued to itself in reverse: the two faces of a tetrahedron at the edge from `2` to
`3` are glued to each other with `2` and `3` exchanged. -/
theorem exists_reversed : ∃ P : GluingPattern Unit (Fin 2),
    P.partner (.inl ((), 0)) = .inl ((), 1) ∧ P.vertexMap (.inl ((), 0)) 2 = 3 ∧
      P.vertexMap (.inl ((), 0)) 3 = 2 :=
  ⟨{ partner := Sum.elim (fun f => ![.inl ((), 1), .inl ((), 0), .inr 0, .inr 1] f.2)
        fun b => .inl ((), b.natAdd 2)
     vertexMap := Sum.elim (fun f => ![Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 2 3, 1] f.2) ![Equiv.swap 2 3, 1]
     partner_partner := by decide
     partner_ne := by decide
     vertexMap_apex := by decide
     vertexMap_partner := by decide }, rfl, by decide, by decide⟩

/-- The number of faces and boundary triangles is even. -/
theorem even_card {τ β : Type*} [Fintype τ] [Fintype β] (P : GluingPattern τ β) :
    Even (4 * Fintype.card τ + Fintype.card β) := by
  have h := Finset.sum_involution (s := Finset.univ) (f := fun _ : (τ × Fin 4) ⊕ β => (1 : ZMod 2))
    (fun f _ => P.partner f) (fun _ _ => by decide) (fun f _ _ => P.partner_ne f)
    (fun _ _ => Finset.mem_univ _) fun f _ => P.partner_partner f
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, ZMod.natCast_eq_zero_iff_even] at h
  rwa [mul_comm]

/-- One tetrahedron cannot have exactly one boundary triangle. -/
theorem isEmpty_unit : IsEmpty (GluingPattern Unit Unit) :=
  ⟨fun P => absurd (even_card P) (by decide)⟩

end Published2.GluingPattern.BasicSanity
