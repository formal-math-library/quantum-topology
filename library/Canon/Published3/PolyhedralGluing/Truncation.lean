/-
Gluings of truncated polyhedra.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Truncated polyhedra

Cut off the vertices of the polyhedra that are glued to a 3-manifold.  What is left are truncated
polyhedra; they are glued to the manifold without neighbourhoods of its vertices.  Ideal
triangulations are given in this way by truncated tetrahedra.

* `Published3.PolyhedralGluing.truncate`: the gluing of the truncated polyhedra.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The next side of the same face of a truncated polyhedron. -/
def truncateNext : Equiv.Perm (D × Fin 3) where
  toFun x := ![(G.next x.1, 1), (x.1, 0), (G.flip (G.next.symm x.1), 2)] x.2
  invFun x := ![(x.1, 1), (G.next.symm x.1, 0), (G.next (G.flip x.1), 2)] x.2
  left_inv := by
    rintro ⟨d, i⟩
    fin_cases i <;> simp [G.flip_flip]
  right_inv := by
    rintro ⟨d, i⟩
    fin_cases i <;> simp [G.flip_flip]

/-- Two sides of what is left of a face come from sides of one face. -/
theorem sameCycle_of_truncateNext {x y : D × Fin 3} (h : G.truncateNext.SameCycle x y)
    (hx : x.2 ≠ 2) : G.next.SameCycle x.1 y.1 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  suffices ((G.truncateNext ^ n) x).2 ≠ 2 ∧ G.next.SameCycle x.1 ((G.truncateNext ^ n) x).1 from
    this.2
  induction n with
  | zero => exact ⟨hx, .refl _ _⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    revert ih
    generalize (G.truncateNext ^ n) x = y
    obtain ⟨d, i⟩ := y
    fin_cases i <;> simp [truncateNext]

open Classical in
/-- The **truncation** of a gluing of polyhedra: every polyhedron is truncated at all of its
vertices, and what is left of the faces is glued as before.  The new faces, which cut off the
vertices, lie in the boundary.

The side `(d, 0)` is what is left of the side `d`.  The side `(d, 1)` is the edge that cuts off the
corner of the face of `d` at which `d` starts, and `(d, 2)` is the same edge as a side of a new
face.

See more: purcell-hyperbolic-knot-theory p.289
See more: purcell-hyperbolic-knot-theory p.77
Convention: for tetrahedra these are the truncated tetrahedra of an ideal triangulation. -/
noncomputable def truncate : PolyhedralGluing (D × Fin 3) where
  next := G.truncateNext
  flip := Function.Involutive.toPerm (fun x => ![(G.flip x.1, 0), (x.1, 2), (x.1, 1)] x.2) <| by
    rintro ⟨d, i⟩
    fin_cases i <;> simp [G.flip_flip]
  glue := Function.Involutive.toPerm
    (fun x =>
      ![(G.glue x.1, 0), if G.glue x.1 = x.1 then x else (G.next (G.glue x.1), 1), x] x.2) <| by
    rintro ⟨d, i⟩
    fin_cases i
    · simp [G.glue_glue]
    · by_cases h : G.glue d = d
      · simp [h]
      · have h' : G.glue (G.glue d) ≠ G.glue d := fun e => h (G.glue.injective e)
        simp [h, G.glue_next_ne h', G.next_glue_next _ h', G.glue_glue]
    · rfl
  flip_flip x := Function.Involutive.toPerm_involutive _ x
  flip_ne := by
    rintro ⟨d, i⟩
    fin_cases i <;> simp [Function.Involutive.toPerm, G.flip_ne]
  glue_glue x := Function.Involutive.toPerm_involutive _ x
  next_glue_next := by
    rintro ⟨d, i⟩ h
    fin_cases i
    · have h : G.glue d ≠ d := by simpa [Function.Involutive.toPerm] using h
      simp [Function.Involutive.toPerm, truncateNext, G.glue_next_ne h, G.next_glue_next d h]
    · have h : G.glue d ≠ d := fun e => h (by simp [Function.Involutive.toPerm, e])
      simp [Function.Involutive.toPerm, truncateNext, h]
    · simp [Function.Involutive.toPerm] at h
  not_sameCycle_glue := by
    rintro ⟨d, i⟩ h hc
    have key := G.sameCycle_of_truncateNext hc
    fin_cases i
    · have h : G.glue d ≠ d := by simpa [Function.Involutive.toPerm] using h
      exact G.not_sameCycle_glue d h (by simpa [Function.Involutive.toPerm] using key)
    · have h : G.glue d ≠ d := fun e => h (by simp [Function.Involutive.toPerm, e])
      exact G.not_sameCycle_glue d h (by simpa [Function.Involutive.toPerm, h] using key)
    · simp [Function.Involutive.toPerm] at h

end Published3.PolyhedralGluing
