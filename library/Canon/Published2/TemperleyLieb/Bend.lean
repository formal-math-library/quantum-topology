import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.Published3.TemperleyLieb.Bending
import Canon.Skein.Spider.TemperleyLieb

/-!
# The row of a Temperley–Lieb diagram, and bending on the left

Only the order of its end points along the boundary of the strip matters for a crossingless diagram.
So the points may be read in one row, and they may be moved from one edge of the strip to the other
around a corner: around the right side by `Published3.TemperleyLieb.bend`, and here around the left
side.

* `Published2.TemperleyLieb.rowMatching`: the points of both edges in one row.
* `Published2.TemperleyLieb.bendLeft`: points are moved around the left side of the strip.
-/

namespace Published2.TemperleyLieb

open Published3.TemperleyLieb (bend boundaryEquiv val_boundaryEquiv)
open Spider (CrossinglessMatching)
open TemperleyLiebB (Diagram)

variable {m n m' n' : ℕ}

/-- The **row** of a diagram: its top edge is turned down to the right of its bottom edge, so that
all end points lie in one row, and the strands become a crossingless matching of this row.  This is
a bijection from the diagrams with `m` bottom and `n` top points to the crossingless matchings of
`m + n` points.

See more: ridout-saint-aubin-temperley-lieb p.6
Convention: the row has the bottom points first, from left to right, and then the top points, from right to left. -/
def rowMatching : Diagram m n ≃ CrossinglessMatching (m + n) where
  toFun d :=
    { partner := fun p => boundaryEquiv m n (d.1 ((boundaryEquiv m n).symm p))
      involutive := fun p => by
        change boundaryEquiv m n (d.1 ((boundaryEquiv m n).symm (boundaryEquiv m n _))) = p
        rw [Equiv.symm_apply_apply, d.2.1, Equiv.apply_symm_apply]
      ne_self := fun p h => d.2.2.1 _ ((boundaryEquiv m n).eq_symm_apply.2 h)
      noncrossing := fun p q h => by
        obtain ⟨x, rfl⟩ := (boundaryEquiv m n).surjective p
        obtain ⟨y, rfl⟩ := (boundaryEquiv m n).surjective q
        simp only [Equiv.symm_apply_apply, Fin.lt_def, val_boundaryEquiv] at h
        exact d.2.2.2 x y h.1 h.2.1 h.2.2 }
  invFun M :=
    ⟨fun x => (boundaryEquiv m n).symm (M.partner (boundaryEquiv m n x)),
      fun x => by
        simp only [Equiv.apply_symm_apply, M.involutive _, Equiv.symm_apply_apply],
      fun x h => M.ne_self _ ((boundaryEquiv m n).symm_apply_eq.1 h),
      fun x y h1 h2 h3 => M.noncrossing (boundaryEquiv m n x) (boundaryEquiv m n y) (by
        simp only [← val_boundaryEquiv, Equiv.apply_symm_apply] at h1 h2 h3
        exact ⟨h1, h2, h3⟩)⟩
  left_inv d := Subtype.ext (funext fun x => by simp only [Equiv.symm_apply_apply])
  right_inv M := CrossinglessMatching.ext (funext fun p => by simp only [Equiv.apply_symm_apply])

/-- **Bending on the left**: the strands of a diagram with `m` bottom and `n` top points are bent
around the left side of the strip, so that there are `m'` bottom and `n'` top points.  It is bending
on the right, seen after a half turn.  If `m' < m`, then the first bottom points become the first
top points, in the opposite order; if `m < m'`, then the first top points become bottom points.  In
terms of hom-sets these are the bijections between `Hom(U ⊗ V, W)` and `Hom(V, U* ⊗ W)`.

See more: clark-morrison-walker-functoriality p.32 -/
def bendLeft (h : m + n = m' + n') : Diagram m n ≃ Diagram m' n' :=
  have h' : n + m = n' + m' := by rw [Nat.add_comm, h, Nat.add_comm]
  { toFun := fun d => (bend h' d.rot).rot
    invFun := fun d => ((bend h').symm d.rot).rot
    left_inv := fun d => by simp only [Diagram.rot_rot, Equiv.symm_apply_apply]
    right_inv := fun d => by simp only [Diagram.rot_rot, Equiv.apply_symm_apply] }

end Published2.TemperleyLieb
