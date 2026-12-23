import Canon.Other.Proofs.Knot.Tangle.SlicedWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Mathlib.Data.List.Perm.Basic

/-!
# Words on bundles of strands

A row of bundles is brought into another order by carrying whole bundles past one another, and a
meridian circle is put round a bundle. These are the moving parts of the chain-mail word of a
triangulation.

## Main definitions

* `Canon.ChainMail.crossBundles`: one bundle carried across another.
* `Canon.ChainMail.sortBundles`: a row of bundles brought into a given order.
* `Canon.ChainMail.meridian`: a circle round a bundle.
-/

namespace Canon.ChainMail

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The bundle `s` carried to the right of the bundle `t`, over it when `o` holds. -/
abbrev crossBundles (o : Bool) (s t : List (TangleEnd κ)) :
    SlicedTangle κ Coupon (s ++ t) (t ++ s) :=
  ⟨braidWord o s t, isPath_braidWord o s t⟩

variable {β : Type w} [DecidableEq β] (ends : β → List (TangleEnd κ))

theorem eq_take_cons_drop {x : β} {L : List β} (h : x ∈ L) :
    L = L.take (L.idxOf x) ++ x :: L.drop (L.idxOf x + 1) := by
  have hi := List.idxOf_lt_length_iff.2 h
  conv_lhs => rw [← List.take_append_drop (L.idxOf x) L]
  rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf]

theorem perm_take_append_drop {x : β} {L L' : List β} (h : L.Perm (x :: L')) :
    (L.take (L.idxOf x) ++ L.drop (L.idxOf x + 1)).Perm L' := by
  have hx : x ∈ L := h.mem_iff.2 List.mem_cons_self
  rw [eq_take_cons_drop hx] at h
  exact (List.perm_middle.symm.trans h).cons_inv

/-- A row of bundles brought into the order of `L'`: the bundles that stand to the left of the
first one wanted cross over it, and the rest are sorted beside it. -/
def sortBundles : ∀ L L' : List β, L.Perm L' →
    SlicedTangle κ Coupon (L.flatMap ends) (L'.flatMap ends)
  | L, [], h => (SlicedTangle.id []).copy (by simp [h.eq_nil]) rfl
  | L, x :: L', h =>
    let A := L.take (L.idxOf x)
    let B := L.drop (L.idxOf x + 1)
    (((crossBundles true (A.flatMap ends) (ends x)).whiskerRight (B.flatMap ends)).copy
        (by
          conv_rhs => rw [eq_take_cons_drop (h.mem_iff.2 List.mem_cons_self : x ∈ L)]
          simp [A, B])
        (t' := ends x ++ (A ++ B).flatMap ends) (by simp)).comp
      (((sortBundles (A ++ B) L' (perm_take_append_drop h)).whiskerLeft (ends x)).copy rfl
        (by simp))

/-- A circle of colour `δ` round the bundle `s`. -/
def meridian (s : List (TangleEnd κ)) (δ : κ) : SlicedTangle κ Coupon s s :=
  (((ofGenerator (.cup (δ, true))).whiskerLeft s).copy (by simp [Generator.src])
      (t' := (s ++ [(δ, true)]) ++ [(δ, false)]) (by simp [Generator.tgt, TangleEnd.flip])).comp
    (((crossBundles true s [(δ, true)]).whiskerRight [(δ, false)]).comp
      (((crossBundles true [(δ, true)] s).whiskerRight [(δ, false)]).comp
        (((ofGenerator (.cap (δ, true))).whiskerLeft s).copy
          (by simp [Generator.src, TangleEnd.flip]) (by simp [Generator.tgt]))))

end Canon.ChainMail
