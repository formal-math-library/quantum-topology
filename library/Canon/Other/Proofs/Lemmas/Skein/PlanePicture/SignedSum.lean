import Canon.Other.Proofs.Knot.Tangle.Sliced
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-!
# Signed sums along a word of slices

Signed weights of the colours that balance at every coupon of a diagram have the same sum at its
two ends.

## Main results

* `Canon.SlicedTangle.IsPath.signedSum_eq`
-/

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Weights balanced at every coupon of a word have the same signed sum at both ends. -/
theorem SlicedTangle.IsPath.signedSum_eq {A : Type*} [AddCommGroup A] (g : κ → A) :
    ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}, IsPath s w t →
      (∀ x ∈ w, ∀ (a b : List (TangleEnd κ)) (box : Coupon a b), x.gen = .coupon box →
        (a.map fun e => if e.2 then g e.1 else -g e.1).sum =
          (b.map fun e => if e.2 then g e.1 else -g e.1).sum) →
      (s.map fun e => if e.2 then g e.1 else -g e.1).sum =
        (t.map fun e => if e.2 then g e.1 else -g e.1).sum
  | [], _, _, h, _ => h ▸ rfl
  | x :: w, _, _, h, hx => by
    refine Eq.trans ?_ (h.2.signedSum_eq g fun y hy => hx y (List.mem_cons_of_mem _ hy))
    obtain ⟨l, gen, r⟩ := x
    have hgen : (gen.src.map fun e => if e.2 then g e.1 else -g e.1).sum =
        (gen.tgt.map fun e => if e.2 then g e.1 else -g e.1).sum := by
      cases gen with
      | crossing a b o => simp [Generator.src, Generator.tgt, add_comm]
      | cup a => rcases a with ⟨c, _ | _⟩ <;> simp [Generator.src, Generator.tgt, TangleEnd.flip]
      | cap a => rcases a with ⟨c, _ | _⟩ <;> simp [Generator.src, Generator.tgt, TangleEnd.flip]
      | coupon box => exact hx _ (List.mem_cons_self ..) _ _ box rfl
    rw [← h.1]
    simp [Slice.src, Slice.tgt, hgen]

end Canon
