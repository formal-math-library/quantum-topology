/-
Tangles in plat form, and the Hilden subgroup of the braid group.
-/
import Canon.Braid.Basic
import Canon.Lemmas.BMW.TangleMoves
import Canon.Published2.SlicedTangle

/-!
# Plats

A link is presented as a plat when it is drawn as a row of maxima, a braid below them and a row of
minima below the braid. With vertical strands among the maxima and the minima the same form presents
tangles. Diagrams are sliced diagrams without directions, up to
`Published2.SlicedTangle.IsIsotopic`.

## Main definitions

* `Published2.Plat.braidRows w`: the rows of crossings of a braid word.
* `Published2.Plat.IsPlat D`: the diagram `D` is in plat form.
* `Published2.Plat.IsPlatPresentation P D`: `P` is in plat form and isotopic to `D`.
* `Published2.Plat.halfPlat w`: a braid whose lower ends are joined in pairs.
* `Published2.Plat.hildenSubgroup n`: the braids that do not change the row of `n` minima below
  them.
-/

namespace Published2.Plat

open Diagram Diagram.Sliced SlicedTangle

variable {N n b t : ℕ}

/-- The **diagram of a braid word** on `N` strands, as rows from the top down: the letter `i` is a
row in which the strands in the places `i` and `i + 1` cross and the others are vertical.

See more: aharonov-jones-landau p.6
Convention: places and letters count from 0; for a letter with the flag `true`, a generator, the strand from the bottom left to the top right is over, and for an inverse the other one. -/
def braidRows (w : List (Fin (N - 1) × Bool)) : List (List Elementary) :=
  w.map fun x => pad x.1 (N - 2 - x.1) [if x.2 then .crossPos else .crossNeg]

/-- A tangle diagram is in **plat form**: at the top a row of vertical strands and maxima, below it
the rows of a braid, and at the bottom a row of vertical strands and minima. A diagram of a link in
plat form is the plat closure of a braid: its ends are joined in neighbouring pairs from the left.

See more: standard textbooks
Convention: for tangles with end points the vertical strands may stand anywhere among the maxima and the minima. -/
def IsPlat (D : List (List Elementary)) : Prop :=
  ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool)) (s s' : List Elementary),
    (∀ e ∈ s, e = .id ∨ e = .max) ∧ (∀ e ∈ s', e = .id ∨ e = .min) ∧ D = s :: braidRows w ++ [s']

/-- The diagram `P` is a **plat presentation** of the tangle with the diagram `D`: it is in plat
form and isotopic to `D`.

See more: standard textbooks -/
def IsPlatPresentation (P D : {w : List (List Elementary) // IsSliced w b t}) : Prop :=
  IsPlat P.1 ∧ IsIsotopic P D

/-- The rows of a braid word on `N` strands lead from `N` ends to `N` ends. -/
private theorem isSliced_braidRows : ∀ w : List (Fin (N - 1) × Bool), IsSliced (braidRows w) N N
  | [] => rfl
  | x :: w => by
    have h (c : Bool) :
        simpleEnds (pad x.1 (N - 2 - x.1) [if x.2 then .crossPos else .crossNeg]) c = N := by
      have := x.1.2
      rw [ends_pad]
      obtain ⟨i, _ | _⟩ := x <;> simp [simpleEnds, Elementary.ends] <;> omega
    exact ⟨h true, (h false).symm ▸ isSliced_braidRows w⟩

/-- The **half plat** of a braid word on `2n` strands: the tangle with `2n` upper end points that
the braid forms with `n` minima side by side below it, which join its lower ends in neighbouring
pairs.

See more: standard textbooks -/
def halfPlat (w : List (Fin (2 * n - 1) × Bool)) :
    {D : List (List Elementary) // IsSliced D 0 (2 * n)} :=
  ⟨braidRows w ++ [List.replicate n .min], isSliced_stack (isSliced_braidRows w)
    (isSliced_row (by simp [simpleEnds, Elementary.ends])
      (by simp [simpleEnds, Elementary.ends, Nat.mul_comm]))⟩

/-- Isotopic diagrams stay isotopic below other rows. -/
private theorem isIsotopic_prepend {m : ℕ} {a : List (List Elementary)} (ha : IsSliced a m t)
    {D D' : {w : List (List Elementary) // IsSliced w b m}} (h : IsIsotopic D D') :
    IsIsotopic (⟨a ++ D.1, isSliced_stack ha D.2⟩ : {w // IsSliced w b t})
      ⟨a ++ D'.1, isSliced_stack ha D'.2⟩ := by
  induction h with
  | rel x y hxy =>
    refine .rel _ _ (hxy.imp (fun h => h.prepend _) ?_)
    rintro ⟨u, v, l, r, X, hX, hx, hy⟩
    exact ⟨a ++ u, v, l, r, X, hX, by simp [hx], by simp [hy]⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A braid word below the inverse word can be removed. -/
private theorem regularEq_inv :
    ∀ w : List (Fin (N - 1) × Bool), RegularEq N N (braidRows (FreeGroup.invRev w ++ w)) []
  | [] => .refl rfl
  | (i, o) :: w => by
    have hN : i.1 + 2 + (N - 2 - i.1) = N := by have := i.2; omega
    have h₁ : RegularEq N N (braidRows [(i, !o), (i, o)]) [pad i (N - 2 - i) [.id, .id]] :=
      regularEq_of_local (L := [[if !o then .crossPos else .crossNeg],
        [if o then .crossPos else .crossNeg]]) (M := [[.id, .id]])
        (Or.inl (by cases o <;> decide)) i (N - 2 - i) (isSliced_braidRows [(i, !o), (i, o)])
        (isSliced_row ((ends_pad _ _ _ _).trans hN) ((ends_pad _ _ _ _).trans hN))
    have h₂ : pad i (N - 2 - i) [.id, .id] = List.replicate N Elementary.id := by
      conv_rhs => rw [← hN]
      simp [pad, List.replicate_add]
    have h₃ := (h₁.trans (h₂ ▸ regularEq_strands N)).append (isSliced_braidRows w)
    have h₄ := (h₃.prepend (isSliced_braidRows (FreeGroup.invRev w))).trans
      (by simpa [braidRows] using regularEq_inv w)
    simpa [braidRows, FreeGroup.invRev] using h₄

/-- The **Hilden subgroup** of the braid group on `2n` strands: the braids that can be put on a row
of `n` minima side by side without changing this tangle.

See more: standard textbooks -/
def hildenSubgroup (n : ℕ) : Subgroup (Braid.BraidGroup (2 * n)) where
  carrier := {β | ∃ w, Braid.BraidGroup.mk (2 * n) (FreeGroup.mk w) = β ∧
    IsIsotopic (halfPlat w) (halfPlat [])}
  one_mem' := ⟨[], map_one _, .refl _⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
    have h : IsIsotopic (halfPlat (v ++ w)) (halfPlat v) := by
      simpa [halfPlat, braidRows] using isIsotopic_prepend (isSliced_braidRows v) hw
    exact ⟨v ++ w, by rw [← map_mul, FreeGroup.mul_mk], h.trans _ _ _ hv⟩
  inv_mem' := by
    rintro _ ⟨w, rfl, hw⟩
    have h : IsIsotopic (halfPlat (FreeGroup.invRev w ++ w)) (halfPlat (FreeGroup.invRev w)) := by
      simpa [halfPlat, braidRows] using
        isIsotopic_prepend (isSliced_braidRows (FreeGroup.invRev w)) hw
    refine ⟨FreeGroup.invRev w, by rw [← map_inv, FreeGroup.inv_mk], (h.symm _ _).trans _ _ _ ?_⟩
    obtain ⟨_, _, h'⟩ := (regularEq_inv w).append (halfPlat (n := n) []).2
    exact h'.mono fun _ _ => Or.inl

end Published2.Plat
