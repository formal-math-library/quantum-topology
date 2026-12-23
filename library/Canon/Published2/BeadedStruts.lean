/-
Struts with beads, read as series of Jacobi diagrams with hair.
-/
import Canon.Lemmas.Links2.HairyEdge
import Canon.Published2.OpenJacobi.ColouredSeries

/-!
# Struts with beads

A strut is an edge between two coloured legs. A bead on it is a power series in a variable `h`, and
it is replaced by hair: the power `h ^ n` stands for `n` further legs along the edge, of a colour of
their own. A matrix of beads gives the quadratic part of a Gaussian series of diagrams.

The colours are those of a set `C` and one more, `none`, for the hairs.

## Main definitions

* `Published2.BeadedStruts.hairyStrut i j n`: the strut from `i` to `j` with `n` hairs.
* `Published2.BeadedStruts.beadedStrut i j f`: the hair of the strut with the bead `f`.
* `Published2.BeadedStruts.strutSum D`: half the sum of the struts with the beads `D i j`.
-/

noncomputable section

namespace Published2.BeadedStruts

open Jacobi OpenJacobi

variable {C : Type} [DecidableEq C]

/-- The **strut with `n` hairs** from the colour `i` to the colour `j`: an edge that starts at a leg
of the colour `i` and ends at a leg of the colour `j`, on which `n` vertices stand, each with a
hair, a leg of the colour `none`.

See more: garoufalidis-kricker-rational-noncommutative-invariant p.39
Convention: the hairs stand on the right of the edge, seen from `i` to `j`, when the cyclic orders at the vertices are counterclockwise. -/
def hairyStrut (i j : C) (n : ℕ) : TangleDiagram (Option C) where
  V := Fin n
  L := Bool ⊕ Fin n
  graph := HairyEdge.graph n
  legs s := (Finset.univ.filter fun l : Bool ⊕ Fin n =>
    l.elim (fun e => some (if e then j else i)) (fun _ => none) = s).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t hst l hs ht := by
    simp only [Finset.mem_toList, Finset.mem_filter] at hs ht
    exact hst (hs.2.symm.trans ht.2)
  legs_cover l := ⟨_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ l, rfl⟩)⟩
  linked_leg v := ⟨Sum.inr v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The strut with `n` hairs has degree `n + 1`. -/
private theorem of_hairyStrut_mem (k : Type*) [CommRing k] (i j : C) (n : ℕ) :
    ColouredSpace.of k (hairyStrut i j n) ∈ ColouredSpace.degreePart k (Option C) (n + 1) := by
  have h : (hairyStrut i j n).degree = n + 1 := by
    change (Fintype.card (Fin n) + Fintype.card (Bool ⊕ Fin n)) / 2 = n + 1
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega
  exact show TangleSpace.of k _ (hairyStrut i j n) ∈ TangleSpace.degreePart k _ (n + 1) from
    Submodule.subset_span ⟨_, h, rfl⟩

/-- The **hair of the strut with the bead `f`** from the colour `i` to the colour `j`.  In the power
series `f = ∑ fₙ h ^ n` every `h` becomes a hair: the result is the series of the struts with `n`
hairs, with the coefficients `fₙ`.

See more: garoufalidis-kricker-rational-noncommutative-invariant p.39
See more: garoufalidis-kricker-rational-noncommutative-invariant p.17
Convention: there is one variable `h`, and a bead of the source, a function of `t = exp h`, is written as a power series in `h`. -/
def beadedStrut {k : Type*} [CommRing k] (i j : C) (f : PowerSeries k) :
    ColouredSeries k (Option C) :=
  ⟨PowerSeries.X * PowerSeries.mk fun n =>
    PowerSeries.coeff n f • ColouredSpace.of k (hairyStrut i j n), by
      rintro (_ | n)
      · rw [PowerSeries.coeff_zero_X_mul]
        exact Submodule.zero_mem _
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (of_hairyStrut_mem k i j n)⟩

/-- The **quadratic part** of a Gaussian series of diagrams with the covariance matrix `D`: half the
sum, over all ordered pairs `i`, `j` of colours, of the struts from `i` to `j` with the bead `D i
j`.

See more: garoufalidis-kricker-rational-noncommutative-invariant p.27 -/
def strutSum {k : Type*} [Field k] [CharZero k] [Fintype C] (D : Matrix C C (PowerSeries k)) :
    ColouredSeries k (Option C) :=
  (2 : k)⁻¹ • ∑ i, ∑ j, beadedStrut i j (D i j)

end Published2.BeadedStruts

end
