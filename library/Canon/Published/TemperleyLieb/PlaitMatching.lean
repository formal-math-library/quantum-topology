import Canon.Khovanov.ArcAlgebra.Closure

/-!
# The plait matching

The plait matching of `2 * n` points on a line joins the first point to the second, the third to
the fourth, and so on, by arcs that lie side by side. These are the arcs that close up a braid on
`2 * n` strands at one of its ends in the plat closure.

## Main definition

* `Published.TemperleyLieb.plaitMatching n`: the plait matching of `2 * n` points.
-/

namespace Published.TemperleyLieb

/-- The point that the plait matching of `2 * n` points joins to the point `i`: the next point if
`i` is even and the previous point if `i` is odd, the points being numbered from `0`. -/
def plaitPartner (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- The plait matching of `2 * n` points on a line: the crossingless matching by `n` adjacent arcs,
which join the points in neighbouring pairs `{0, 1}`, `{2, 3}`, …, `{2 * n - 2, 2 * n - 1}`.

See more: abouzaid-smith-khovanov-homology-floer p.24
See more: aharonov-jones-landau p.8
Convention: the points are numbered from the left starting with `0`, where the sources start with `1`; `n = 0` is allowed. -/
def plaitMatching (n : ℕ) : KhovanovArc.Matching n :=
  ⟨Sum.map id (plaitPartner n), by
    have h (i : Fin (2 * n)) : (i.val % 2 = 0 ∧ (plaitPartner n i).val = i.val + 1) ∨
        (i.val % 2 = 1 ∧ (plaitPartner n i).val = i.val - 1) := by
      unfold plaitPartner
      split_ifs with h <;> simp only [and_true] <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i)
      · exact i.elim0
      · refine congrArg Sum.inr (Fin.ext ?_)
        have h1 := h i
        have h2 := h (plaitPartner n i)
        omega
    · rintro (i | i) hi
      · exact i.elim0
      · have h1 := h i
        have h2 := congrArg Fin.val (Sum.inr_injective hi)
        omega
    · rintro (i | i) (j | j) h1 h2 h3
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · simp only [Sum.map_inr, TemperleyLiebB.boundaryPos] at h1 h2 h3
        have h4 := h i
        have h5 := h j
        omega⟩

end Published.TemperleyLieb
