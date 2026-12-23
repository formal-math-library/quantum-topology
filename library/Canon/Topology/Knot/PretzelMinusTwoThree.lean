import Canon.Topology.Knot.Invariant.Basic

namespace KnotType

/-- `K.IsPretzelMinusTwoThree n`: `K` is the (−2, 3, 2n + 1)-pretzel knot `K_{2n+1}`, oriented by
the arrows of Lê–Tran's Figure 2 (p. 17). It has a diagram with the signed Gauss code `w` of that
figure. Every crossing of that diagram whose label lies outside `neg` has sign `+1`, and every
crossing labelled in `neg` has sign `−1`.

The reading of the figure: the columns have 2, 3 and 2n + 1 crossings. The crossing types in the
left column, and the way the strand passes through the middle and right columns, are taken as
drawn in the figure. For 2n + 1 < 0 the right column has |2n + 1| crossings of the reversed
type. In the code, labels `0, 1` are the left column, `2, 3, 4` the middle column and
`5, …, 4 + |2n + 1|` the right column, each from the top. `neg` is empty for `n ≥ 0` and is the
right column for `n < 0`.

The sign clause. `KnotDiagram.HasGaussCode` records only that the crossings labelled in `neg` are
negative; it says nothing of the others. So the body carries its own clause: every crossing outside
`neg`, read at its over-passage, has sign `+1`, as drawn in Figure 2. Without it the body would hold
of the mirror image for `n ≥ 0`. Its `t` is the enumeration of `HasGaussCode`. A strictly
increasing `t` with values in `[0, 2π)` whose images are exactly the double points is unique.

The member of the mirror pair is the one drawn. As a check, not as the definition: Futer,
Kalfagianni and Purcell (Example 7, p. 6) make a statement about the adequacy of the standard
pretzel diagram `D_p` of the (−2, 3, p) pretzel knot. That is a statement of theirs about
adequacy. It is not Lê–Tran's sign convention, which the print does not state.

Notes.
* The reference to Figure 1 in the text on p. 16 is read as one to Figure 2, because Figure 1 is
  the double twist knot `J(k, l)` (p. 2).
* Dictionary: `p = 2n + 1` for Kalfagianni–Tran's `K_p = (−2, 3, p)` (p. 25). `m = n − 1` in
  their parametrisation of the 2-fusion knots (p. 29).
* The orientation follows the printed arrows. The coloured Jones function and the A-polynomial do
  not see it.
* Lê–Tran, Theorem 2(a), proves the AJ conjecture only for the pretzel knots of type
  (−2, 3, 6n ± 1). The definition takes all `n`.

Not claimed: that `K` is unique for a given `n`; that the family is invertible; the printed
presentation of `π_1(X)`; hyperbolicity of the non-torus members; agreement with the 2-fusion knots.
These are statements, not part of the definition. The predicate form on the library's oriented
`KnotType`, the labelling of the crossings, the start of the code
and the transcription of the figure are ours, not the source's.
See more: Lê–Tran, On the AJ conjecture for knots, §4 and §4.1 (unnumbered), Figure 2 (pdf pp. 16–17).
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
def IsPretzelMinusTwoThree (n : ℤ) (K : KnotType) : Prop :=
  let N := (2 * n + 1).natAbs
  let a : ℕ → Bool := fun i => decide (n < 0) == (i % 2 == 1)
  let w : List (ℕ × Bool) := [(0, true), (1, false)] ++
    ((List.range' 1 N).reverse.map fun i => (4 + i, a i)) ++
    [(2, true), (3, false), (4, true), (1, true), (0, false), (2, false), (3, true), (4, false)] ++
    ((List.range' 1 N).reverse.map fun i => (4 + i, !a i))
  let neg : Set ℕ := if n < 0 then Set.Icc 5 (4 + N) else ∅
  ∃ D : KnotDiagram, D.IsDiagramOf K ∧ D.HasGaussCode w neg ∧
    ∃ t : Fin w.length → ℝ, StrictMono t ∧ (∀ k, t k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (t k) = z) ∧
      ∀ k, (w.get k).2 = true → (w.get k).1 ∉ neg → D.HasCrossingSign (Circle.exp (t k)) 1

end KnotType
