/-
The unknotted annulus with full twists and its boundary link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Links3.Knot.BandCurve

/-!
# Twisted annuli

The simplest surfaces in `ℝ³` that are not discs are the unknotted annuli: bands whose core is a
round circle and which turn a whole number of times about the core.  An annulus is orientable, so
its boundary is an oriented link, whose two components run in opposite directions.  With one full
twist it is a Hopf link.

## Main definitions

* `Published3.twistedAnnulus k`: the unknotted annulus with `k` full twists;
* `Published3.twistedAnnulusBoundary k`: its oriented boundary, a link with two components.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Published3

/-- The **unknotted annulus with `k` full twists** in `ℝ³`: the union of the segments of length `1`
centred at the points `(cos t, sin t, 0)` of the unit circle and orthogonal to the circle, which
turn by the angle `2πk` about the circle while `t` runs from `0` to `2π`.  The segment at `t` has
the direction `cos (k t) (cos t, sin t, 0) - sin (k t) (0, 0, 1)`.

See more: kindred-geometric-flyping p.35
Convention: the source's annuli have `m = 2k` half twists; for positive `k` the twists are right-handed, so that the linking number of the core with an edge of the annulus, directed like the core, is `k`. -/
def twistedAnnulus (k : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ s t : ℝ, |s| ≤ 1 / 2 ∧ bandCurve k s t = p}

/-- The **oriented boundary of the annulus with `k` full twists**: the link in `ℝ³` with two
components, the edge of the annulus on one side of the core, directed like the core, and the edge on
the other side, directed the opposite way.  These are the directions of the boundary of an oriented
annulus.

See more: standard notion (López Neumann, van der Veen, A plumbing-multiplicative function from the Links-Gould
invariant, arXiv:2502.12899, Figure 2 (twisted annuli))
Convention: the annulus is that of `Published3.twistedAnnulus`, with right-handed twists for positive `k`, so that the linking number of the two components is `-k`. -/
def twistedAnnulusBoundary (k : ℤ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff ![bandCurve k (1 / 2), fun t => bandCurve k (-(1 / 2)) (-t)]
    (by
      have h : ∀ s, ContDiff ℝ ∞ (bandCurve k s) := fun s =>
        (contDiff_bandCurve k).comp (contDiff_const.prodMk contDiff_id)
      intro i
      fin_cases i
      · exact h _
      · exact (h _).comp contDiff_neg)
    (by
      intro i t
      fin_cases i
      · exact periodic_bandCurve k _ t
      · show bandCurve k _ (-(t + 2 * Real.pi)) = bandCurve k _ (-t)
        rw [neg_add]
        exact (periodic_bandCurve k _).sub_eq (-t))
    (by
      intro i t
      fin_cases i
      · exact deriv_bandCurve_ne_zero k (by norm_num) t
      · show deriv (fun t => bandCurve k (-(1 / 2)) (-t)) t ≠ 0
        rw [deriv_comp_neg]
        exact neg_ne_zero.2 (deriv_bandCurve_ne_zero k (by norm_num) (-t)))
    (by
      intro i j s t h
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, (bandCurve_injective k (by norm_num) (by norm_num) h).2⟩
      · have := (bandCurve_injective k (by norm_num) (by norm_num) h).1
        norm_num at this
      · have := (bandCurve_injective k (by norm_num) (by norm_num) h).1
        norm_num at this
      · obtain ⟨m, hm⟩ := (bandCurve_injective k (by norm_num) (by norm_num) h).2
        exact ⟨rfl, -m, by push_cast; linear_combination -hm⟩)

end Published3
