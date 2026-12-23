/-
Homotopies of links relative to end points.
-/
import Canon.Clasper.CurveSystem

/-!
# Homotopic links

A link of a pattern in a manifold consists of arcs with prescribed end points on the boundary and
of circles. Two links of the same pattern are homotopic if they can be deformed into each other with
the end points fixed. Meanwhile the components may cross themselves and each other.

## Main definitions

* `Published2.HomotopicLinks.IsHomotopy P h`: the family `h` of systems of curves is a homotopy with
  the end points `P`.
* `Published2.HomotopicLinks.Homotopic γ γ'`: the links `γ` and `γ'` are homotopic.
-/

namespace Published2.HomotopicLinks

open scoped unitInterval

variable {a c : ℕ}

/-- The family `h s`, `0 ≤ s ≤ 1`, of systems of `a` arcs and `c` closed curves in the space `M` is
a *homotopy* relative to the end points `P`: it is continuous, and the `i`-th arc always runs from
`P (i, false)` to `P (i, true)`.

See more: habiro-claspers p.7
Convention: a closed curve is a map of the line with the period `2π`. -/
structure IsHomotopy {M : Type*} [TopologicalSpace M] (P : Fin a × Bool → M)
    (h : I → Clasper.CurveParam a c → M) : Prop where
  /-- The curves depend continuously on the time. -/
  continuous : Continuous fun p : I × Clasper.CurveParam a c => h p.1 p.2
  /-- The arcs begin at their first end points. -/
  start : ∀ s i, h s (.inl (i, 0)) = P (i, false)
  /-- The arcs end at their second end points. -/
  finish : ∀ s i, h s (.inl (i, 1)) = P (i, true)
  /-- The closed curves have the period `2π`. -/
  periodic : ∀ s j t, h s (.inr (j, t + 2 * Real.pi)) = h s (.inr (j, t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Fin a × Bool → M}

/-- Two links of the same pattern in a manifold are *homotopic* if there is a homotopy relative to
the end points from the first to the second.

See more: habiro-claspers p.7 -/
def Homotopic (γ γ' : Clasper.Link J M P c) : Prop :=
  ∃ h, IsHomotopy P h ∧ h 0 = γ.curves ∧ h 1 = γ'.curves

end Published2.HomotopicLinks
