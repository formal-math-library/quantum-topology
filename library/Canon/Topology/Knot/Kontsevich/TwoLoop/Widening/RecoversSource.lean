import Canon.Topology.Knot.Kontsevich.TwoLoop.Sanity

noncomputable section
open scoped LaurentPolynomial
namespace ParametrizedKnot

open scoped Classical in
/-- Under the hypotheses that each pair of `P` lies on one level and that the `2m` points
`(z_j, t_j)`, `(z'_j, t_j)` of `K` are pairwise distinct, `descendingCount` is the number of those
points at which `dt/dθ < 0`; it is the source's `#P↓` only where each level is noncritical: at a
critical point where `t` still decreases both sides count `0` (the caution on `descendingCount`).
Pairwise distinctness of all `2m` points is not printed in these words: it follows from an
applicable pairing at levels `t_1 < ⋯ < t_m` (the next statement). Where it fails, `descendingCount`
counts a repeated point once per occurrence, while the
source's
number of points counts it once. The level hypothesis is not used by the proof (binder `_hlev`).
A point of `K` is `f (Circle.exp θ)`: the knot is a map on `S¹`, its parameter `θ` goes through
`Circle.exp`.
See more: bar-natan-vassiliev-invariants, §4.3, equation (14).
Catalogue: qt-def-p-down-the-descending-point-count-of-a-pairing. -/
theorem descendingCount_eq_card_decreasing_points (f : ParametrizedKnot) {m : ℕ}
    (P : Fin m → ℝ × ℝ) (_hlev : ∀ j, f.height (P j).1 = f.height (P j).2)
    (hdist : Function.Injective fun x : Fin m × Bool =>
      f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2))) :
    f.descendingCount P = ((Finset.univ : Finset (Fin m × Bool)).image
      (fun x => f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2))) |>.filter
      (fun p => ∃ x : Fin m × Bool, f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2)) = p ∧
        deriv f.height (if x.2 then (P x.1).1 else (P x.1).2) < 0)).card := by
  have key : ∀ x : Fin m × Bool,
      (∃ y : Fin m × Bool, f (Circle.exp (if y.2 then (P y.1).1 else (P y.1).2)) =
          f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2)) ∧
        deriv f.height (if y.2 then (P y.1).1 else (P y.1).2) < 0) ↔
      deriv f.height (if x.2 then (P x.1).1 else (P x.1).2) < 0 :=
    fun x => ⟨fun ⟨y, hy, hd⟩ => hdist hy ▸ hd, fun h => ⟨x, rfl, h⟩⟩
  rw [Finset.filter_image, Finset.card_image_of_injective _ hdist,
    Finset.filter_congr fun x _ => key x, Finset.card_filter, Fintype.sum_prod_type,
    descendingCount]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp

open scoped Classical in
/-- Under the hypotheses of a pairing `P` at levels `t_1 < ⋯ < t_m` (the region of integration of
equation (14)), the `j`-th pair being the parameters `0 ≤ θ_j < θ'_j < 2π` of two points of `K` on
the level `t_j`, `descendingCount` is the number of
distinct points `(z_j, t_j)`, `(z'_j, t_j)` of `K` at which `dt/dθ < 0`; where each level is
noncritical this is the source's `#P↓`. No Morse hypothesis and no
noncritical level is bound: the equation holds without them, but at a critical point where `t`
still decreases both sides count `0` (the caution on `descendingCount`), so the source's count is
given back only where each level is noncritical.
See more: bar-natan-vassiliev-invariants, §4.3, equation (14).
Catalogue: qt-def-p-down-the-descending-point-count-of-a-pairing. -/
theorem descendingCount_eq_card_decreasing_points_of_strictMono (f : ParametrizedKnot)
    {m : ℕ} (t : Fin m → ℝ) (P : Fin m → ℝ × ℝ)
    (hP : ∀ j, 0 ≤ (P j).1 ∧ (P j).1 < (P j).2 ∧ (P j).2 < 2 * Real.pi ∧
      f.height (P j).1 = t j ∧ f.height (P j).2 = t j) (ht : StrictMono t) :
    f.descendingCount P = ((Finset.univ : Finset (Fin m × Bool)).image
      (fun x => f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2))) |>.filter
      (fun p => ∃ x : Fin m × Bool, f (Circle.exp (if x.2 then (P x.1).1 else (P x.1).2)) = p ∧
        deriv f.height (if x.2 then (P x.1).1 else (P x.1).2) < 0)).card := by
  refine f.descendingCount_eq_card_decreasing_points P
    (fun j => (hP j).2.2.2.1.trans (hP j).2.2.2.2.symm) ?_
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hexp := f.injective' h
  have hh := congrArg (· 2) h
  have hij : i = j := by
    refine ht.injective ?_
    obtain ⟨-, -, -, hi1, hi2⟩ := hP i
    obtain ⟨-, -, -, hj1, hj2⟩ := hP j
    simp only [height] at hi1 hi2 hj1 hj2
    cases b <;> cases c <;> simp_all
  subst hij
  obtain ⟨h0, h01, h1, -, -⟩ := hP i
  have hmem : ∀ d : Bool, (if d then (P i).1 else (P i).2) ∈ Set.Ico 0 (2 * Real.pi) := by
    intro d
    cases d
    · exact ⟨h0.trans h01.le, h1⟩
    · exact ⟨h0, h01.trans h1⟩
  have heq := Circle.exp_injOn_Ico (by simp) (hmem b) (hmem c) hexp
  cases b <;> cases c <;> simp_all [h01.ne, h01.ne']

end ParametrizedKnot
end
