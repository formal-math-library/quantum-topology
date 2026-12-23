import Canon.Tangle.Basic

/-!
# Immersed string links

The strings of a string link may pass through each other and through themselves during a homotopy.
What remains true then is that they are smooth regular curves in the box with the ends of a string
link.

## Main definitions

* `Published3.IsImmersedStringLink p h γ`: the curves `γ i` are the strings of an immersed string
  link.
-/

open Set
open scoped ContDiff

namespace Published3

/-- The curves `γ 0, …, γ (n - 1)` form an **immersed string link** over the points
`p 0, …, p (n - 1)` in the box `[0, 1] × [-1, 1] × [0, h]`: the curve `γ i`, on the parameter
interval `[0, 1]`, is smooth with nowhere vanishing velocity, runs from the point `(p i, 0, h)` of
the top face to the point `(p i, 0, 0)` of the bottom face, and lies in the open box otherwise.
Different strings, and different parts of one string, may have points in common; if they have none,
this is a string link, and if they have only finitely many, all of them transverse double points, it
is a singular one.

See more: standard textbooks
Convention: the strings are directed downwards, as restrictions of smooth maps on the line; the height `h` is positive and the numbers `p i` lie strictly between 0 and 1 in all uses, which the condition does not demand. -/
structure IsImmersedStringLink {n : ℕ} (p : Fin n → ℝ) (h : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ) :
    Prop where
  contDiff (i : Fin n) : ContDiff ℝ ∞ (γ i)
  deriv_ne_zero (i : Fin n) : ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0
  zero (i : Fin n) : γ i 0 = (p i, 0, h)
  one (i : Fin n) : γ i 1 = (p i, 0, 0)
  mem_openBox (i : Fin n) : ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ TangleB.openBox 1 h

end Published3
