import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Path

/-!
# Longitudes of a tube between two intersection points

Two points in which one sheet of a surface in a 4-manifold meets another can be removed by tubing:
the first sheet is cut open at both points, and the two holes are joined by the tube of small
circles around an arc that joins the points in the second sheet. This adds a handle to the first
sheet. The circles of the tube are meridians of the second sheet; the dual curve runs along the tube
and back through the first sheet.

## Main definitions

* `Published3.IsTubeLongitude F α f γ`: the loop `γ` runs along the tube of the arc `α` and back
  through the sheet `f`.
-/

namespace Published3

variable {S T M : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace M]

/-- The loop `γ` is a **longitude** of the tube around the arc `α`. Here `F : S × ℂ → M` is a
thickening of the second sheet, its core `F (x, 0)`, the embedded arc `α` in it joins two of the
points in which the first sheet `f` meets it, and the tube consists of small circles around the
centres of the fibres over `α`. The loop first runs along the tube, over the arc from its beginning
to its end, and then comes back through the first sheet. It never meets the second sheet.

See more: standard textbooks
Convention: the circles of the tube may change their radius along the arc; the loop may turn around the arc, rest or go back for a while on its way along it; it spends half of the time on the tube. -/
structure IsTubeLongitude (F : S × ℂ → M) {x₀ x₁ : S} (α : Path x₀ x₁) (f : T → M) {p : M}
    (γ : Path p p) : Prop where
  /-- The arc does not meet itself; so it joins different points. -/
  injective : Function.Injective α
  /-- The arc begins at an intersection point. -/
  source_mem : F (x₀, 0) ∈ Set.range f
  /-- The arc ends at an intersection point. -/
  target_mem : F (x₁, 0) ∈ Set.range f
  /-- The loop runs along the tube and back through the first sheet. -/
  exists_trans : ∃ (q : M) (γ₁ : Path p q) (γ₂ : Path q p), γ = γ₁.trans γ₂ ∧
    (∃ (s : Path (0 : unitInterval) 1) (v : C(unitInterval, ℂ)), ∀ t, γ₁ t = F (α (s t), v t)) ∧
      ∃ β : C(unitInterval, T), ∀ t, γ₂ t = f (β t)
  /-- The loop misses the second sheet. -/
  ne_core : ∀ t x, γ t ≠ F (x, 0)

end Published3
