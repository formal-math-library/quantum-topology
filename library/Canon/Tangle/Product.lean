import Canon.Tangle.Basic

/-!
# Products of tangles

The two operations on tangles of Chmutov–Duzhin–Mostovoy, §1.7.2: the product `T₁ · T₂`, in
which `T₁` is put on top of `T₂`, and the tensor product `T₁ ⊗ T₂`, in which `T₁` is put to the
left of `T₂`.

Stacking merges arcs into longer arcs or into closed curves, so neither operation is a function
of the parametrisations.  Both are given here as relations between parametrised tangles, stated
on oriented images: `TangleB.IsProduct T₁ T₂ T` and `TangleB.IsTensor T₁ T₂ T` say that `T`
parametrises the stacked, respectively the juxtaposed, oriented tangle.

## Main definitions

* `TangleB.orientedCarrier T`: the image of `T` with the direction of travel at each point.
* `TangleB.IsProduct T₁ T₂ T`: `T` is `T₁` stacked on top of `T₂`.
* `TangleB.IsTensor T₁ T₂ T`: `T` is `T₁` placed to the left of `T₂`.
-/

namespace TangleB

/-- The oriented image of a parametrised tangle: all pairs `(p, v)` where `p` is a point of the
tangle and `v` is a positive multiple of the velocity there of the arc or closed curve through
`p`.  The pairs over one point form an open ray. -/
def orientedCarrier {a c : ℕ} (T : TangleB a c) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ i, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ q = (T.arc i t, k • deriv (T.arc i) t)} ∪
  {q | ∃ j, ∃ t : ℝ, ∃ k : ℝ, 0 < k ∧ q = (T.circle j t, k • deriv (T.circle j) t)}

/-- `IsProduct T₁ T₂ T`: the parametrised tangle `T` is a product `T₁ · T₂`, that is, `T₁` put
on top of `T₂`.  The three boxes have the same width and the height of `T` is the sum of the
heights of `T₁` and `T₂`; the end points of `T₁` on its bottom line are the end points of `T₂`
on its top line, with the same directions; and the oriented image of `T` consists of that of
`T₂` and of that of `T₁` moved up by the height of `T₂`.

See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.29
Convention: the product is a relation between parametrised tangles; the ends are compared as oriented images, and the corners at the joining points are smoothed out by the choice of the representatives `T₁` and `T₂` in their fixed-end isotopy classes, `T` being a tangle itself. -/
def IsProduct {a₁ c₁ a₂ c₂ a c : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (T : TangleB a c) :
    Prop :=
  T₁.width = T₂.width ∧ T.width = T₂.width ∧ T.height = T₁.height + T₂.height ∧
    (∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔ ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier) ∧
    T.orientedCarrier =
      T₂.orientedCarrier ∪ (fun q => (q.1 + (0, 0, T₂.height), q.2)) '' T₁.orientedCarrier

/-- `IsTensor T₁ T₂ T`: the parametrised tangle `T` is a tensor product `T₁ ⊗ T₂`, that is,
`T₁` placed to the left of `T₂`.  The three boxes have the same height and the width of `T` is
the sum of the widths of `T₁` and `T₂`; the oriented image of `T` consists of that of `T₁` and
of that of `T₂` moved to the right by the width of `T₁`.

See more: cdm-vassiliev-book p.29
Convention: the tensor product is a relation between parametrised tangles; the first factor stands on the left. -/
def IsTensor {a₁ c₁ a₂ c₂ a c : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (T : TangleB a c) :
    Prop :=
  T₁.height = T₂.height ∧ T.height = T₁.height ∧ T.width = T₁.width + T₂.width ∧
    T.orientedCarrier =
      T₁.orientedCarrier ∪ (fun q => (q.1 + (T₁.width, 0, 0), q.2)) '' T₂.orientedCarrier

end TangleB
