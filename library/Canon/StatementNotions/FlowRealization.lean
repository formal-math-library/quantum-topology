/-
The Cohen-Jones-Segal construction.
-/
import Canon.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Constructions.SumProd

/-!
# The space of a framed flow category

A flow category is a topological category with a grading of its objects; its spaces of morphisms are
manifolds with corners whose faces consist of composites.  A framing of it consists of embeddings of
these manifolds in Euclidean spaces and of frames of their normal bundles.  Cohen, Jones and Segal
build a space from these data: one cell for every object, and one point.  The cells are boxes in a
Euclidean space.  The frames thicken the space of morphisms from `x` to `y` to a part of the
boundary of the cell of `x` that is the product of this space of morphisms and the cell of `y`; it
is glued to the cell of `y` by the projection.  The rest of the boundary goes to the point.

* `StatementNotions.FlowSpace d`: the Euclidean space in which all morphisms are embedded.
* `StatementNotions.flowRealization g ι φ ε R`: the space of a framed flow category.
* `StatementNotions.flowPoint g ι φ ε R x a`: its point given by a point of the cell of an object.
-/

universe v u

open CategoryTheory

namespace StatementNotions

/-- The coordinates of the space `ℝ × ℝ^{d₀} × ℝ × ℝ^{d₁} × ⋯ × ℝ × ℝ^{d_{N-1}}`: for every level
`i < N` the coordinate `rᵢ` of the factor `ℝ` in front of `ℝ^{dᵢ}`, and the coordinates of
`ℝ^{dᵢ}`. -/
abbrev FlowCoordinate {N : ℕ} (d : Fin N → ℕ) : Type :=
  Fin N ⊕ Σ i : Fin N, Fin (d i)

/-- The level `i` of the coordinate `rᵢ` and of the coordinates of `ℝ^{dᵢ}`. -/
def FlowCoordinate.level {N : ℕ} {d : Fin N → ℕ} : FlowCoordinate d → Fin N :=
  Sum.elim id Sigma.fst

/-- The space `ℝ × ℝ^{d₀} × ℝ × ℝ^{d₁} × ⋯ × ℝ × ℝ^{d_{N-1}}`. -/
abbrev FlowSpace {N : ℕ} (d : Fin N → ℕ) : Type :=
  EuclideanSpace ℝ (FlowCoordinate d)

variable {N : ℕ} {d : Fin N → ℕ}

namespace FlowSpace

/-- The vectors of the part `ℝ^{d_a} × ℝ × ℝ^{d_{a+1}} × ⋯ × ℝ × ℝ^{d_{b-1}}` of the space: the
other coordinates are zero. -/
def IsBetween (a b : ℕ) (v : FlowSpace d) : Prop :=
  (∀ i : Fin N, ¬ (a < i ∧ i < b) → v (.inl i) = 0) ∧
    ∀ k : Σ i : Fin N, Fin (d i), ¬ (a ≤ k.1 ∧ k.1 < b) → v (.inr k) = 0

/-- The cell of an object of level `m`: the box with `0 ≤ rᵢ ≤ R` and `|yₖ| ≤ R` for the coordinates
of the levels `i < m`, and with `rᵢ = 0` and `|yₖ| ≤ ε` for those of the levels `i ≥ m`. -/
def cell (d : Fin N → ℕ) (ε R : ℝ) (m : ℕ) : Set (FlowSpace d) :=
  {b | ∀ i : Fin N, (if i < m then 0 ≤ b (.inl i) ∧ b (.inl i) ≤ R else b (.inl i) = 0) ∧
    ∀ k : Fin (d i), |b (.inr ⟨i, k⟩)| ≤ if i < m then R else ε}

/-- The interior of the cell of an object of level `m`. -/
def interior (d : Fin N → ℕ) (ε R : ℝ) (m : ℕ) : Set (FlowSpace d) :=
  {b | ∀ i : Fin N, (if i < m then 0 < b (.inl i) ∧ b (.inl i) < R else b (.inl i) = 0) ∧
    ∀ k : Fin (d i), |b (.inr ⟨i, k⟩)| < if i < m then R else ε}

end FlowSpace

variable {C : Type u} [Category.{v} C]

/-- The point `ι(f) + ∑ bₖ φₖ(f)` of the tube around the image of a space of morphisms. -/
noncomputable def flowTube (ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d)
    (φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d) ⦃x y : C⦄ (f : x ⟶ y)
    (b : (Σ i : Fin N, Fin (d i)) → ℝ) : FlowSpace d :=
  ι f + ∑ k, b k • φ f k

section Gluing

variable (g : C → ℕ) (τ : ∀ ⦃x y : C⦄, (x ⟶ y) → ((Σ i : Fin N, Fin (d i)) → ℝ) → FlowSpace d)
  (ε R : ℝ)

/-- The point `a` of the cell of `x` is glued to the point `b` of the cell of `y`, for an object `y`
of a lower level: there is a morphism `f` from `x` to `y` such that `a` has the coordinates of the
point `τ(f, b)` of the tube for the levels `i` with `g y ≤ i < g x`, and those of `b` for the other
levels. -/
def FlowGlues {x y : C} (a : FlowSpace.cell d ε R (g x)) (b : FlowSpace.cell d ε R (g y)) : Prop :=
  g y < g x ∧ ∃ f : x ⟶ y, ∀ κ : FlowCoordinate d, a.1 κ =
    if g y ≤ κ.level ∧ κ.level < g x then τ f (fun k => b.1 (.inr k)) κ else b.1 κ

/-- The disjoint union of a point and of the cells of all objects. -/
abbrev FlowCells (d : Fin N → ℕ) : Type u :=
  PUnit.{u + 1} ⊕ Σ x : C, FlowSpace.cell d ε R (g x)

/-- The identifications: a point of the cell of an object is identified with the points of other
cells to which it is glued, and with the added point if it lies in the boundary and is glued to no
point. -/
def FlowRel (c c' : FlowCells g ε R d) : Prop :=
  (∃ (x y : C) (a : FlowSpace.cell d ε R (g x)) (b : FlowSpace.cell d ε R (g y)),
    FlowGlues g τ ε R a b ∧ c = .inr ⟨x, a⟩ ∧ c' = .inr ⟨y, b⟩) ∨
  ∃ (x : C) (a : FlowSpace.cell d ε R (g x)), a.1 ∉ FlowSpace.interior d ε R (g x) ∧
    (∀ (y : C) (b : FlowSpace.cell d ε R (g y)), ¬ FlowGlues g τ ε R a b) ∧ c = .inr ⟨x, a⟩ ∧
      c' = .inl PUnit.unit

end Gluing

/-- The space that **Cohen, Jones and Segal** build from a framed flow category.  It has a cell for
every object and one further point, the base point.  The frames `φ` identify the product of the
space of morphisms from `x` to `y` and the cell of `y` with a part of the boundary of the cell of
`x`; this part is glued to the cell of `y` by the projection, and the rest of the boundary is sent
to the base point.  The source's CW complex is this space with the images of the cells.

Convention: gradings are counted from the source's `B`, as levels `0, …, N = A - B`; the space is defined for any `g`, `ι`, `φₖ`, `ε`, `R`, and is the source's if `ι` is a neat embedding of a flow category with `g ≤ N`, the `φₖ` between the levels frame it, the others are zero, `ε` is small and `R` large.

See more: lipshitz-sarkar-khovanov-homotopy-type p.20
See more: lipshitz-sarkar-khovanov-homotopy-type p.21
See more: lawson-lipshitz-sarkar-burnside p.11 -/
def flowRealization (g : C → ℕ) (ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d)
    (φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d) (ε R : ℝ) :
    PointedTopCat.{u} :=
  PointedTopCat.of (Quot (FlowRel g (flowTube ι φ) ε R)) (Quot.mk _ (.inl PUnit.unit))

/-- The point of the space of a framed flow category given by a point of the cell of `x`. -/
def flowPoint (g : C → ℕ) (ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d)
    (φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d) (ε R : ℝ) (x : C)
    (a : FlowSpace.cell d ε R (g x)) : (flowRealization g ι φ ε R).right :=
  Quot.mk _ (.inr ⟨x, a⟩)

end StatementNotions
