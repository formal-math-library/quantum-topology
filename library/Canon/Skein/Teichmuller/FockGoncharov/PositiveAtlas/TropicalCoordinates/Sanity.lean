import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates.Injective
import Canon.Lemmas.AlgebraicGeometry.StandardTorusAtlas

namespace TropicalCoordinatesProbe

open AlgebraicGeometry

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The coordinate is the chart's coordinate function.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem coordinate_coe (α : A.Index) (j : Fin n) :
    ((A.coordinate α j : A.positiveSemifield) : X.functionField) =
      (A.chart α).coordinates (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) :=
  rfl

/-- the scaling action multiplies every tropical coordinate by `C`.
See more: fock-goncharov-cluster-ensembles, §4.2, unnumbered Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropicalCoordinates_rescale (C : ℚ) (hC : 0 < C) (l : A.laminationSpace ℚ)
    (α : A.Index) :
    A.tropicalCoordinates α (A.rescale C hC l) = fun j => C * A.tropicalCoordinates α l j := by
  funext j
  simp [PositiveAtlas.tropicalCoordinates, PositiveAtlas.rescale]

/-- The tropical point `l ≡ 1` (all tropical coordinates `0`).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).

Catalogue: qt-def-convex-function. -/
def onePoint : A.laminationSpace ℤ where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self (1 : Tropical ℤᵒᵈ)).symm
  map_mul' _ _ _ _ := (mul_one (1 : Tropical ℤᵒᵈ)).symm

/-- The zero function is convex.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-def-convex-function. -/
theorem isConvex_zero : A.IsConvex (fun _ : A.laminationSpace ℤ => (0 : ℤ)) :=
  fun _ _ _ _ _ => by simp

/-- T4: a negative constant is not convex (the point `onePoint` has coordinates `0 = 0 + 0`).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-def-convex-function. -/
theorem not_isConvex_neg_one : ¬ A.IsConvex (fun _ : A.laminationSpace ℤ => (-1 : ℤ)) := by
  intro h
  obtain ⟨α⟩ := A.nonempty
  have := h α (onePoint A) (onePoint A) (onePoint A) (by
    funext j; simp [PositiveAtlas.tropicalCoordinates, onePoint])
  norm_num at this

/-- On the lattice `ℤⁿ` of a chart, `v ↦ ∑ j, |v j|` satisfies `Function.IsSubadditive`
(the lattice clause).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-def-convex-function. -/
theorem isSubadditive_abs_sum : Function.IsSubadditive (fun v : Fin n → ℤ => ∑ j, |v j|) :=
  fun v w => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_add_le (v j) (w j)

/-- The coordinates of one chart identify the tropical points with `Rⁿ`: for every atlas, every
chart and every ordered group `R`, each vector is the coordinate vector of exactly one point. -/
theorem bijective_tropicalCoordinates {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (α : A.Index) :
    Function.Bijective (A.tropicalCoordinates (R := R) α) :=
  A.tropicalCoordinates_bijective α

/-- The tropical semifield is max-plus: at the sum of two coordinate functions a tropical point
takes the larger of its two coordinates. -/
theorem untrop_coordinate_add_coordinate {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (α : A.Index) (l : A.laminationSpace R) (i j : Fin n)
    (h : ((A.coordinate α i : A.positiveSemifield) : X.functionField) + A.coordinate α j ∈
      A.positiveSemifield) :
    OrderDual.ofDual (Tropical.untrop (l.toFun ⟨_, h⟩)) =
      max (A.tropicalCoordinates α l i) (A.tropicalCoordinates α l j) := by
  rw [l.map_add' (A.coordinate α i) (A.coordinate α j) ⟨_, h⟩ rfl, Tropical.untrop_add]
  rfl

/-- A tropical point does not see the monomial `X₀² X₁⁵` otherwise than through its coordinates:
with coordinates `(3, -1)` its value there is `2·3 + 5·(-1) = 1`. -/
theorem untrop_monomial_of_tropicalCoordinates {Y : Scheme.{0}} [IrreducibleSpace Y]
    (B : PositiveAtlas Y 2) (α : B.Index) (l : B.laminationSpace ℤ)
    (h : B.tropicalCoordinates α l = ![3, -1]) :
    OrderDual.ofDual (Tropical.untrop (l.toFun
      ⟨_, B.coordinates_single_one_mem α (Finsupp.single 0 2 + Finsupp.single 1 5)⟩)) = 1 := by
  rw [B.tropicalValue_monomial, h]
  simp [Fin.sum_univ_two]

section Tautological

open StandardTorusAtlas

/-- On the one-chart atlas of the torus `𝔾_mⁿ` the tropical point built from a vector `x` of an
ordered group has that vector as its coordinates. -/
theorem taut_tropicalCoordinates_pointOfCoordinates {n : ℕ} {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (x : Fin n → R) :
    (tautAtlas n).tropicalCoordinates () (pointOfCoordinates x) = x := by
  funext j
  have h := pointOfCoordinates_x x j
  change OrderDual.ofDual (Tropical.untrop
    ((pointOfCoordinates x).toFun ⟨_, x_mem_positiveSemifield j⟩)) = _
  rw [h]
  rfl

/-- A computed coordinate vector: on the one-chart atlas of `𝔾_m²` the integral tropical point
with values `3` at `X₀` and `-1` at `X₁` has tropical coordinates `(3, -1)`. -/
theorem taut_tropicalCoordinates :
    (tautAtlas 2).tropicalCoordinates () (pointOfCoordinates (![3, -1] : Fin 2 → ℤ)) =
      ![3, -1] :=
  taut_tropicalCoordinates_pointOfCoordinates _

/-- The coordinates tell tropical points apart: the points of `𝔾_m²` with values `(3, -1)` and
`(-3, 1)` differ, and the first one does not have the coordinates of the second. -/
theorem taut_tropicalCoordinates_ne :
    (tautAtlas 2).tropicalCoordinates () (pointOfCoordinates (![3, -1] : Fin 2 → ℤ)) ≠
      ![-3, 1] := by
  rw [taut_tropicalCoordinates]
  intro h
  have := congrFun h 0
  simp at this

/-- A convex function that is not linear: on the tropical points of `𝔾_m` the absolute value
of the coordinate is convex. -/
theorem taut_isConvex_abs :
    (tautAtlas 1).IsConvex
      (fun l : (tautAtlas 1).laminationSpace ℤ => |(tautAtlas 1).tropicalCoordinates () l 0|) :=
  fun _ l₁ l₂ l₃ e => by
    have e' : (tautAtlas 1).tropicalCoordinates () l₃ 0 =
        (tautAtlas 1).tropicalCoordinates () l₁ 0 + (tautAtlas 1).tropicalCoordinates () l₂ 0 :=
      congrFun e 0
    change |(tautAtlas 1).tropicalCoordinates () l₃ 0| ≤
      |(tautAtlas 1).tropicalCoordinates () l₁ 0| + |(tautAtlas 1).tropicalCoordinates () l₂ 0|
    rw [e']
    exact abs_add_le _ _

/-- A function that is not convex: minus the absolute value of the coordinate on the tropical
points of `𝔾_m` (at the points `1`, `-1` and their sum `0` it reads `0 ≤ -2`). -/
theorem taut_not_isConvex_neg_abs :
    ¬ (tautAtlas 1).IsConvex
      (fun l : (tautAtlas 1).laminationSpace ℤ => -|(tautAtlas 1).tropicalCoordinates () l 0|) :=
  fun h => by
    have key := h () (pointOfCoordinates ![1]) (pointOfCoordinates ![-1])
      (pointOfCoordinates ![0])
      (by rw [taut_tropicalCoordinates_pointOfCoordinates,
        taut_tropicalCoordinates_pointOfCoordinates, taut_tropicalCoordinates_pointOfCoordinates]
          funext j
          fin_cases j
          simp)
    simp only [taut_tropicalCoordinates_pointOfCoordinates] at key
    norm_num at key

end Tautological

/-- Convexity is subadditivity in the coordinates of each chart: through the bijection of a
chart's coordinates with `Rⁿ`, a function is convex exactly when it is subadditive on `Rⁿ` in
every chart. -/
theorem isConvex_iff_forall_isSubadditive {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (F : A.laminationSpace R → ℤ) :
    A.IsConvex F ↔ ∀ α, Function.IsSubadditive
      (F ∘ (Equiv.ofBijective _ (A.tropicalCoordinates_bijective α)).symm) :=
  A.isConvex_iff_isSubadditive F

end TropicalCoordinatesProbe
