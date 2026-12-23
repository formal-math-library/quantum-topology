import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates.Injective
import Canon.Models.TautologicalAtlas
import Mathlib.Algebra.Order.Positive.Field

noncomputable section

namespace TropicalInjectiveTests

open AlgebraicGeometry

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The inverse coordinate `(X_j^α)⁻¹ = X^{-e_j}` lies in `Q₊(X)`, and it is the inverse of
`X_j^α`: `X_j^α` has its inverse in `Q₊(X)` (pdf p. 39: the coordinates are positive).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem inv_coordinate_mem (α : A.Index) (j : Fin n) :
    (A.chart α).coordinates (AddMonoidAlgebra.single (-Finsupp.single j 1) 1) ∈
        A.positiveSemifield ∧
      (A.chart α).coordinates (AddMonoidAlgebra.single (-Finsupp.single j 1) 1) *
        ((A.coordinate α j : A.positiveSemifield) : X.functionField) = 1 := by
  refine ⟨A.coordinates_single_one_mem α _, ?_⟩
  change (A.chart α).coordinates _ * (A.chart α).coordinates _ = 1
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, map_one]

/-- Every point of the tropicalization `X(ℤ^t)` takes the value `1 = trop 0` at every positive
rational constant: a tropical point does not see coefficients (only exponents).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem laminationSpace_const (l : A.laminationSpace ℤ) (α : A.Index) {c : ℚ} (hc : 0 < c) :
    l.toFun ⟨_, A.coordinates_single_zero_mem α hc⟩ = 1 := by
  have key := PositiveAtlas.Point.eq_on_const l
    ({ toFun := fun _ => 1
       map_add' := fun _ _ _ _ => (Tropical.add_self (1 : Tropical ℤᵒᵈ)).symm
       map_mul' := fun _ _ _ _ => (mul_one (1 : Tropical ℤᵒᵈ)).symm } : A.laminationSpace ℤ)
    α hc
  exact key

/-- At the constant `c = 7/3`: the value of a point of `X(ℤ^t)` is `trop 0`, so its tropical
reading is `0` (not `log(7/3)`, not the valuation of a coefficient).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem laminationSpace_seven_thirds (l : A.laminationSpace ℤ) (α : A.Index) :
    OrderDual.ofDual (Tropical.untrop
      (l.toFun ⟨_, A.coordinates_single_zero_mem α (by norm_num : (0 : ℚ) < 7 / 3)⟩)) = 0 := by
  rw [laminationSpace_const A l α (by norm_num : (0 : ℚ) < 7 / 3)]
  rfl

/-- Two points of `X(ℤ^t)` with the same tropical coordinates in one chart are equal.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem eq_of_tropicalCoordinates_eq (α : A.Index) (l l' : A.laminationSpace ℤ)
    (h : A.tropicalCoordinates α l = A.tropicalCoordinates α l') : l = l' :=
  A.tropicalCoordinates_injective α h

/-- The scaling action of `ℚ_{>0}` on `X(ℚ^t)` is invertible: `C⁻¹ · (C · l) = l`, proved
through the tropical coordinates of one chart (the module's injectivity), since
`x_j(C⁻¹ · (C · l)) = C⁻¹ C x_j(l)`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem rescale_inv_rescale (C : ℚ) (hC : 0 < C) (l : A.laminationSpace ℚ) :
    A.rescale C⁻¹ (inv_pos.mpr hC) (A.rescale C hC l) = l := by
  obtain ⟨α⟩ := A.nonempty
  apply A.tropicalCoordinates_injective α
  funext j
  simp only [PositiveAtlas.tropicalCoordinates, PositiveAtlas.rescale, Tropical.untrop_trop,
    OrderDual.ofDual_toDual]
  rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

/-- Points of `X(ℝ_{>0})` (the positive real semifield, pdf p. 39) with the same values on the
coordinates `X_j^α` of one chart are equal.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem positiveReal_point_ext (α : A.Index) (l l' : A.Point {x : ℝ // 0 < x})
    (h : ∀ j, l.toFun (A.coordinate α j) = l'.toFun (A.coordinate α j)) : l = l' :=
  PositiveAtlas.Point.ext_of_coordinate α h

/-- Points of `X(ℝ_{>0})` agree on the constant `5`: the value at a positive constant is
forced (for `ℝ_{>0}` it is the constant itself; here only agreement is proved).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem positiveReal_const_five (α : A.Index) (l l' : A.Point {x : ℝ // 0 < x}) :
    l.toFun ⟨_, A.coordinates_single_zero_mem α (by norm_num : (0 : ℚ) < 5)⟩ =
      l'.toFun ⟨_, A.coordinates_single_zero_mem α (by norm_num : (0 : ℚ) < 5)⟩ :=
  PositiveAtlas.Point.eq_on_const l l' α (by norm_num : (0 : ℚ) < 5)

/-- A computed value: in a chart of rank two where `l ∈ X(ℤ^t)` has tropical coordinates
`(x₀, x₁) = (3, -1)`, the monomial `X₀² X₁⁵` takes the tropical value `2·3 + 5·(-1) = 1`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropicalValue_two_five {Y : Scheme.{0}} [IrreducibleSpace Y] (B : PositiveAtlas Y 2)
    (α : B.Index) (l : B.laminationSpace ℤ) (h : B.tropicalCoordinates α l = ![3, -1]) :
    OrderDual.ofDual (Tropical.untrop (l.toFun
      ⟨_, B.coordinates_single_one_mem α (Finsupp.single 0 2 + Finsupp.single 1 5)⟩)) = 1 := by
  rw [B.tropicalValue_monomial, h]
  simp [Fin.sum_univ_two]

/-- A computed value: with the same coordinates `(3, -1)`, the inverse coordinate `X₀⁻¹` takes
the tropical value `-3`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropicalValue_inv_x₀ {Y : Scheme.{0}} [IrreducibleSpace Y] (B : PositiveAtlas Y 2)
    (α : B.Index) (l : B.laminationSpace ℤ) (h : B.tropicalCoordinates α l = ![3, -1]) :
    OrderDual.ofDual (Tropical.untrop (l.toFun
      ⟨_, B.coordinates_single_one_mem α (-Finsupp.single 0 1)⟩)) = -3 := by
  rw [B.tropicalValue_monomial, h]
  simp [Fin.sum_univ_two]

/-- The integral tropical coordinates of a chart are coordinates on `X(ℤ^t)`: every `x ∈ ℤⁿ` is
the coordinate vector of exactly one point (p. 39). This follows from bijectivity of
`A.tropicalCoordinates α`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem existsUnique_integral_point (α : A.Index) (x : Fin n → ℤ) :
    ∃! l : A.laminationSpace ℤ, A.tropicalCoordinates α l = x :=
  (A.tropicalCoordinates_bijective α).existsUnique x

/-- The max-plus evaluation at `x = (3, -1)` of `1 + X₀² X₁⁵` is `max(0, 2·3 + 5·(-1)) = 1`
(a min-plus reading gives `0`; a reading that adds the coefficients gives another value).
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropEval_one_add_monomial :
    tropEval (![3, -1] : Fin 2 → ℤ)
      (AddMonoidAlgebra.single 0 1 +
        AddMonoidAlgebra.single (Finsupp.single 0 2 + Finsupp.single 1 5) 1) = (1 : ℤ) := by
  rw [tropEval_add _ (latticeTorus.coeff_single_nonneg _ zero_le_one)
      (latticeTorus.coeff_single_nonneg _ zero_le_one),
    tropEval_single _ _ one_ne_zero, tropEval_single _ _ one_ne_zero]
  simp [Fin.sum_univ_two]

/-- The same value read in `ℤ`: `tropValue` gives `1`, not the min-plus `0`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropValue_one_add_monomial :
    tropValue (![3, -1] : Fin 2 → ℤ)
      (AddMonoidAlgebra.single 0 1 +
        AddMonoidAlgebra.single (Finsupp.single 0 2 + Finsupp.single 1 5) 1) = 1 ∧
    tropValue (![3, -1] : Fin 2 → ℤ)
      (AddMonoidAlgebra.single 0 1 +
        AddMonoidAlgebra.single (Finsupp.single 0 2 + Finsupp.single 1 5) 1) ≠ 0 := by
  rw [tropValue, tropEval_one_add_monomial, WithBot.unbotD_coe]
  exact ⟨rfl, one_ne_zero⟩

/-- The point of `X(ℤ^t)` with tropical coordinates `(3, -1)` in a chart of rank two takes the
tropical value `2·3 + 5·(-1) = 1` at `X₀² X₁⁵`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem pointOfCoordinates_monomial {Y : Scheme.{0}} [IrreducibleSpace Y]
    (B : PositiveAtlas Y 2) (α : B.Index) :
    OrderDual.ofDual (Tropical.untrop ((B.pointOfCoordinates α (![3, -1] : Fin 2 → ℤ)).toFun
      ⟨_, B.coordinates_single_one_mem α (Finsupp.single 0 2 + Finsupp.single 1 5)⟩)) = 1 := by
  rw [B.tropicalValue_monomial, B.tropicalCoordinates_pointOfCoordinates]
  simp [Fin.sum_univ_two]

/-- The same point takes the value `max(3, -1) = 3` at the positive function `X₀ + X₁`
(not the min-plus `-1`): the tropical semifield is max-plus.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem pointOfCoordinates_x₀_add_x₁ {Y : Scheme.{0}} [IrreducibleSpace Y]
    (B : PositiveAtlas Y 2) (α : B.Index) :
    OrderDual.ofDual (Tropical.untrop ((B.pointOfCoordinates α (![3, -1] : Fin 2 → ℤ)).toFun
      ⟨_, B.add_mem_positiveSemifield (B.coordinate α 0).2 (B.coordinate α 1).2⟩)) = 3 := by
  have h1 : ∀ m, 0 ≤ (1 : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).coeff m := fun m => by
    rw [AddMonoidAlgebra.one_def]
    exact latticeTorus.coeff_single_nonneg 0 zero_le_one m
  have hx : ∀ j : Fin 2, ∀ m,
      0 ≤ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)).coeff m :=
    fun j => latticeTorus.coeff_single_nonneg _ zero_le_one
  have hx0 : AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ) => p.coeff (Finsupp.single 0 1)) h0
    simp at this
  have hsum : ∀ m, 0 ≤ (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) +
      AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)).coeff m := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hx 0 m) (hx 1 m)
  have e : ((⟨_, B.add_mem_positiveSemifield (B.coordinate α 0).2 (B.coordinate α 1).2⟩ :
      B.positiveSemifield) : Y.functionField) * (B.chart α).coordinates 1 =
        (B.chart α).coordinates
          (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) +
            AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)) := by
    rw [map_one, mul_one, map_add]
    rfl
  have hv := B.pointValue_eq α (![3, -1] : Fin 2 → ℤ) _
    (add_ne_zero_of_coeff_nonneg hx0 (hx 0) (hx 1)) one_ne_zero hsum h1 e
  change OrderDual.ofDual (Tropical.untrop (Tropical.trop (OrderDual.toDual _))) = 3
  rw [Tropical.untrop_trop, OrderDual.ofDual_toDual, hv, tropValue, tropValue,
    tropEval_add _ (hx 0) (hx 1), tropEval_single _ _ one_ne_zero,
    tropEval_single _ _ one_ne_zero, AddMonoidAlgebra.one_def, tropEval_single _ _ one_ne_zero]
  simp [Fin.sum_univ_two]
  rfl

/-- Agreement with the standing tropicalization at a named input: `F = 3X₀ + 2` (coefficients
in `ℕ`) at `x₀ = 5` has tropicalization `max(5, 0) = 5`, computed through `tropEval`.
See more: fock-goncharov-cluster-ensembles, §4.2, unnumbered (around formulas 72-73).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem tropicalization_three_x_add_two :
    (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (3 : ℕ) +
      AddMonoidAlgebra.single 0 2 : AddMonoidAlgebra ℕ (Fin 1 →₀ ℤ)).tropicalization
        (![5] : Fin 1 → ℤ) = (5 : ℤ) := by
  rw [← tropEval_map_natCast, map_add, AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.mapRingHom_single,
    tropEval_add _ (latticeTorus.coeff_single_nonneg _ (by norm_num))
      (latticeTorus.coeff_single_nonneg _ (by norm_num)),
    tropEval_single _ _ (by norm_num), tropEval_single _ _ (by norm_num)]
  simp

open TautologicalAtlasModel

/-- Closed: on the tautological atlas of `𝔾_m²` (one chart, the identity), the point of
`X(ℤ^t)` with tropical coordinates `(3, -1)` takes the value `max(3, -1) = 3` at `X₀ + X₁`.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem taut_pointOfCoordinates_x₀_add_x₁ :
    OrderDual.ofDual (Tropical.untrop
      (((tautAtlas 2).pointOfCoordinates () (![3, -1] : Fin 2 → ℤ)).toFun
        ⟨_, (tautAtlas 2).add_mem_positiveSemifield ((tautAtlas 2).coordinate () 0).2
          ((tautAtlas 2).coordinate () 1).2⟩)) = 3 :=
  pointOfCoordinates_x₀_add_x₁ (tautAtlas 2) ()

/-- Closed: on the tautological atlas of `𝔾_m²`, the points of `X(ℤ^t)` with coordinates
`(3, -1)` and `(0, 0)` differ, so `X(ℤ^t)` is not a single point.
See more: fock-goncharov-cluster-ensembles, §4/§4.1, unnumbered (Background).
Catalogue: qt-not-positive-real-points-logarithmic-and-tropical-coordinates-co. -/
theorem taut_points_ne :
    (tautAtlas 2).pointOfCoordinates () (![3, -1] : Fin 2 → ℤ) ≠
      (tautAtlas 2).pointOfCoordinates () ![0, 0] := by
  intro h
  have h' := congrArg ((tautAtlas 2).tropicalCoordinates ()) h
  have h1 := (tautAtlas 2).tropicalCoordinates_pointOfCoordinates () (![3, -1] : Fin 2 → ℤ)
  have h2 := (tautAtlas 2).tropicalCoordinates_pointOfCoordinates () (![0, 0] : Fin 2 → ℤ)
  have h0 := congrFun (h1.symm.trans (h'.trans h2)) 0
  simp at h0

end TropicalInjectiveTests
