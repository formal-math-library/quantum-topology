/-
Tests for the coefficients of a normalized exchange relation.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Published.Cluster.NormalizedCoefficients

/-!
# Tests for normalized exchange coefficients

* Formula, the symmetry `p⁺ ↔ p⁻` for the inverse ratio, and the coefficients of a normalized
  exchange pattern.
* Values in the tropical semifield on one generator `p`: the ratios `p²` and `p⁻³` have the pairs
  `(p², 1)` and `(1, p³)`, in the group ring too.
* The mutation of a seed with coefficients in `P` satisfies the exchange relation with the exchange
  coefficients of its coefficient `y_k`.
* In the group ring the two exchange coefficients of ratio `1` in a tropical semifield have the sum
  `2`, not `1`.
-/

namespace Published.Cluster

namespace NormalizedCoefficientsSanity

open ClusterAlgebra

section General

variable {P : Type*} [CoefficientSemifield P]

/-- Value. The pair of ratio `u` is `(u / (1 ⊕ u), 1 / (1 ⊕ u))`. -/
theorem normalizedCoefficients_val (u : P) :
    (normalizedCoefficients P u).1 = (u / (1 + u), 1 / (1 + u)) :=
  rfl

/-- Property. The two coefficients have the auxiliary sum `1` and the ratio `u`. -/
theorem normalizedCoefficients_add_div (u : P) :
    (normalizedCoefficients P u).1.1 + (normalizedCoefficients P u).1.2 = 1 ∧
      (normalizedCoefficients P u).1.1 / (normalizedCoefficients P u).1.2 = u :=
  ⟨(normalizedCoefficients P u).2, (normalizedCoefficients P).symm_apply_apply u⟩

/-- Property. The inverse ratio has the same two coefficients in the opposite order. -/
theorem normalizedCoefficients_inv (u : P) :
    (normalizedCoefficients P u⁻¹).1 = (normalizedCoefficients P u).1.swap := by
  have h : (⟨(normalizedCoefficients P u).1.swap,
      (add_comm _ _).trans (normalizedCoefficients P u).2⟩ : {p : P × P // p.1 + p.2 = 1}) =
      normalizedCoefficients P u⁻¹ := by
    rw [← Equiv.symm_apply_eq]
    exact (inv_div _ _).symm.trans (congrArg _ ((normalizedCoefficients P).symm_apply_apply u))
  exact (congrArg Subtype.val h).symm

/-- Property. In a normalized exchange pattern the coefficients along an edge are the normalized
coefficients of their ratio. -/
theorem coeff_eq_normalizedCoefficients {I : Type*} [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]
    (M : ExchangePattern P I) (hM : M.IsNormalized) (t : RegularTree I) (j : I) :
    ((M.mono t j).coeff, (M.mono (t.step j) j).coeff) =
      (normalizedCoefficients P ((M.mono t j).coeff / (M.mono (t.step j) j).coeff)).1 :=
  congrArg Subtype.val ((normalizedCoefficients P).apply_symm_apply ⟨(_, _), hM t j⟩).symm

/-- Property. The exchange relation of a seed with coefficients in `P` has the exchange
coefficients of its coefficient `y_k`. -/
theorem x_mul_mutate_x {F ι : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F] [Fintype ι]
    [DecidableEq ι] (S : _root_.Cluster.SemifieldSeed P F ι) (k : ι) :
    S.x k * (S.mutate k).x k =
      algebraMap _ F (exchangeCoefficients (S.y k)).1 * ∏ i, S.x i ^ (S.B i k).toNat +
        algebraMap _ F (exchangeCoefficients (S.y k)).2 * ∏ i, S.x i ^ (-S.B i k).toNat := by
  have hx : S.x k ≠ 0 := S.algebraicIndependent.ne_zero k
  let c : P →* F := _root_.Cluster.SemifieldSeed.coeff
  have h1 : algebraMap _ F (exchangeCoefficients (S.y k)).1 = c (S.y k) / c (S.y k + 1) := by
    rw [add_comm, ← map_div]
    rfl
  have h2 : algebraMap _ F (exchangeCoefficients (S.y k)).2 = 1 / c (S.y k + 1) := by
    rw [add_comm, ← map_one c, ← map_div]
    rfl
  have h3 : (S.mutate k).x k = S.exchangeVariable k := Function.update_self k _ _
  have h4 : c (S.y k + 1) ≠ 0 := ((Group.isUnit _).map c).ne_zero
  rw [h1, h2, h3, _root_.Cluster.SemifieldSeed.exchangeVariable]
  change S.x k * ((c (S.y k) * _ + _) / (c (S.y k + 1) * S.x k)) = _
  field_simp

end General

section Tropical

/-- Example. In the tropical semifield on one generator `p` the ratio `p ^ 2` has the normalized
coefficients `p ^ 2` and `1`. -/
theorem normalizedCoefficients_sq :
    (normalizedCoefficients (TropicalSemifield Unit) (TropicalSemifield.gen () ^ 2)).1 =
      (TropicalSemifield.gen () ^ 2, 1) := by
  have h : (1 : TropicalSemifield Unit) + TropicalSemifield.gen () ^ 2 = 1 := by
    ext i
    rfl
  rw [normalizedCoefficients_val, h, div_one, div_one]

/-- Example. In the tropical semifield on one generator `p` the ratio `p ^ (-3)` has the normalized
coefficients `1` and `p ^ 3`. -/
theorem normalizedCoefficients_inv_cube :
    (normalizedCoefficients (TropicalSemifield Unit) (TropicalSemifield.gen () ^ (-3 : ℤ))).1 =
      (1, TropicalSemifield.gen () ^ 3) := by
  have h : (1 : TropicalSemifield Unit) + TropicalSemifield.gen () ^ (-3 : ℤ) =
      TropicalSemifield.gen () ^ (-3 : ℤ) := by
    ext i
    rfl
  rw [normalizedCoefficients_val, h, div_self', one_div, ← zpow_neg]
  rfl

/-- Example. The exchange coefficients of the ratio `p ^ (-3)` are `1` and `p ^ 3` in the group
ring. -/
theorem exchangeCoefficients_inv_cube :
    exchangeCoefficients (TropicalSemifield.gen () ^ (-3 : ℤ)) =
      (1, MonoidAlgebra.single (TropicalSemifield.gen () ^ 3) 1) := by
  rw [exchangeCoefficients, normalizedCoefficients_inv_cube]
  rfl

/-- Non-example. The sum of the exchange coefficients in the group ring is not the auxiliary sum:
for the ratio `1` in the tropical semifield it is `2`. -/
theorem exchangeCoefficients_add_ne :
    (exchangeCoefficients (1 : TropicalSemifield Unit)).1 +
      (exchangeCoefficients (1 : TropicalSemifield Unit)).2 = 2 := by
  have h : (1 : TropicalSemifield Unit) + 1 = 1 := by
    ext i
    simp
  rw [exchangeCoefficients, normalizedCoefficients_val, h, div_one, Prod.map_fst, Prod.map_snd,
    map_one, one_add_one_eq_two]

end Tropical

end NormalizedCoefficientsSanity

end Published.Cluster
