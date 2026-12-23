/-
Tests for the vertex models of the vector representations.
-/
import Canon.Lemmas.Links2.VertexModel.Vector
import Canon.Published2.VertexModel.VectorRepresentation

/-!
# Tests for the vertex models of the vector representations

* The vertex models of the orthogonal and of the symplectic series are regular, so that they give
  invariants of framed links.
* A circle has the quantum dimension of the vector representation as its value, up to a sign, a curl
  is a power of `q` times a vertical strand, and the two crossings and the two smoothings satisfy
  the relation of the Dubrovnik polynomial.
* For `sp_2` the weights are those of the Jones polynomial.
-/

namespace Published2.VectorRepresentationSanity

open Diagram VertexModel BMW YangBaxter

variable {K : Type*} [Field K] {q : K}

/-- Example: the vertex models of the orthogonal series are regular. -/
theorem isRegular_orthogonal (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (N : ℕ) :
    (vectorRepresentation 1 N q).IsRegular := by
  rw [vectorRepresentation_eq_ofWeights (orthDatum_isVector K q hq hz N)]
  exact isRegular_datum _

/-- Example: the vertex models of the symplectic series are regular. -/
theorem isRegular_symplectic (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (n : ℕ) :
    (vectorRepresentation (-1) (2 * n) q).IsRegular := by
  rw [vectorRepresentation_eq_ofWeights (sympDatum_isVector K q hq hz n)]
  exact isRegular_datum _

/-- Value: for `so_N` a circle has the quantum dimension `1 + [N - 1]` of the vector representation
as its value. -/
theorem operator_circle_orthogonal (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (N : ℕ) :
    (vectorRepresentation 1 N q).operator [[.max], [.min]] 0 0 (by decide) =
      (1 + (q ^ ((N : ℤ) - 1) - q ^ (1 - (N : ℤ))) / (q - q⁻¹)) • 1 := by
  have h := orthDatum_isVector K q hq hz N
  rw [vectorRepresentation_eq_ofWeights h, operator_datum_circle, h.a_eq, h.q_eq]
  simp [← zpow_neg]

/-- Value: for `sp_{2n}` a circle has the value `1 - [2n + 1]`. -/
theorem operator_circle_symplectic (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (n : ℕ) :
    (vectorRepresentation (-1) (2 * n) q).operator [[.max], [.min]] 0 0 (by decide) =
      (1 - (q ^ (2 * (n : ℤ) + 1) - q ^ (-(2 * (n : ℤ) + 1))) / (q - q⁻¹)) • 1 := by
  have h := sympDatum_isVector K q hq hz n
  rw [vectorRepresentation_eq_ofWeights h, operator_datum_circle, h.a_eq, h.q_eq]
  simp [← zpow_neg]
  ring

/-- Value: for `so_N` a positive curl is `q ^ (N - 1)` times a vertical strand. -/
theorem operator_curl_orthogonal (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (N : ℕ) :
    (vectorRepresentation 1 N q).operator [[.max, .id], [.id, .crossPos], [.min, .id]] 1 1
      (by decide) = q ^ ((N : ℤ) - 1) • 1 := by
  have h := orthDatum_isVector K q hq hz N
  rw [vectorRepresentation_eq_ofWeights h, operator_datum_curl, h.a_eq]
  simp

/-- Property: the relation of the Dubrovnik polynomial for `so_N`. -/
theorem operator_sub_orthogonal (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (N : ℕ) :
    (vectorRepresentation 1 N q).operator [[.crossPos]] 2 2 (by decide) -
        (vectorRepresentation 1 N q).operator [[.crossNeg]] 2 2 (by decide) =
      (q - q⁻¹) • (1 - (vectorRepresentation 1 N q).operator [[.min], [.max]] 2 2 (by decide)) := by
  have h := orthDatum_isVector K q hq hz N
  rw [vectorRepresentation_eq_ofWeights h, operator_datum_sub, h.q_eq]

/-- Value: the weights of the extrema for `sp_2`. -/
theorem weight_max_sp_two (a b : Fin 2) : (vectorRepresentation (-1) 2 q).weight .max ![] ![a, b] =
    !![0, 1; -q ^ 2, 0] a b := by
  change (if b = Fin.rev a then (vectorWeight (-1) 2 q a)⁻¹ else 0) = _
  fin_cases a <;> fin_cases b <;> simp [vectorWeight, vectorRho]

/-- Value: for `sp_2` a crossing has the weights of the vertex model of the Jones polynomial. -/
theorem weight_crossPos_sp_two (hq : q ≠ 0) (a b c d : Fin 2) :
    (vectorRepresentation (-1) 2 q).weight .crossPos ![a, b] ![c, d] =
      if a = c ∧ b = d then (if a = b then q else if a = 0 then q - q⁻¹ ^ 3 else 0)
      else if a = d ∧ b = c then q⁻¹ else 0 := by
  change vectorBraiding (-1) 2 q (a, b) (c, d) = _
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho]
  field_simp
  ring

end Published2.VectorRepresentationSanity
