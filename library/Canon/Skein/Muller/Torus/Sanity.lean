/-
Tests for the Muller algebra `X(Δ)` of a triangulation.
-/
import Canon.Skein.Muller.Torus
import Canon.Surface.IdealTriangulation.VertexMatrix.Sanity
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorusLattice
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for `Surface.IdealTriangulation.MullerTorus`

Throughout `q = r ^ 8`, `P` is the vertex matrix of the triangulation and `X a` is the
generator `MullerTorus.gen r T a` of an edge.

* The relations `X a * X b = q ^ P a b • (X b * X a)` (`gen_mul_gen`), the invertibility of the
  generators (`isUnit_gen`) and the presentation by these generators and relations
  (`existsUnique_algHom_gen`).
* The normalized monomials form a basis (`linearIndependent_monomial`, `span_monomial`), the
  one of the weight `0` is `1` (`monomial_zero`), and the normalized monomial of two generators
  is their Weyl ordered product `q ^ (-P a b / 2) • (X a * X b)`, which does not depend on the
  order (`monomial_single_add_single`, `monomial_single_add_single_comm`).
* Values: in the ideal triangle `X 1 * X 0 = q • (X 0 * X 1)`, and the two generators commute
  only when `q = 1`; in the square cut by a diagonal two sides at an end of the diagonal satisfy
  `X 1 * X 4 = q • (X 4 * X 1)` and two opposite sides commute; in the annulus with one marked
  point on each boundary circle the two arcs satisfy `X 1 * X 0 = q ^ 2 • (X 0 * X 1)` and the
  generators of the boundary loops commute with every generator; for the once-punctured torus,
  outside the source's setting, the generators commute.  Over the Laurent polynomials in
  `t = q ^ (1 / 8)`, the ground ring of the source, the relations read
  `X a * X b = t ^ (8 * P a b) • (X b * X a)` (`laurent_gen_mul_gen`).
* Over a domain the Muller algebra is a domain (`eq_zero_or_eq_zero_of_mul_eq_zero`) and has a
  skew field of fractions, in which every element is a left and a right fraction
  (`exists_algHom_skewField`).
-/

namespace Surface

namespace MullerTorusSanity

open IdealTriangulation Skein.QuantumTorus

/-! ### Properties -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R]

omit [DecidableEq E] in
/-- The form of the vertex matrix is antisymmetric. -/
theorem form_vertexMatrix_antisymm (T : IdealTriangulation S F E) (k l : E → ℤ) :
    Cluster.TorusModel.form T.vertexMatrix l k = -Cluster.TorusModel.form T.vertexMatrix k l := by
  have h : ∀ a b, T.vertexMatrix b a = -T.vertexMatrix a b := fun a b => by
    have h1 := congrFun (congrFun (VertexMatrixSanity.vertexMatrix_transpose T) a) b
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h1
  simp only [Cluster.TorusModel.form_apply, dotProduct, Matrix.mulVec, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h a b]
  ring

/-- The generators of two edges commute up to the power of `q = r ^ 8` given by the vertex
matrix: `X a * X b = q ^ P a b • (X b * X a)`. -/
theorem gen_mul_gen (T : IdealTriangulation S F E) (r : Rˣ) (a b : E) :
    MullerTorus.gen r T a * MullerTorus.gen r T b =
      (((r ^ 8) ^ T.vertexMatrix a b : Rˣ) : R) •
        (MullerTorus.gen r T b * MullerTorus.gen r T a) := by
  have h := e_mul_e_comm (R := R) (q := r ^ 4) (ω := Cluster.TorusModel.form T.vertexMatrix)
    (Pi.single a 1) (Pi.single b 1)
  rw [form_vertexMatrix_antisymm T (Pi.single a 1) (Pi.single b 1), sub_neg_eq_add, ← two_mul,
    Cluster.TorusModel.form_single, zpow_mul, zpow_ofNat, ← pow_mul] at h
  exact h

/-- The generators of the edges are invertible. -/
theorem isUnit_gen (T : IdealTriangulation S F E) (r : Rˣ) (a : E) :
    IsUnit (MullerTorus.gen (R := R) r T a) :=
  isUnit_e _

/-- The presentation of the Muller algebra: for units `u a` of an `R`-algebra `B`, one for
every edge, with `u a * u b = q ^ P a b • (u b * u a)`, there is exactly one algebra map from
the Muller algebra to `B` that sends the generator of every edge `a` to `u a`. -/
theorem existsUnique_algHom_gen (T : IdealTriangulation S F E) (r : Rˣ) {B : Type*} [Ring B]
    [Algebra R B] (u : E → Bˣ)
    (hu : ∀ a b : E, (u a : B) * u b =
      (((r ^ 8) ^ T.vertexMatrix a b : Rˣ) : R) • ((u b : B) * u a)) :
    ∃! φ : T.MullerTorus R r →ₐ[R] B, ∀ a : E, φ (MullerTorus.gen r T a) = u a := by
  refine existsUnique_algHom_single (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix)
    (fun k l => form_vertexMatrix_antisymm T k l) u fun a b => ?_
  rw [Cluster.TorusModel.form_single, zpow_mul, zpow_ofNat, ← pow_mul]
  exact hu a b

omit [DecidableEq E] in
/-- The normalized monomials are linearly independent. -/
theorem linearIndependent_monomial (T : IdealTriangulation S F E) (r : Rˣ) :
    LinearIndependent R (MullerTorus.monomial (R := R) r T) :=
  linearIndependent_e

omit [DecidableEq E] in
/-- The normalized monomials span the Muller algebra: with the previous test, they form a
basis. -/
theorem span_monomial (T : IdealTriangulation S F E) (r : Rˣ) :
    Submodule.span R (Set.range (MullerTorus.monomial (R := R) r T)) = ⊤ :=
  span_e

omit [DecidableEq E] in
/-- The normalized monomial of the weight `0` is the unit. -/
theorem monomial_zero (T : IdealTriangulation S F E) (r : Rˣ) :
    MullerTorus.monomial (R := R) r T 0 = 1 :=
  e_zero

/-- The normalized monomial of the sum of the weights of two edges is the Weyl ordered product
of their generators: `[X a X b] = q ^ (-P a b / 2) • (X a * X b)` with `q ^ (1 / 2) = r ^ 4`,
for generators with `X a * X b = q ^ P a b • (X b * X a)`. -/
theorem monomial_single_add_single (T : IdealTriangulation S F E) (r : Rˣ) (a b : E) :
    MullerTorus.monomial (R := R) r T (Pi.single a 1 + Pi.single b 1) =
      (((r ^ 4) ^ (-T.vertexMatrix a b) : Rˣ) : R) •
        (MullerTorus.gen r T a * MullerTorus.gen r T b) := by
  have h := e_mul_e (R := R) (q := r ^ 4) (ω := Cluster.TorusModel.form T.vertexMatrix)
    (Pi.single a 1) (Pi.single b 1)
  rw [Cluster.TorusModel.form_single] at h
  have h2 : MullerTorus.gen (R := R) r T a * MullerTorus.gen r T b =
      (((r ^ 4) ^ T.vertexMatrix a b : Rˣ) : R) •
        MullerTorus.monomial r T (Pi.single a 1 + Pi.single b 1) := h
  rw [h2, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- The Weyl ordered product does not depend on the order of the two generators. -/
theorem monomial_single_add_single_comm (T : IdealTriangulation S F E) (r : Rˣ) (a b : E) :
    (((r ^ 4) ^ (-T.vertexMatrix a b) : Rˣ) : R) •
        (MullerTorus.gen r T a * MullerTorus.gen r T b) =
      (((r ^ 4) ^ (-T.vertexMatrix b a) : Rˣ) : R) •
        (MullerTorus.gen r T b * MullerTorus.gen r T a) := by
  rw [← monomial_single_add_single, ← monomial_single_add_single, add_comm]

/-- Two generators commute exactly when `q ^ P a b = 1`, over a ring that is not zero. -/
theorem gen_mul_gen_comm_iff [Nontrivial R] (T : IdealTriangulation S F E) (r : Rˣ) (a b : E) :
    MullerTorus.gen (R := R) r T a * MullerTorus.gen r T b =
        MullerTorus.gen r T b * MullerTorus.gen r T a ↔
      (r ^ 8) ^ T.vertexMatrix a b = 1 := by
  have hu : IsUnit (MullerTorus.gen (R := R) r T b * MullerTorus.gen r T a) :=
    (isUnit_gen T r b).mul (isUnit_gen T r a)
  rw [gen_mul_gen]
  constructor
  · intro h
    have h1 : ((((r ^ 8) ^ T.vertexMatrix a b : Rˣ) : R) - 1) •
        (MullerTorus.gen (R := R) r T b * MullerTorus.gen r T a) = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    obtain ⟨v, hv⟩ := hu
    rw [← hv] at h1
    have h2 : ((((r ^ 8) ^ T.vertexMatrix a b : Rˣ) : R) - 1) • (1 : T.MullerTorus R r) = 0 := by
      have h3 := congrArg (fun x => x * ((v⁻¹ : (T.MullerTorus R r)ˣ) : T.MullerTorus R r)) h1
      simp only [smul_mul_assoc, Units.mul_inv, zero_mul] at h3
      exact h3
    have h4 : (((r ^ 8) ^ T.vertexMatrix a b : Rˣ) : R) - 1 = 0 := by
      have h5 := smul_e_injective (q := r ^ 4)
        (ω := Cluster.TorusModel.form T.vertexMatrix) (0 : E → ℤ)
      rw [← e_zero (q := r ^ 4) (ω := Cluster.TorusModel.form T.vertexMatrix)] at h2
      exact h5 (h2.trans (zero_smul R _).symm)
    exact Units.ext (sub_eq_zero.1 h4)
  · intro h
    rw [h, Units.val_one, one_smul]

end

/-! ### Values -/

/-- The labelling of the ideal triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by the diagonal `0`: the sides of the square are
`1, 2, 3, 4` in counterclockwise order, and the diagonal joins the common vertex of `4` and `1`
to the common vertex of `2` and `3`. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square, glued from two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- The annulus, glued from two ideal triangles along two sides of each. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

section

variable {R : Type*} [CommRing R]

/-- In the ideal triangle the half-edge of the side `1` is clockwise to the half-edge of the
side `0` at their common vertex, so `P 1 0 = 1`: the generators satisfy
`X 1 * X 0 = q • (X 0 * X 1)` with `q = r ^ 8`. -/
theorem tri_gen_mul_gen (r : Rˣ) :
    MullerTorus.gen r tri 1 * MullerTorus.gen r tri 0 =
      ((r ^ 8 : Rˣ) : R) • (MullerTorus.gen r tri 0 * MullerTorus.gen r tri 1) := by
  have h : tri.vertexMatrix 1 0 = 1 := by
    have h1 : tri.vertexMatrix = !![0, -1, 1; 1, 0, -1; -1, 1, 0] :=
      VertexMatrixSanity.vertexMatrix_tri
    rw [h1]
    decide
  rw [gen_mul_gen, h, zpow_one]

/-- The Muller algebra of the ideal triangle is not commutative when `q = r ^ 8` is not `1`,
and its generators of the sides `0` and `1` commute when `q = 1`. -/
theorem tri_gen_comm_iff [Nontrivial R] (r : Rˣ) :
    MullerTorus.gen (R := R) r tri 1 * MullerTorus.gen r tri 0 =
        MullerTorus.gen r tri 0 * MullerTorus.gen r tri 1 ↔ r ^ 8 = 1 := by
  have h : tri.vertexMatrix 1 0 = 1 := by
    have h1 : tri.vertexMatrix = !![0, -1, 1; 1, 0, -1; -1, 1, 0] :=
      VertexMatrixSanity.vertexMatrix_tri
    rw [h1]
    decide
  rw [gen_mul_gen_comm_iff, h, zpow_one]

/-- In the square cut by a diagonal the sides `1` and `4` meet at an end of the diagonal, where
the half-edge of `1` is clockwise to the half-edge of `4`: `X 1 * X 4 = q • (X 4 * X 1)`,
although the two sides lie on different triangles.  The opposite sides `1` and `3` have no
common vertex, and their generators commute. -/
theorem quad_gen_mul_gen (r : Rˣ) :
    MullerTorus.gen r quad 1 * MullerTorus.gen r quad 4 =
        ((r ^ 8 : Rˣ) : R) • (MullerTorus.gen r quad 4 * MullerTorus.gen r quad 1) ∧
      MullerTorus.gen (R := R) r quad 1 * MullerTorus.gen r quad 3 =
        MullerTorus.gen r quad 3 * MullerTorus.gen r quad 1 := by
  have h1 : quad.vertexMatrix =
      !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0] :=
    VertexMatrixSanity.vertexMatrix_quad
  have h : quad.vertexMatrix 1 4 = 1 ∧ quad.vertexMatrix 1 3 = 0 := by
    rw [h1]
    decide
  constructor
  · rw [gen_mul_gen, h.1, zpow_one]
  · rw [gen_mul_gen, h.2, zpow_zero, Units.val_one, one_smul]

/-- In the annulus with one marked point on each boundary circle the two arcs `0` and `1` meet
at both marked points, and `P 1 0 = 2`: `X 1 * X 0 = q ^ 2 • (X 0 * X 1)`.  The rows of the
boundary loops `2` and `3` in the vertex matrix vanish, and their generators commute with the
generator of every edge. -/
theorem ann_gen_mul_gen (r : Rˣ) :
    MullerTorus.gen r ann 1 * MullerTorus.gen r ann 0 =
        (((r ^ 8) ^ 2 : Rˣ) : R) • (MullerTorus.gen r ann 0 * MullerTorus.gen r ann 1) ∧
      ∀ a : Fin 4, MullerTorus.gen (R := R) r ann 2 * MullerTorus.gen r ann a =
        MullerTorus.gen r ann a * MullerTorus.gen r ann 2 := by
  have h1 : ann.vertexMatrix = !![0, -2, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :=
    VertexMatrixSanity.vertexMatrix_ann
  have h : ann.vertexMatrix 1 0 = 2 ∧ ∀ a : Fin 4, ann.vertexMatrix 2 a = 0 := by
    rw [h1]
    decide
  constructor
  · rw [gen_mul_gen, h.1]
    rfl
  · intro a
    rw [gen_mul_gen, h.2 a, zpow_zero, Units.val_one, one_smul]

/-- The once-punctured torus has its only vertex in the interior of the surface, which the
source excludes; its vertex matrix is zero, and the generators of its quantum torus commute. -/
theorem torus_gen_mul_gen (r : Rˣ) (a b : Fin 3) :
    MullerTorus.gen (R := R) r torus a * MullerTorus.gen r torus b =
      MullerTorus.gen r torus b * MullerTorus.gen r torus a := by
  have h1 : torus.vertexMatrix = 0 := VertexMatrixSanity.vertexMatrix_torus.1
  rw [gen_mul_gen, h1, Matrix.zero_apply, zpow_zero, Units.val_one, one_smul]

end

/-! ### The ground ring of the source and fractions -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R]

/-- Over the ground ring of the source, the Laurent polynomials over `ℤ` in a variable `t` that
stands for `q ^ (1 / 8)`, with the unit `r = t`, the generators satisfy
`X a * X b = t ^ (8 * P a b) • (X b * X a)`, that is `X a * X b = q ^ P a b • (X b * X a)`. -/
theorem laurent_gen_mul_gen (T : IdealTriangulation S F E) (r : (LaurentPolynomial ℤ)ˣ)
    (hr : (r : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (a b : E) :
    MullerTorus.gen r T a * MullerTorus.gen r T b =
      (LaurentPolynomial.T (8 * T.vertexMatrix a b) : LaurentPolynomial ℤ) •
        (MullerTorus.gen r T b * MullerTorus.gen r T a) := by
  have h : ∀ n : ℤ, ((r ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T n := by
    have hinv : ((r⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T (-1) := by
      rw [Units.inv_eq_of_mul_eq_one_right]
      rw [hr, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    intro n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hr, ← LaurentPolynomial.T_add]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  rw [gen_mul_gen, ← zpow_natCast, ← zpow_mul, h]
  rfl

omit [DecidableEq E] in
/-- Over a domain the Muller algebra is a domain: a product is zero only when a factor is. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero [IsDomain R] (T : IdealTriangulation S F E) (r : Rˣ)
    (x y : T.MullerTorus R r) (h : x * y = 0) : x = 0 ∨ y = 0 :=
  mul_eq_zero (M₀ := Skein.QuantumTorus R (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix)).mp h

omit [DecidableEq E] in
/-- Over a domain the Muller algebra is a two-sided Ore domain, and its skew field of fractions
`X̃(Δ)` is the skew field of fractions of the quantum torus, a division algebra: the Muller
algebra embeds in it, and every element of it is a left fraction `Q⁻¹ * P` and a right fraction
`P * Q⁻¹` of elements `P`, `Q ≠ 0` of the Muller algebra. -/
theorem exists_algHom_skewField [IsDomain R] (T : IdealTriangulation S F E) (r : Rˣ) :
    ∃ φ : T.MullerTorus R r →ₐ[R]
        Skein.QuantumTorus.FractionField R (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix),
      Function.Injective φ ∧ (∀ x, ∃ P Q, Q ≠ 0 ∧ x = (φ Q)⁻¹ * φ P) ∧
        ∀ x, ∃ P Q, Q ≠ 0 ∧ x = φ P * (φ Q)⁻¹ :=
  ⟨toFractionField (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix), toFractionField_injective,
    FractionField.exists_eq_inv_mul, FractionField.exists_eq_mul_inv⟩

end

end MullerTorusSanity

end Surface
