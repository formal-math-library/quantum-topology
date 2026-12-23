/-
Tests for the twisted simplicial chain complex and the torsion of a triangulated space.
-/
import Canon.Triangulation.Torsion
import Canon.Gauge.AdjointNonCartan
import Canon.Alexander.NormalizedPolynomial
import Canon.Alexander.FoxCalculus
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.TwistedConj
import Canon.Lemmas.Triangulation.TwistedOrder
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Triangulation.HollowTriangleDiagonal
import Canon.Lemmas.Triangulation.HollowTriangleRank
import Canon.Lemmas.Triangulation.TwistedDiagonal
import Canon.Lemmas.Triangulation.TwistedTorsionCovering
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Lemmas.Triangulation.TwistedSingular
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Gauge.AdjointNonCartan
import Canon.Lemmas.Alexander.AdjointTorsion
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Alexander.SimplicialTorsion
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.ExteriorTriangulation
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for `TriangulationB.twistedChainComplex` and `TriangulationB.IsSimplicialTorsion`

The twisted chain complex: its differential is multiplication by the twisted boundary matrix (on
every simplex the first-edge loop acts on the first face, the other faces get alternating signs) and
its chain space of degree `n` has dimension `k` times the number of `n`-simplices.  It sends a
lifted edge from `a` to `b` to the end `b` moved by the loop of the edge minus the start `a`, and
a lifted triangle `a < b < c` to `[b, c]` moved by the loop of the edge from `a` to `b`, minus
`[a, c]`, plus `[a, b]`: the Fox derivatives of the relator of the triangle.  With the
vertices added up, as for one vertex, a lifted edge gives `ρ g - 1`.  For the trivial character its homology is in every degree the singular
homology of the space with coefficients in the field.  For the
trivial representation of positive rank on a non-empty space it is not acyclic (the sum of the
coefficients of a `0`-chain is a linear form that vanishes on boundaries).  On the boundary of a
triangle, a circle, with the character that takes the value `t` on the loop running once
around, it is acyclic exactly when `t ≠ 1`.

The torsion: it vanishes exactly when the complex is not acyclic.  For a given triangulation,
another order of the basis changes it at most by the sign, and other lifts multiply it by the
determinant of `ρ g` for some loop class `g`.  Conversely, on a non-empty space the negative of
a torsion is a torsion (for a representation of positive rank), and so is its product with the
determinant of `ρ g` for every loop class `g`.  A scalar is a torsion exactly when it or its
negative is the torsion in a basis that lists the lifted simplices in some order and keeps the
`k` coefficient vectors of each simplex together; for even `k` that torsion does not depend on
the order of the simplices.  The circle with monodromy `t` has the torsions
`t ^ m * (1 - t)⁻¹`, `m` an integer, and their negatives, which is Turaev's normalisation and
the inverse of Milnor's; the trivial representation has no torsion but `0`, and `0` is a
torsion of the circle with trivial coefficients.  Conjugate representations have the same
torsions.

Higher rank, other fields, covering spaces: for a given triangulation the torsion is determined
up to the sign and the determinant of `ρ g` for a loop class `g`, so that the torsions computed
from the boundary of a triangle with monodromy `t` are exactly the scalars
`± t ^ m * (1 - t)⁻¹`.  For a diagonal representation of rank two the complex is the direct sum
of those of the two characters and the torsion is the product of theirs, up to the sign; the
circle on which the loop running once around acts by `diag(t, s)` has the torsion
`± ((1 - t) (1 - s))⁻¹`, and the circle on which it acts by an invertible matrix `U` of any
size has the torsion `± (det (1 - U))⁻¹`, the complex being acyclic exactly when
`det (1 - U) ≠ 0`.  A homomorphism of fields carries torsions to torsions.  For a character
through a commutative quotient `G` of the fundamental group the torsion is the torsion of the
chains of the covering space with group `G`, with the coefficients extended to the field, in
the bases of lifted simplices; so it is a Reidemeister torsion of the space as a CW complex
(`Topology.CWComplex.IsReidemeisterTorsion`).  A space with a torsion is path connected.

Knot exteriors: the exterior of a knot in the 3-sphere has a torsion for every representation;
for a character `g ↦ z ^ β(g)` onto a cyclic group every torsion of it is
`± z ^ m * Δ(z) / (z - 1)`, with `Δ` an Alexander polynomial of the knot (Milnor, Turaev), and
over the quotient field of `ℤ[t, t⁻¹]`, for the character `g ↦ t ^ β(g)`, every torsion is
`± t ^ m * Δ / (t - 1)`.  The exterior has meridians and an abelian holonomy with the value
`diag(e^{πia}, e^{-πia})` on them, and for the non-Cartan part of the adjoint representation
along it the inverse of every torsion is `± (2 sin(πa) / Δ(e^{2πia}))²`.
-/

namespace TriangulationTorsionSanity

open AbstractSimplicialComplex

universe u

/-! ### The twisted chain complex -/

/-- The twisted chain complex is the complex of the sequence of twisted boundary matrices. -/
theorem twistedChainComplex_eq_matrixComplex {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    T.twistedChainComplex ρ γ = Torsion.matrixComplex (fun n => T.twistedBoundary ρ γ n)
      (T.twistedBoundary_mul_twistedBoundary ρ γ) :=
  rfl

/-- Property. The differential of the twisted chain complex is multiplication by the twisted
boundary matrix. -/
theorem twistedChainComplex_d_apply {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (x : T.Simplex (n + 1) × Fin k → F) :
    ((T.twistedChainComplex ρ γ).d (n + 1) n).hom x = (T.twistedBoundary ρ γ n).mulVec x :=
  Torsion.matrixComplex_d_apply (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) n x

/-- Value. The chain space of degree `n` has dimension `k` times the number of `n`-simplices. -/
theorem finrank_twistedChainComplex_X {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Module.finrank F ((T.twistedChainComplex ρ γ).X n) = Fintype.card (T.Simplex n) * k := by
  change Module.finrank F (T.Simplex n × Fin k → F) = _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

/-- Value. The basis of lifted simplices: the vector listed at the place `e n (s, i)` is the
function that is `1` at the pair `(s, i)` of a simplex and a coefficient index, and `0` at the
other pairs. -/
theorem twistedBasis_apply {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (n : ℕ) (p : T.Simplex n × Fin k) :
    T.twistedBasis ρ γ e n (e n p) = (Pi.single p 1 : T.Simplex n × Fin k → F) := by
  change ((Pi.basisFun F (T.Simplex n × Fin k)).reindex (e n)) (e n p) = _
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Pi.basisFun_apply]

/-- Value. The differential of the lift of an edge from `a` to `b` with the coefficient vector
`e_j` (the column `(1 - h)` of the source, up to the sign): the image of the loop class of the
edge applied to `e_j` at the end `b`, and `-e_j` at the start `a`. -/
theorem twistedChainComplex_d_edge {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices} (hab : a < b)
    (p : T.Simplex 0 × Fin k) (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b}) :
    (p.1.1 = {b} → ((T.twistedChainComplex ρ γ).d 1 0).hom
        (Pi.single q 1 : T.Simplex 1 × Fin k → F) p =
          (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2) ∧
      (p.1.1 = {a} → ((T.twistedChainComplex ρ γ).d 1 0).hom
        (Pi.single q 1 : T.Simplex 1 × Fin k → F) p = if p.2 = q.2 then -1 else 0) := by
  have h := congrFun (twistedChainComplex_d_apply T ρ γ 0 (Pi.single q 1)) p
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact ⟨fun hp => h.trans (T.twistedBoundary_edge_target ρ γ hab p q hq hp),
    fun hp => h.trans (T.twistedBoundary_edge_source ρ γ hab p q hq hp)⟩

/-- Value. The differential in degree two: the lift of a triangle with the vertices `a < b < c`
and the coefficient vector `e_j` has the boundary `ρ(g) e_j` on `[b, c]`, `-e_j` on `[a, c]` and
`e_j` on `[a, b]`, with `g` the loop class of the edge from `a` to `b`. -/
theorem twistedChainComplex_d_triangle {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b c : Fin T.numVertices} (hab : a < b)
    (hbc : b < c) (p : T.Simplex 1 × Fin k) (q : T.Simplex 2 × Fin k)
    (hq : q.1.1 = {a, b, c}) :
    (p.1.1 = {b, c} → ((T.twistedChainComplex ρ γ).d 2 1).hom
        (Pi.single q 1 : T.Simplex 2 × Fin k → F) p =
          (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2) ∧
      (p.1.1 = {a, c} → ((T.twistedChainComplex ρ γ).d 2 1).hom
        (Pi.single q 1 : T.Simplex 2 × Fin k → F) p = if p.2 = q.2 then -1 else 0) ∧
      (p.1.1 = {a, b} → ((T.twistedChainComplex ρ γ).d 2 1).hom
        (Pi.single q 1 : T.Simplex 2 × Fin k → F) p = if p.2 = q.2 then 1 else 0) := by
  have h := congrFun (twistedChainComplex_d_apply T ρ γ 1 (Pi.single q 1)) p
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  obtain ⟨h₁, h₂, h₃⟩ := T.twistedBoundary_triangle ρ γ hab hbc p q hq
  exact ⟨fun hp => h.trans (h₁ hp), fun hp => h.trans (h₂ hp), fun hp => h.trans (h₃ hp)⟩

/-- Value. The differential in every degree, face by face: the lift of a simplex with the vertices
`v₀ < v₁ < ⋯` and the coefficient vector `e_j` has the boundary `ρ(g) e_j` on the face opposite
`v₀`, with `g` the loop class of the edge from `v₀` to `v₁`, and `(-1) ^ m e_j` on the face
opposite `v_m` for `m ≥ 1`. -/
theorem twistedChainComplex_d_face {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (i j : Fin k) :
    ((T.twistedChainComplex ρ γ).d (n + 1) n).hom
        (Pi.single (q, j) 1 : T.Simplex (n + 1) × Fin k → F) (q.face 0, i) =
        (ρ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) F) i j ∧
      ∀ m : Fin (n + 1), ((T.twistedChainComplex ρ γ).d (n + 1) n).hom
          (Pi.single (q, j) 1 : T.Simplex (n + 1) × Fin k → F) (q.face m.succ, i) =
        if i = j then (-1 : F) ^ ((m : ℕ) + 1) else 0 := by
  have h := fun p => congrFun (twistedChainComplex_d_apply T ρ γ n (Pi.single (q, j) 1)) p
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact ⟨(h _).trans (T.twistedBoundary_face_zero ρ γ q i j),
    fun m => (h _).trans (T.twistedBoundary_face_succ ρ γ q m i j)⟩

/-- Value. The matrix `A₁ = (1 - h₁, …, 1 - hₙ)` of a structure with one `0`-cell: adding up the
vertices in the boundary of the lifted edge from `a` to `b`, which is what collapsing a spanning
tree to one vertex does, leaves `ρ g - 1`, with `g` the loop class of the edge. -/
theorem sum_twistedChainComplex_d_edge {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices} (hab : a < b)
    (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b}) (i : Fin k) :
    ∑ p : T.Simplex 0, ((T.twistedChainComplex ρ γ).d 1 0).hom
        (Pi.single q 1 : T.Simplex 1 × Fin k → F) (p, i) =
      ((ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) - 1) i q.2 := by
  classical
  let A : T.Simplex 0 := ⟨{a}, T.complex.singleton_mem a, Finset.card_singleton a⟩
  let B : T.Simplex 0 := ⟨{b}, T.complex.singleton_mem b, Finset.card_singleton b⟩
  have hAB : A ≠ B := fun h => hab.ne (Finset.singleton_injective (congrArg Subtype.val h))
  rw [Finset.sum_eq_add A B hAB ?_ (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
  · rw [(twistedChainComplex_d_edge T ρ γ hab (A, i) q hq).2 rfl,
      (twistedChainComplex_d_edge T ρ γ hab (B, i) q hq).1 rfl, Matrix.sub_apply,
      Matrix.one_apply]
    split_ifs <;> ring
  · rintro p - ⟨hpA, hpB⟩
    refine (congrFun (twistedChainComplex_d_apply T ρ γ 0 (Pi.single q 1)) (p, i)).trans ?_
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    refine T.twistedBoundary_apply_of_not_subset ρ γ 0 _ _ fun h => ?_
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 p.2.2
    have hcq : c ∈ q.1.1 := h (by rw [hc]; exact Finset.mem_singleton_self c)
    rw [hq, Finset.mem_insert, Finset.mem_singleton] at hcq
    rcases hcq with rfl | rfl
    · exact hpA (Subtype.ext hc)
    · exact hpB (Subtype.ext hc)

/-- Value. The one-vertex circle, with matrix `A₁ = (1 - U)`: on the boundary of a triangle whose
loop acts by `U`, with the lifts along the tree at the vertex `0`, the edge outside the tree
adds up to `U - 1` and an edge of the tree to `0`. -/
theorem sum_twistedChainComplex_d_hollowTriangle {F : Type u} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) (i j : Fin k) :
    let d := ((hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleZPowersRep U)
      hollowTriangleSection).d 1 0).hom
    let u : Fin 3 → hollowTriangle.toTriangulationB.Simplex 1 × Fin k → F := fun m =>
      Pi.single (hollowTriangleEdgeSimplex m, j) 1
    (∑ v, d (u 0) (hollowTriangleVertexSimplex v, i)) =
        ((U : Matrix (Fin k) (Fin k) F) - 1) i j ∧
      (∑ v, d (u 1) (hollowTriangleVertexSimplex v, i)) = 0 ∧
      (∑ v, d (u 2) (hollowTriangleVertexSimplex v, i)) = 0 := by
  intro d u
  have key : ∀ (m a b : Fin 3), a < b → (hollowTriangleEdgeSimplex m).1 = {a, b} →
      (∑ v, d (u m) (hollowTriangleVertexSimplex v, i)) =
        ((hollowTriangleZPowersRep U (hollowTriangleEdgeClass a b) :
          Matrix (Fin k) (Fin k) F) - 1) i j := by
    intro m a b hab hm
    let := TriangulationB.Simplex.instFintype hollowTriangle.toTriangulationB 0
    rw [← TriangulationB.edgeLoop_hollowTriangle]
    exact (Fintype.sum_bijective _ hollowTriangleVertexSimplex_bijective _ _ fun _ => rfl).trans
      (sum_twistedChainComplex_d_edge hollowTriangle.toTriangulationB _ _ hab
        (hollowTriangleEdgeSimplex m, j) hm i)
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 1 2 (by decide) (by decide),
      hollowTriangleZPowersRep_of_winding_one U _ hollowTriangleWinding_edgeClass_one_two]
  · rw [key 1 0 2 (by decide) (by decide), hollowTriangleEdgeClass_zero_left, map_one,
      Units.val_one, sub_self, Matrix.zero_apply]
  · rw [key 2 0 1 (by decide) (by decide), hollowTriangleEdgeClass_zero_left, map_one,
      Units.val_one, sub_self, Matrix.zero_apply]

/-- Value. The matrix `A₂` is given by Fox calculus.  A triangle `a < b < c` has the relator
`r = y₀ y₁ y₂⁻¹` in the edges `[a, b]`, `[b, c]`, `[a, c]`, read in path order; a loop class
acts in the opposite order, by `ρ` at the edge loop.  The relator acts trivially and the boundary
of the lifted triangle at the edge number `i` is the image of the Fox derivative `∂r/∂yᵢ`. -/
theorem twistedChainComplex_d_triangle_foxDerivative {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b c : Fin T.numVertices} (hab : a < b)
    (hbc : b < c) (q : T.Simplex 2 × Fin k) (hq : q.1.1 = {a, b, c}) :
    let r : FreeGroup (Fin 3) := FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹
    let φ : FreeGroup (Fin 3) →* (Matrix.GeneralLinearGroup (Fin k) F)ᵐᵒᵖ := FreeGroup.lift
      fun i => MulOpposite.op (ρ (![T.edgeLoop γ a b, T.edgeLoop γ b c, T.edgeLoop γ a c] i))
    φ r = 1 ∧ ∀ (i : Fin 3) (p : T.Simplex 1 × Fin k),
      p.1.1 = (![{a, b}, {b, c}, {a, c}] : Fin 3 → Finset (Fin T.numVertices)) i →
      ((T.twistedChainComplex ρ γ).d 2 1).hom (Pi.single q 1 : T.Simplex 2 × Fin k → F) p =
        ((FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ _ r)).coeff.sum fun w z =>
          z • ((φ w).unop : Matrix (Fin k) (Fin k) F)) p.2 q.2 := by
  intro r φ
  have hm : a ∈ q.1.1 ∧ b ∈ q.1.1 ∧ c ∈ q.1.1 := by rw [hq]; simp
  have hr : φ r = 1 := by
    apply MulOpposite.unop_injective
    simp only [r, φ, _root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of,
      MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, MulOpposite.unop_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← _root_.map_mul, T.edgeLoop_mul γ q.1.2.1 hm.1 hm.2.1 hm.2.2, inv_mul_cancel]
  refine ⟨hr, fun i p hp => ?_⟩
  obtain ⟨t₁, t₂, t₃⟩ := twistedChainComplex_d_triangle T ρ γ hab hbc p q hq
  have hfox : FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ _ r) =
      ![1, MonoidAlgebra.of ℤ _ (FreeGroup.of 0), -MonoidAlgebra.of ℤ _ r] i := by
    simp only [r, FreeGroup.foxDerivative_of_mul, FreeGroup.foxDerivative_of_inv,
      FreeGroup.foxDerivative_of_of]
    fin_cases i <;> simp [mul_assoc]
  rw [hfox]
  have hsingle : ∀ w : FreeGroup (Fin 3), ((MonoidAlgebra.of ℤ _ w).coeff.sum fun v z =>
      z • ((φ v).unop : Matrix (Fin k) (Fin k) F)) = ((φ w).unop : Matrix (Fin k) (Fin k) F) := by
    intro w
    simp [MonoidAlgebra.of_apply]
  fin_cases i
  · rw [(t₃ hp)]
    simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    rw [← _root_.map_one (MonoidAlgebra.of ℤ (FreeGroup (Fin 3))), hsingle, _root_.map_one,
      MulOpposite.unop_one, Units.val_one, Matrix.one_apply]
  · rw [(t₁ hp)]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hsingle]
    simp [φ]
  · rw [(t₂ hp)]
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hneg : ((-MonoidAlgebra.of ℤ (FreeGroup (Fin 3)) r).coeff.sum fun v z =>
        z • ((φ v).unop : Matrix (Fin k) (Fin k) F)) = -((φ r).unop : Matrix (Fin k) (Fin k) F) := by
      simp [MonoidAlgebra.of_apply, ← Finsupp.single_neg]
    rw [hneg, hr, MulOpposite.unop_one, Units.val_one, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- Property. For the trivial character the twisted chain complex computes, in every degree,
the singular homology of the triangulated space with coefficients in the field. -/
theorem nonempty_homology_twistedChainComplex_one_linearEquiv_singular {X : Type}
    [TopologicalSpace X] [T2Space X] (T : TriangulationB X) {x₀ : X} {F : Type} [Field F]
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Nonempty ((T.twistedChainComplex
        (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F) γ).homology n ≃ₗ[F]
      (AlgebraicTopology.singularChainComplexB F X).homology n) :=
  T.nonempty_homology_twistedChainComplex_one_iso γ n

/-- Non-example. For the trivial representation of positive rank on a non-empty space the
twisted chain complex is not acyclic: the sum of the first coefficients of a `0`-chain is a
non-zero linear form that vanishes on all boundaries. -/
theorem not_acyclic_twistedChainComplex_one {X : Type*} [TopologicalSpace X] [Nonempty X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ¬ (T.twistedChainComplex
      (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (k + 1)) F) γ).Acyclic := by
  rw [twistedChainComplex_eq_matrixComplex]
  refine Torsion.not_acyclic_matrixComplex_of_vecMul_eq_zero _ _
    (fun p : T.Simplex 0 × Fin (k + 1) => if p.2 = 0 then (1 : F) else 0) ?_ ?_
  · obtain ⟨v⟩ := T.nonempty_fin_numVertices
    intro h
    have h2 := congrFun h
      (⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩, (0 : Fin (k + 1)))
    simp at h2
  · funext ⟨q, j⟩
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    simp only [T.twistedBoundary_one γ 0, Pi.zero_apply]
    by_cases hj : (0 : Fin (k + 1)) = j
    · subst hj
      have hinner : ∀ p : T.Simplex 0, (∑ i : Fin (k + 1),
          (if i = 0 then (1 : F) else 0) * if i = 0 then
            ∑ m : Fin 2, (if q.1.erase (q.vertex m) = p.1 then (-1 : F) ^ (m : ℕ) else 0)
          else 0) =
          ∑ m : Fin 2, (if q.1.erase (q.vertex m) = p.1 then (-1 : F) ^ (m : ℕ) else 0) := by
        intro p
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          simp [hi]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun p _ => hinner p, Finset.sum_comm]
      have hface : ∀ m : Fin 2, (∑ p : T.Simplex 0,
          (if q.1.erase (q.vertex m) = p.1 then (-1 : F) ^ (m : ℕ) else 0)) =
          (-1 : F) ^ (m : ℕ) := by
        intro m
        rw [Finset.sum_eq_single (q.face m)]
        · exact if_pos rfl
        · intro p _ hp
          rw [if_neg]
          intro h
          exact hp (Subtype.ext h.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun m _ => hface m, Fin.sum_univ_two]
      simp
    · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        rw [if_neg hj, mul_zero]
      · rw [if_neg hi, zero_mul]

/-- Property. For a triangulation without simplices of dimension two or more, with as many
vertices as edges, the twisted chain complex is acyclic exactly when the twisted boundary matrix
from edges to vertices, a square matrix, has non-zero determinant. -/
theorem acyclic_twistedChainComplex_iff_det_ne_zero {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (hN : ∀ i, 2 ≤ i → N i = 0) (h01 : N 0 = N 1) :
    (T.twistedChainComplex ρ γ).Acyclic ↔
      ((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
        (fun j => (e 1).symm (Fin.cast h01 j))).det ≠ 0 :=
  Torsion.acyclic_matrixComplex_iff (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e hN h01

/-- Example. On the boundary of a triangle, with the character that takes the value `t` on the
loop running once around, the twisted chain complex is acyclic exactly when `t ≠ 1`. -/
theorem acyclic_twistedChainComplex_hollowTriangle_iff {F : Type u} [Field F] (t : Fˣ) :
    (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleRep 1 t)
      hollowTriangleSection).Acyclic ↔ t ≠ 1 := by
  have hdet : ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix (hollowTriangleOrder 0).symm
        (fun j => (hollowTriangleOrder 1).symm (Fin.cast rfl j))).det = 1 - (t : F) :=
    TriangulationB.det_twistedBoundary_hollowTriangle t
  rw [acyclic_twistedChainComplex_iff_det_ne_zero _ _ _ hollowTriangleOrder
      (fun i hi => match i, hi with
        | i + 2, _ => rfl) rfl,
    hdet, ne_eq, sub_eq_zero, ne_eq, eq_comm, Units.val_eq_one]

/-! ### The torsion -/

/-- Property. The torsion computed from a triangulation, lifts and an order of the basis
vanishes exactly when the twisted chain complex is not acyclic. -/
theorem twistedTorsion_eq_zero_iff {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) :
    T.twistedTorsion ρ γ e = 0 ↔ ¬ (T.twistedChainComplex ρ γ).Acyclic :=
  Torsion.acyclicTorsion_eq_zero_iff (T.twistedBasis ρ γ e) T.numVertices
    (T.eq_zero_of_numVertices_lt e)

/-- Value. For a triangulation without simplices of dimension two or more, with as many vertices
as edges, the torsion is the inverse of the determinant of the twisted boundary matrix from
edges to vertices, with rows and columns in the order of the basis. -/
theorem twistedTorsion_eq_inv_det {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (hN : ∀ i, 2 ≤ i → N i = 0) (h01 : N 0 = N 1) :
    T.twistedTorsion ρ γ e =
      ((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
        (fun j => (e 1).symm (Fin.cast h01 j))).det⁻¹ :=
  Torsion.acyclicTorsion_matrixComplex (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e hN h01

/-- Property. For a given triangulation and given lifts, another order of the basis of lifted
simplices changes the torsion of the twisted chain complex at most by the sign. -/
theorem acyclicTorsion_twistedChainComplex_order {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N N' : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (e' : ∀ n, T.Simplex n × Fin k ≃ Fin (N' n)) :
    Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e') =
        Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) ∨
      Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e') =
        -Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) :=
  Torsion.acyclicTorsion_matrixComplex_reorder (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e e' T.numVertices (T.eq_zero_of_numVertices_lt e)

/-- Property. For a given triangulation and a given order of the basis, other lifts of the
simplices multiply the torsion of the twisted chain complex by the determinant of `ρ g`, for
some loop class `g`. -/
theorem acyclicTorsion_twistedChainComplex_lifts {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) :
    ∃ g : FundamentalGroup X x₀,
      Torsion.acyclicTorsion (T.twistedChainComplex ρ γ') (T.twistedBasis ρ γ' e) =
        (ρ g : Matrix (Fin k) (Fin k) F).det *
          Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) := by
  obtain ⟨g, hg⟩ := T.exists_det_eq_prod_det_liftChangeMatrix ρ γ γ' T.numVertices
  refine ⟨g, ?_⟩
  rw [hg]
  exact Torsion.acyclicTorsion_matrixComplex_conj (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) (fun n => T.twistedBoundary ρ γ' n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ') (fun n => T.liftChangeMatrix ρ γ γ' n)
    (fun n => T.isUnit_det_liftChangeMatrix ρ γ γ' n)
    (fun n => T.liftChangeMatrix_mul_twistedBoundary ρ γ γ' n) e T.numVertices
    (T.eq_zero_of_numVertices_lt e)

/-- Value. The torsion of the boundary of a triangle, a circle, for the character that takes the
value `t` on the loop running once around, the lifts along the two edges at the vertex `0` and
the order of the enumeration: it is `(1 - t)⁻¹`, and `0` for `t = 1`. -/
theorem twistedTorsion_hollowTriangle {F : Type u} [Field F] (t : Fˣ) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleRep 1 t) hollowTriangleSection
      hollowTriangleOrder = (1 - (t : F))⁻¹ := by
  have hdet : ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix (hollowTriangleOrder 0).symm
        (fun j => (hollowTriangleOrder 1).symm (Fin.cast rfl j))).det = 1 - (t : F) :=
    TriangulationB.det_twistedBoundary_hollowTriangle t
  rw [twistedTorsion_eq_inv_det _ _ _ hollowTriangleOrder
      (fun i hi => match i, hi with
        | i + 2, _ => rfl) rfl,
    hdet]

/-- Value. The torsion of the twisted chain complex of the boundary of a triangle, for the
character that takes the value `t` on the loop running once around, in the basis of the lifts
along the two edges at the vertex `0`, in the order of the enumeration: it is `(1 - t)⁻¹`.  The
loop acts on the coefficients by `t`; if it acted by `t⁻¹` the value would be `(1 - t⁻¹)⁻¹`. -/
theorem acyclicTorsion_twistedChainComplex_hollowTriangle {F : Type u} [Field F] (t : Fˣ) :
    Torsion.acyclicTorsion
        (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleRep 1 t)
          hollowTriangleSection)
        (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleRep 1 t)
          hollowTriangleSection hollowTriangleOrder) = (1 - (t : F))⁻¹ :=
  twistedTorsion_hollowTriangle t

/-- Example. The scalar `(1 - t)⁻¹` is a torsion of the circle with monodromy `t`. -/
theorem isSimplicialTorsion_hollowTriangle {F : Type u} [Field F] (t : Fˣ) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleRep 1 t)
      ((1 - (t : F))⁻¹) :=
  ⟨hollowTriangle.toTriangulationB, hollowTriangleSection, hollowTriangleRank, hollowTriangleOrder,
    twistedTorsion_hollowTriangle t⟩

/-- Value. The torsion computed from the boundary of a triangle, the lifts along the two edges
at the vertex `0` and the order of the enumeration is a torsion of the circle with monodromy
`t`, and its value is `(1 - t)⁻¹`, the inverse of `1 - t` and not `1 - t` itself. -/
theorem isSimplicialTorsion_twistedTorsion_hollowTriangle {F : Type u} [Field F] (t : Fˣ) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleRep 1 t)
        (hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleRep 1 t)
          hollowTriangleSection hollowTriangleOrder) ∧
      hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleRep 1 t)
        hollowTriangleSection hollowTriangleOrder = (1 - (t : F))⁻¹ :=
  ⟨⟨_, _, _, _, rfl⟩, twistedTorsion_hollowTriangle t⟩

/-- Property. On a non-empty space, for a representation of positive rank, the negative of a
torsion is a torsion: when the twisted chain complex is acyclic there are two vertices, and
exchanging them in the order of the basis changes the sign. -/
theorem isSimplicialTorsion_neg {X : Type*} [TopologicalSpace X] [Nonempty X] {x₀ : X}
    {F : Type u} [Field F] {k : ℕ}
    {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (k + 1)) F} {τ : F}
    (h : TriangulationB.IsSimplicialTorsion x₀ ρ τ) :
    TriangulationB.IsSimplicialTorsion x₀ ρ (-τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  by_cases hC : (T.twistedChainComplex ρ γ).Acyclic
  · obtain ⟨v⟩ := T.nonempty_fin_numVertices
    let p₀ : T.Simplex 0 × Fin (k + 1) :=
      (⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩, 0)
    obtain ⟨y, hy⟩ := Torsion.exists_mulVec_eq_of_acyclic (fun n => T.twistedBoundary ρ γ n)
      (T.twistedBoundary_mul_twistedBoundary ρ γ) hC (Pi.single p₀ 1)
    have hq : Nonempty (T.Simplex 1) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : (T.twistedBoundary ρ γ 0).mulVec y = 0 := by
        funext p
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun q _ => (hempty.false q.1).elim
      rw [h0] at hy
      have h1 := congrFun hy p₀
      rw [Pi.zero_apply, Pi.single_eq_same] at h1
      exact zero_ne_one h1
    obtain ⟨q⟩ := hq
    obtain ⟨a, b, hab, hq2⟩ := Finset.card_eq_two.1 q.2.2
    have hne : ((⟨{a}, T.complex.singleton_mem a, Finset.card_singleton a⟩ : T.Simplex 0),
        (0 : Fin (k + 1))) ≠ (⟨{b}, T.complex.singleton_mem b, Finset.card_singleton b⟩, 0) := by
      intro h
      exact hab (Finset.singleton_injective (congrArg (fun p => p.1.1) h))
    exact ⟨T, γ, N, _, Torsion.acyclicTorsion_matrixComplex_swap
      (fun n => T.twistedBoundary ρ γ n) (T.twistedBoundary_mul_twistedBoundary ρ γ) e _ _ hne
      T.numVertices (T.eq_zero_of_numVertices_lt e)⟩
  · refine ⟨T, γ, N, e, ?_⟩
    rw [(twistedTorsion_eq_zero_iff T ρ γ e).2 hC, neg_zero]

/-- Property. On a non-empty space, for a representation of positive rank, a scalar is a
torsion exactly when it or its negative is the torsion in a basis that lists the lifted simplices
in some order, each with the standard basis of the coefficients, its `k` vectors kept together
(the twisted boundary matrices are then block matrices with blocks of size `k`), for some
triangulation and lifts. -/
theorem isSimplicialTorsion_iff_exists_simplexOrder {X : Type*} [TopologicalSpace X]
    [Nonempty X] {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (k + 1)) F} {τ : F} :
    TriangulationB.IsSimplicialTorsion x₀ ρ τ ↔
      ∃ (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (M : ℕ → ℕ)
        (o : ∀ n, T.Simplex n ≃ Fin (M n)),
        T.twistedTorsion ρ γ
            (fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin (k + 1)))).trans
              finProdFinEquiv) = τ ∨
          T.twistedTorsion ρ γ
            (fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin (k + 1)))).trans
              finProdFinEquiv) = -τ := by
  constructor
  · rintro ⟨T, γ, N, e, rfl⟩
    refine ⟨T, γ, _, fun n => Fintype.equivFin (T.Simplex n), ?_⟩
    rcases acyclicTorsion_twistedChainComplex_order T ρ γ e
        (fun n => (Equiv.prodCongr (Fintype.equivFin (T.Simplex n))
          (Equiv.refl (Fin (k + 1)))).trans finProdFinEquiv) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨T, γ, M, o, h | h⟩
    · exact ⟨T, γ, _, _, h⟩
    · have h1 : TriangulationB.IsSimplicialTorsion x₀ ρ (-τ) := ⟨T, γ, _, _, h⟩
      simpa using isSimplicialTorsion_neg h1

/-- Property. For a representation of even rank, the torsion of the twisted chain complex in a
basis that keeps the vectors of each lifted simplex together does not depend on the order of the
simplices: there the sign of the torsion is determined by the triangulation and the lifts. -/
theorem acyclicTorsion_twistedChainComplex_simplexOrder_of_even {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ} (hk : Even k)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {M : ℕ → ℕ}
    (o o' : ∀ n, T.Simplex n ≃ Fin (M n)) :
    Torsion.acyclicTorsion (T.twistedChainComplex ρ γ)
        (T.twistedBasis ρ γ
          fun n => (Equiv.prodCongr (o' n) (Equiv.refl (Fin k))).trans finProdFinEquiv) =
      Torsion.acyclicTorsion (T.twistedChainComplex ρ γ)
        (T.twistedBasis ρ γ
          fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin k))).trans finProdFinEquiv) :=
  T.twistedTorsion_simplexOrder_of_even ρ γ hk o o'

/-- Property. On a non-empty space, the product of a torsion with the determinant of `ρ g`, for
any loop class `g`, is a torsion: move the lift over the greatest vertex by `g`. -/
theorem isSimplicialTorsion_det_mul {X : Type*} [TopologicalSpace X] [Nonempty X] {x₀ : X}
    {F : Type u} [Field F] {k : ℕ}
    {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F} {τ : F}
    (h : TriangulationB.IsSimplicialTorsion x₀ ρ τ) (g : FundamentalGroup X x₀) :
    TriangulationB.IsSimplicialTorsion x₀ ρ ((ρ g : Matrix (Fin k) (Fin k) F).det * τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  have := T.nonempty_fin_numVertices
  obtain ⟨v, hv⟩ := Finite.exists_max (id : Fin T.numVertices → Fin T.numVertices)
  refine ⟨T, TriangulationB.moveLift γ (T.vertex v) g, N, e, ?_⟩
  rw [← T.prod_det_liftChangeMatrix_moveLift ρ γ v hv g T.numVertices]
  exact Torsion.acyclicTorsion_matrixComplex_conj (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ)
    (fun n => T.twistedBoundary ρ (TriangulationB.moveLift γ (T.vertex v) g) n)
    (T.twistedBoundary_mul_twistedBoundary ρ (TriangulationB.moveLift γ (T.vertex v) g))
    (fun n => T.liftChangeMatrix ρ γ (TriangulationB.moveLift γ (T.vertex v) g) n)
    (fun n => T.isUnit_det_liftChangeMatrix ρ γ (TriangulationB.moveLift γ (T.vertex v) g) n)
    (fun n => T.liftChangeMatrix_mul_twistedBoundary ρ γ
      (TriangulationB.moveLift γ (T.vertex v) g) n) e T.numVertices
    (T.eq_zero_of_numVertices_lt e)

/-- Property. Conjugate representations have the same torsions: if `ρ' g = P * ρ g * P⁻¹` for
every loop class `g`, the torsions of `ρ'` are those of `ρ`.  For the same triangulation, lifts
and order of the basis the two twisted chain complexes are isomorphic by `P` on the coefficients
of every simplex, and the determinants of these isomorphisms cancel in the torsion because the
Euler characteristic of an acyclic complex vanishes. -/
theorem isSimplicialTorsion_conj_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Field F] {k : ℕ}
    (ρ ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (P : Matrix.GeneralLinearGroup (Fin k) F) (h : ∀ g, ρ' g = P * ρ g * P⁻¹) (τ : F) :
    TriangulationB.IsSimplicialTorsion x₀ ρ' τ ↔ TriangulationB.IsSimplicialTorsion x₀ ρ τ := by
  constructor
  · rintro ⟨T, γ, N, e, rfl⟩
    exact ⟨T, γ, N, e, (T.twistedTorsion_conj P ρ ρ' γ h e).symm⟩
  · rintro ⟨T, γ, N, e, rfl⟩
    exact ⟨T, γ, N, e, T.twistedTorsion_conj P ρ ρ' γ h e⟩

/-- Example. The scalar `(t - 1)⁻¹` is also a torsion of the circle with monodromy `t`. -/
theorem isSimplicialTorsion_hollowTriangle_neg {F : Type u} [Field F] (t : Fˣ) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleRep 1 t)
      (((t : F) - 1)⁻¹) := by
  have : Nonempty hollowTriangle.stdRealization := ⟨hollowTriangle.vertex 0⟩
  have h := isSimplicialTorsion_neg (isSimplicialTorsion_hollowTriangle t)
  rwa [← inv_neg, neg_sub] at h

/-- Values. For every integer `m`, the scalar `t ^ m * (1 - t)⁻¹` is a torsion of the circle with
monodromy `t`: the lift over a vertex is moved by the loop of winding number `m`. -/
theorem isSimplicialTorsion_hollowTriangle_zpow {F : Type u} [Field F] (t : Fˣ) (m : ℤ) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleRep 1 t)
      ((t : F) ^ m * (1 - (t : F))⁻¹) := by
  have : Nonempty hollowTriangle.stdRealization := ⟨hollowTriangle.vertex 0⟩
  have h := isSimplicialTorsion_det_mul (isSimplicialTorsion_hollowTriangle t)
    (hollowTriangleEdgeClass 1 2 ^ m)
  have hdet : (hollowTriangleRep 1 t (hollowTriangleEdgeClass 1 2 ^ m) :
      Matrix (Fin 1) (Fin 1) F).det = (t : F) ^ m := by
    rw [Matrix.det_fin_one, hollowTriangleRep_apply, if_pos rfl, map_zpow,
      hollowTriangleWinding_edgeClass_one_two]
    simp
  rwa [hdet] at h

/-- Non-example. The trivial representation of positive rank on a non-empty space has no torsion
but `0`: its twisted chain complexes are not acyclic. -/
theorem eq_zero_of_isSimplicialTorsion_one {X : Type*} [TopologicalSpace X] [Nonempty X]
    {x₀ : X} {F : Type u} [Field F] {k : ℕ} {τ : F}
    (h : TriangulationB.IsSimplicialTorsion x₀
      (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (k + 1)) F) τ) : τ = 0 := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  exact (twistedTorsion_eq_zero_iff T 1 γ e).2 (not_acyclic_twistedChainComplex_one T γ)

/-- Value. The scalar `0` is a torsion of the circle with trivial coefficients: the complex of
the boundary of a triangle with the trivial character is not acyclic. -/
theorem isSimplicialTorsion_hollowTriangle_one_zero {F : Type u} [Field F] :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0)
      (hollowTriangleRep 1 (1 : Fˣ)) (0 : F) := by
  have h := isSimplicialTorsion_hollowTriangle (1 : Fˣ)
  rwa [Units.val_one, sub_self, inv_zero] at h

/-- Non-example. The scalar `1` is not a torsion of the circle with trivial coefficients. -/
theorem not_isSimplicialTorsion_one_one :
    ¬ TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0)
      (1 : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
        Matrix.GeneralLinearGroup (Fin 1) ℚ) 1 := by
  have : Nonempty hollowTriangle.stdRealization := ⟨hollowTriangle.vertex 0⟩
  intro h
  exact one_ne_zero (eq_zero_of_isSimplicialTorsion_one h)

/-! ### Higher rank, change of fields, covering spaces -/

/-- Property. For a given triangulation the torsion of the twisted chain complex in the basis of
lifted simplices is determined up to the sign and the determinant of `ρ g` for a loop class `g`,
whatever the lifts and the order of the basis. -/
theorem acyclicTorsion_twistedChainComplex_lifts_order {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) {N N' : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (e' : ∀ n, T.Simplex n × Fin k ≃ Fin (N' n)) :
    ∃ g : FundamentalGroup X x₀,
      Torsion.acyclicTorsion (T.twistedChainComplex ρ γ') (T.twistedBasis ρ γ' e') =
          (ρ g : Matrix (Fin k) (Fin k) F).det *
            Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) ∨
        Torsion.acyclicTorsion (T.twistedChainComplex ρ γ') (T.twistedBasis ρ γ' e') =
          -((ρ g : Matrix (Fin k) (Fin k) F).det *
            Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e)) := by
  obtain ⟨g, hg⟩ := acyclicTorsion_twistedChainComplex_lifts T ρ γ γ' e
  refine ⟨g, ?_⟩
  rcases acyclicTorsion_twistedChainComplex_order T ρ γ' e e' with h | h
  · exact Or.inl (h.trans hg)
  · exact Or.inr (h.trans (congrArg Neg.neg hg))

/-- Values. Every torsion computed from the boundary of a triangle, for the character that takes
the value `t` on the loop running once around, whatever the lifts and the order of the basis, is
`± t ^ m * (1 - t)⁻¹` for an integer `m`. -/
theorem acyclicTorsion_twistedChainComplex_hollowTriangle_eq {F : Type u} [Field F] (t : Fˣ)
    (γ : ∀ x, Path.Homotopic.Quotient (hollowTriangle.vertex 0) x) {N : ℕ → ℕ}
    (e : ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin 1 ≃ Fin (N n)) :
    ∃ m : ℤ,
      Torsion.acyclicTorsion
          (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleRep 1 t) γ)
          (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleRep 1 t) γ e) =
          (t : F) ^ m * (1 - (t : F))⁻¹ ∨
        Torsion.acyclicTorsion
          (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleRep 1 t) γ)
          (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleRep 1 t) γ e) =
          -((t : F) ^ m * (1 - (t : F))⁻¹) := by
  obtain ⟨g, hg⟩ := acyclicTorsion_twistedChainComplex_lifts_order
    hollowTriangle.toTriangulationB (hollowTriangleRep 1 t) hollowTriangleSection γ
    hollowTriangleOrder e
  have hdet : (hollowTriangleRep 1 t g : Matrix (Fin 1) (Fin 1) F).det =
      (t : F) ^ Multiplicative.toAdd (hollowTriangleWinding g) := by
    rw [Matrix.det_fin_one, hollowTriangleRep_apply, if_pos rfl, Units.val_zpow_eq_zpow_val]
  rw [hdet, acyclicTorsion_twistedChainComplex_hollowTriangle t] at hg
  exact ⟨_, hg⟩

/-- Property. A representation of rank two by diagonal matrices, with the characters `ρ₀` and
`ρ₁` on the diagonal: the twisted chain complex is the direct sum of those of `ρ₀` and `ρ₁`.  It
is acyclic exactly when both are, and its torsion, for any order of the basis, is the product of
the torsions of `ρ₀` and `ρ₁`, for any orders, up to the sign. -/
theorem twistedTorsion_of_diagonal {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type} [Field F]
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ₀ ρ₁ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![(ρ₀ g : Matrix (Fin 1) (Fin 1) F) 0 0,
        (ρ₁ g : Matrix (Fin 1) (Fin 1) F) 0 0])
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ((T.twistedChainComplex ρ γ).Acyclic ↔
        (T.twistedChainComplex ρ₀ γ).Acyclic ∧ (T.twistedChainComplex ρ₁ γ).Acyclic) ∧
      ∀ {N N₀ N₁ : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 2 ≃ Fin (N n))
        (e₀ : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N₀ n)) (e₁ : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N₁ n)),
        T.twistedTorsion ρ γ e = T.twistedTorsion ρ₀ γ e₀ * T.twistedTorsion ρ₁ γ e₁ ∨
          T.twistedTorsion ρ γ e = -(T.twistedTorsion ρ₀ γ e₀ * T.twistedTorsion ρ₁ γ e₁) :=
  T.twistedTorsion_of_diagonal ρ ρ₀ ρ₁ hρ γ

/-- Value. The circle with coefficients of rank two on which the loop running once around acts
by `diag(t, s)`: for the boundary of a triangle, the lifts along the two edges at the vertex `0`
and any order of the basis, the torsion of the twisted chain complex is
`± ((1 - t) (1 - s))⁻¹`, the product of the torsions `(1 - t)⁻¹` and `(1 - s)⁻¹` of the two
characters up to the sign.  For `s = t⁻¹` its inverse is `± (2 - t - t⁻¹)`. -/
theorem acyclicTorsion_twistedChainComplex_hollowTriangle_diagonal {F : Type} [Field F]
    (t s : Fˣ) {N : ℕ → ℕ}
    (e : ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin 2 ≃ Fin (N n)) :
    Torsion.acyclicTorsion
        (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleDiagRep t s)
          hollowTriangleSection)
        (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleDiagRep t s)
          hollowTriangleSection e) = ((1 - (t : F)) * (1 - (s : F)))⁻¹ ∨
      Torsion.acyclicTorsion
        (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleDiagRep t s)
          hollowTriangleSection)
        (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleDiagRep t s)
          hollowTriangleSection e) = -((1 - (t : F)) * (1 - (s : F)))⁻¹ :=
  TriangulationB.twistedTorsion_hollowTriangle_diagonal t s e

/-- Example. The scalar `((1 - t) (1 - s))⁻¹` is a torsion of the circle on which the loop
running once around acts by `diag(t, s)`. -/
theorem isSimplicialTorsion_hollowTriangle_diagonal {F : Type} [Field F] (t s : Fˣ) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleDiagRep t s)
      (((1 - (t : F)) * (1 - (s : F)))⁻¹) := by
  have : Nonempty hollowTriangle.stdRealization := ⟨hollowTriangle.vertex 0⟩
  rcases TriangulationB.twistedTorsion_hollowTriangle_diagonal t s (hollowTriangleOrderOf 2)
    with h | h
  · exact ⟨_, _, _, _, h⟩
  · have h1 : TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0)
        (hollowTriangleDiagRep t s) (-((1 - (t : F)) * (1 - (s : F)))⁻¹) := ⟨_, _, _, _, h⟩
    have h2 := isSimplicialTorsion_neg (k := 1) h1
    rwa [neg_neg] at h2

/-- Value. The circle with coefficients of any rank `k` on which the loop running once around
acts by the invertible matrix `U`: for the boundary of a triangle, the lifts along the two edges
at the vertex `0` and any order of the basis, the torsion of the twisted chain complex is
`± (det (1 - U))⁻¹`. -/
theorem acyclicTorsion_twistedChainComplex_hollowTriangle_zpowers {F : Type u} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) {N : ℕ → ℕ}
    (e : ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin k ≃ Fin (N n)) :
    Torsion.acyclicTorsion
        (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleZPowersRep U)
          hollowTriangleSection)
        (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleZPowersRep U)
          hollowTriangleSection e) = (1 - (U : Matrix (Fin k) (Fin k) F)).det⁻¹ ∨
      Torsion.acyclicTorsion
        (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleZPowersRep U)
          hollowTriangleSection)
        (hollowTriangle.toTriangulationB.twistedBasis (hollowTriangleZPowersRep U)
          hollowTriangleSection e) = -(1 - (U : Matrix (Fin k) (Fin k) F)).det⁻¹ :=
  TriangulationB.twistedTorsion_hollowTriangle_zpowers U e

/-- Value. The twisted chain complex of the circle on which the loop running once around acts by
the invertible matrix `U` is acyclic exactly when `det (1 - U) ≠ 0`, that is, when `1` is not an
eigenvalue of `U`. -/
theorem acyclic_twistedChainComplex_hollowTriangle_zpowers_iff {F : Type u} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) :
    (hollowTriangle.toTriangulationB.twistedChainComplex (hollowTriangleZPowersRep U)
      hollowTriangleSection).Acyclic ↔ (1 - (U : Matrix (Fin k) (Fin k) F)).det ≠ 0 := by
  have h0 := twistedTorsion_eq_zero_iff hollowTriangle.toTriangulationB
    (hollowTriangleZPowersRep U) hollowTriangleSection (hollowTriangleOrderOf k)
  rcases TriangulationB.twistedTorsion_hollowTriangle_zpowers U (hollowTriangleOrderOf k)
    with h | h
  · rw [h, inv_eq_zero] at h0
    rw [ne_eq, h0, not_not]
  · rw [h, neg_eq_zero, inv_eq_zero] at h0
    rw [ne_eq, h0, not_not]

/-- Example. The scalar `(det (1 - U))⁻¹` is a torsion of the circle on which the loop running
once around acts by the invertible matrix `U` of positive size. -/
theorem isSimplicialTorsion_hollowTriangle_zpowers {F : Type u} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin (k + 1)) F) :
    TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0) (hollowTriangleZPowersRep U)
      ((1 - (U : Matrix (Fin (k + 1)) (Fin (k + 1)) F)).det⁻¹) := by
  have : Nonempty hollowTriangle.stdRealization := ⟨hollowTriangle.vertex 0⟩
  rcases TriangulationB.twistedTorsion_hollowTriangle_zpowers U (hollowTriangleOrderOf (k + 1))
    with h | h
  · exact ⟨_, _, _, _, h⟩
  · have h1 : TriangulationB.IsSimplicialTorsion (hollowTriangle.vertex 0)
        (hollowTriangleZPowersRep U) (-(1 - (U : Matrix (Fin (k + 1)) (Fin (k + 1)) F)).det⁻¹) :=
      ⟨_, _, _, _, h⟩
    have h2 := isSimplicialTorsion_neg h1
    rwa [neg_neg] at h2

/-- Property. A homomorphism of fields `σ : F → F'` carries torsions to torsions: if
`ρ' g i j = σ (ρ g i j)` and the twisted chain complex of `ρ` is acyclic, so is that of `ρ'`,
and its torsion is the image under `σ` of the torsion of `ρ`, for the same lifts and the same
order of the basis. -/
theorem twistedTorsion_map {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    {F F' : Type} [Field F] [Field F'] (σ : F →+* F') {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F')
    (hρ : ∀ g i j, (ρ' g : Matrix (Fin k) (Fin k) F') i j =
      σ ((ρ g : Matrix (Fin k) (Fin k) F) i j))
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (hC : (T.twistedChainComplex ρ γ).Acyclic) :
    (T.twistedChainComplex ρ' γ).Acyclic ∧
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)),
        T.twistedTorsion ρ' γ e = σ (T.twistedTorsion ρ γ e) :=
  T.twistedTorsion_map σ ρ ρ' hρ γ hC

/-- Property. A homomorphism of fields `σ : F → F'` carries the non-zero torsions of `ρ` to
torsions of the representation `ρ'` with `ρ' g i j = σ (ρ g i j)`. -/
theorem isSimplicialTorsion_map {X : Type*} [TopologicalSpace X] {x₀ : X}
    {F F' : Type} [Field F] [Field F'] (σ : F →+* F') {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F')
    (hρ : ∀ g i j, (ρ' g : Matrix (Fin k) (Fin k) F') i j =
      σ ((ρ g : Matrix (Fin k) (Fin k) F) i j))
    {τ : F} (h : TriangulationB.IsSimplicialTorsion x₀ ρ τ) (hτ : τ ≠ 0) :
    TriangulationB.IsSimplicialTorsion x₀ ρ' (σ τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  have hC : (T.twistedChainComplex ρ γ).Acyclic := by
    by_contra hC
    exact hτ ((twistedTorsion_eq_zero_iff T ρ γ e).2 hC)
  exact ⟨T, γ, N, e, (T.twistedTorsion_map σ ρ ρ' hρ γ hC).2 e⟩

/-- Property. The torsion is that of the chains of a covering space with twisted coefficients,
in the bases of lifted simplices.  Let `β` be a homomorphism from the fundamental group of a
triangulated Hausdorff space `X` onto a commutative group `G`, `ψ` a ring homomorphism from
`ℤ[G]` to a field `F`, and `ρ` the representation of rank one with `ρ g = ψ (β g)`.  There are
a regular covering `p : E → X` with group `G` and path connected total space, a point `e₀` of
`E` over the base point such that the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, and a
lift `L n s` to `E` of every simplex `s`, such that for every order `e` of the simplices the
vectors `1 ⊗ [L n s]` form bases `d` of the complex `F ⊗_ψ C_*(E)` of cellular chains of `E`;
this complex is acyclic exactly when the twisted chain complex of `ρ` is, and its torsion in the
bases `d` is the torsion computed from the triangulation, the lifts `γ` and the order `e`. -/
theorem exists_covering_lift_acyclicTorsion_eq_twistedTorsion {X : Type} [TopologicalSpace X]
    [T2Space X] (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G] {F : Type} [Field F]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) F ((ExtendScalars.complex ψ
            (Topology.CWComplex.coveringCellularChainComplex hp)).X n),
          (∀ n (s : T.Simplex n), d n (e n (s, 0)) = ExtendScalars.mk ψ
            (Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (TriangulationB.ballLift (L n s)))) ∧
          ((ExtendScalars.complex ψ
              (Topology.CWComplex.coveringCellularChainComplex hp)).Acyclic ↔
            (T.twistedChainComplex ρ γ).Acyclic) ∧
          Torsion.acyclicTorsion (ExtendScalars.complex ψ
              (Topology.CWComplex.coveringCellularChainComplex hp)) d =
            T.twistedTorsion ρ γ e :=
  T.exists_covering_lift_acyclicTorsion_eq_twistedTorsion β hβ γ ψ ρ hρ

/-- Property. The torsions computed from a triangulation are Reidemeister torsions of the space
as a CW complex.  With `β`, `ψ` and `ρ` as above, for the CW structure of `X` given by the
triangulation there are a regular covering `p : E → X` with group `G` and path connected total
space, and a point `e₀` of `E` over the base point such that the lift from `e₀` of every loop
`ℓ` ends at `β ℓ • e₀`, such that the complex `F ⊗_ψ C_*(E)` of
`Topology.CWComplex.twistedCellularChainComplex` is acyclic exactly when the twisted chain
complex of `ρ` is, and the torsion computed from the triangulation, the lifts `γ` and any order
`e` is a Reidemeister torsion of `X` with respect to `ψ`
(`Topology.CWComplex.IsReidemeisterTorsion`): the torsion of `F ⊗_ψ C_*(E)` for a fundamental
family of cells of `E`. -/
theorem exists_covering_isReidemeisterTorsion_twistedTorsion {X : Type} [TopologicalSpace X]
    [T2Space X] (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G] {F : Type} [Field F]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀}),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      ((Topology.CWComplex.twistedCellularChainComplex hp ψ).Acyclic ↔
        (T.twistedChainComplex ρ γ).Acyclic) ∧
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)),
        Topology.CWComplex.IsReidemeisterTorsion hp ψ (T.twistedTorsion ρ γ e) :=
  T.exists_covering_isReidemeisterTorsion_twistedTorsion β hβ γ ψ ρ hρ

/-- Property. A space with a torsion is path connected: the lifts join the base point to every
point.  So a space that is not path connected has no torsion. -/
theorem pathConnectedSpace_of_isSimplicialTorsion {X : Type*} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Field F] {k : ℕ}
    {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F} {τ : F}
    (h : TriangulationB.IsSimplicialTorsion x₀ ρ τ) : PathConnectedSpace X := by
  obtain ⟨-, γ, -, -, -⟩ := h
  have hj : ∀ x, Joined x₀ x := fun x => ⟨(γ x).out⟩
  exact ⟨⟨x₀⟩, fun x y => (hj x).symm.trans (hj y)⟩

/-! ### Knot exteriors -/

section KnotExterior

open scoped Manifold LaurentPolynomial

/-- Example. Knot exteriors have torsions: for a tube `U` of a knot `K` in the 3-sphere, a base
point of the exterior of `U` and a representation of its fundamental group over a field, some
value is a torsion computed on a finite triangulation.  The exterior has a finite triangulation
and it is path connected, which gives the lifts. -/
theorem exists_isSimplicialTorsion_knot_exterior
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Knot.Tube K)
    (x₀ : ↥U.exterior) {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup ↥U.exterior x₀ →* Matrix.GeneralLinearGroup (Fin k) F) :
    ∃ τ, TriangulationB.IsSimplicialTorsion x₀ ρ τ := by
  obtain ⟨𝒯⟩ := U.nonempty_triangulation_exterior
  have := K.pathConnectedSpace_complement_knot
  have : PathConnectedSpace ↥U.exterior :=
    Function.Surjective.pathConnectedSpace
      (fun y => ⟨U.exteriorInclusion y, U.exteriorRetraction_exteriorInclusion y⟩)
      U.exteriorRetraction.continuous
  exact ⟨_, 𝒯, fun x => ⟦PathConnectedSpace.somePath x₀ x⟧,
    fun n => Fintype.card (𝒯.Simplex n × Fin k), fun n => Fintype.equivFin _, rfl⟩

/-- Value (Milnor, Turaev). Let `U` be a tube of a knot `K` in the 3-sphere, `β` a homomorphism
from the fundamental group of the exterior of `U` onto the infinite cyclic group, and `z ≠ 1` a
non-zero complex number.  For the representation of rank one `g ↦ z ^ β(g)` and an Alexander
polynomial `Δ` of `K` with `Δ(z) ≠ 0`, every torsion of the exterior computed on a finite
triangulation is `± z ^ m * Δ(z) / (z - 1)` for an integer `m`. -/
theorem isSimplicialTorsion_knot_exterior
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Knot.Tube K)
    {x₀ : ↥U.exterior} (β : FundamentalGroup ↥U.exterior x₀ →* Multiplicative ℤ)
    (hβ : Function.Surjective β) (z : ℂˣ) (hz : (z : ℂ) ≠ 1)
    (ρ : FundamentalGroup ↥U.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) ℂ)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (z : ℂ) ^ Multiplicative.toAdd (β g))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hΔz : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z Δ ≠ 0)
    {τ : ℂ} (hτ : TriangulationB.IsSimplicialTorsion x₀ ρ τ) :
    ∃ m : ℤ,
      τ = (z : ℂ) ^ m * LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z Δ / ((z : ℂ) - 1) ∨
      τ = -((z : ℂ) ^ m * LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z Δ / ((z : ℂ) - 1)) := by
  obtain ⟨𝒯, γ, M, e, rfl⟩ := hτ
  have hι : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (LaurentPolynomial.T 1 - 1) ≠ 0 := by
    rw [map_sub, LaurentPolynomial.eval₂_T, map_one, zpow_one]
    exact sub_ne_zero.2 hz
  have hρ' : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
        (LaurentPolynomial.T (Multiplicative.toAdd (β g))) := by
    intro g
    rw [hρ, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  obtain ⟨u, hu⟩ := (Alexander.twistedTorsion_exterior_eq K U 𝒯 γ β hβ
    (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z) hι ρ hρ' Δ hΔ hΔz).2 e
  obtain ⟨m, hm | hm⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · refine ⟨m, Or.inl ?_⟩
    rw [hu, hm, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, map_sub,
      LaurentPolynomial.eval₂_T, map_one, zpow_one]
  · refine ⟨m, Or.inr ?_⟩
    rw [hu, hm, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, map_sub,
      LaurentPolynomial.eval₂_T, map_one, zpow_one]
    ring

/-- Value over the coefficients of the source.  Let `U` be a tube of a knot `K` in the
3-sphere, so that the exterior of `U` is a 3-manifold whose boundary is a torus, and `β` a
homomorphism from the fundamental group of the exterior onto the infinite cyclic group, whose
group ring is `ℤ[t, t⁻¹]`.  Over the quotient field of `ℤ[t, t⁻¹]`, for the representation of
rank one `g ↦ t ^ β(g)` and an Alexander polynomial `Δ` of `K`, every torsion of the exterior
computed on a finite triangulation is `± t ^ m * Δ / (t - 1)` for an integer `m`; it is not
zero, so all the twisted chain complexes are acyclic. -/
theorem isSimplicialTorsion_knot_exterior_fractionRing
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Knot.Tube K)
    {x₀ : ↥U.exterior} (β : FundamentalGroup ↥U.exterior x₀ →* Multiplicative ℤ)
    (hβ : Function.Surjective β)
    (ρ : FundamentalGroup ↥U.exterior x₀ →*
      Matrix.GeneralLinearGroup (Fin 1) (FractionRing ℤ[T;T⁻¹]))
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (FractionRing ℤ[T;T⁻¹])) 0 0 =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (LaurentPolynomial.T (Multiplicative.toAdd (β g))))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    {τ : FractionRing ℤ[T;T⁻¹]} (hτ : TriangulationB.IsSimplicialTorsion x₀ ρ τ) :
    τ ≠ 0 ∧ ∃ m : ℤ,
      τ = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.T m * Δ) /
          algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.T 1 - 1) ∨
      τ = -(algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.T m * Δ) /
          algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.T 1 - 1)) := by
  obtain ⟨𝒯, γ, M, e, rfl⟩ := hτ
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  have hι : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.T 1 - 1) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    intro h
    have h1 : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 := by
      rw [LaurentPolynomial.T_zero]
      exact sub_eq_zero.1 h
    exact one_ne_zero (LaurentPolynomial.T_injective h1)
  have hΔι : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) Δ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact hΔ.ne_zero_of_knot
  obtain ⟨u, hu⟩ := (Alexander.twistedTorsion_exterior_eq K U 𝒯 γ β hβ
    (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) hι ρ hρ Δ hΔ hΔι).2 e
  refine ⟨?_, ?_⟩
  · rw [hu]
    exact div_ne_zero (mul_ne_zero (u.isUnit.map _).ne_zero hΔι) hι
  · obtain ⟨m, hm | hm⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
    · exact ⟨m, Or.inl (by rw [hu, hm, map_mul])⟩
    · exact ⟨m, Or.inr (by rw [hu, hm, map_mul, map_neg, neg_mul, neg_div])⟩

/-- Example. The data of the value of the source exist.  On the exterior of a tube of a knot in
the 3-sphere some elements of the fundamental group are sent to meridians of the knot, and there
is a holonomy of a flat `SU(2)`-connection with diagonal values that sends all of them to
`diag(e^{πia}, e^{-πia})`, where `a = N / k` is not an integer. -/
theorem exists_holonomy_meridian_exterior
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) (U : Knot.Tube K) (x₀ : ↥U.exterior) :
    (∃ g, K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g)) ∧
    ∃ σ : FundamentalGroup ↥U.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ g, (σ g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) ∧
      ∀ g, K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g) →
        (σ g : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
            Complex.exp (-(Real.pi * Complex.I * (N / k)))] := by
  obtain ⟨-, -, -, -, hg⟩ := Knot.Tube.exists_monoidHom_exterior_meridian K U x₀
  obtain ⟨σ, hd, hm, -, -⟩ :=
    Alexander.exists_diagonal_holonomy_inv_twistedTorsion K N k hk ha U x₀
  exact ⟨hg, σ, hd, hm⟩

/-- Value of the source. Let `U` be a tube of a knot `K` in the 3-sphere and `σ` the holonomy of
a flat `SU(2)`-connection on the exterior of `U`, with diagonal values, that sends the meridians
of `K` to `diag(e^{πia}, e^{-πia})`, where `a = N / k` is not an integer and `ζ = e^{2πia}`.  For
a normalised Alexander polynomial `Δ` of `K` with `Δ(ζ) ≠ 0`, every torsion `τ` of the exterior
with coefficients in the non-Cartan part of the adjoint representation, computed on a finite
triangulation, satisfies `τ⁻¹ = ± (2 sin(πa) / Δ(ζ))²`. -/
theorem inv_isSimplicialTorsion_adjointNonCartan_exterior
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) (U : Knot.Tube K) (x₀ : ↥U.exterior)
    (σ : FundamentalGroup ↥U.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hσ : ∀ g, (σ g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag)
    (hm : ∀ g, K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g) →
      (σ g : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
          Complex.exp (-(Real.pi * Complex.I * (N / k)))])
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (ζ : ℂˣ) (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (N / k)))
    (hΔ0 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ Δ ≠ 0)
    (τ : ℂ) (hτ : TriangulationB.IsSimplicialTorsion x₀ (Gauge.adjointNonCartan σ hσ) τ) :
    τ⁻¹ = (2 * Complex.sin (Real.pi * (N / k)) /
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ Δ) ^ 2 ∨
      τ⁻¹ = -(2 * Complex.sin (Real.pi * (N / k)) /
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ Δ) ^ 2 := by
  obtain rfl : ζ = Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
      (Complex.exp_ne_zero _) := Units.ext hζ
  obtain ⟨σ₀, -, -, hu, ht⟩ :=
    Alexander.exists_diagonal_holonomy_inv_twistedTorsion K N k hk ha U x₀
  obtain rfl : σ = σ₀ := hu σ hσ hm
  obtain ⟨𝒯, γ, M, e, rfl⟩ := hτ
  exact (ht (Gauge.adjointNonCartan σ hσ) (Gauge.adjointNonCartan_apply σ hσ) Δ hΔ.1 hΔ.2
    hΔ0).2 𝒯 γ e

end KnotExterior

end TriangulationTorsionSanity
