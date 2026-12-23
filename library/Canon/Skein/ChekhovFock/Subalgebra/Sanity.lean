/-
Tests for the Chekhov–Fock algebra of an ideal triangulation inside the algebra of its faces.
-/
import Canon.Skein.ChekhovFock.Subalgebra
import Canon.Lemmas.Skein.ChekhovFockSubalgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for `Surface.IdealTriangulation.chekhovFockSubalgebra`

Throughout `X (f, k)` is the generator of the side `k` of the face `f` in the algebra of the
faces cut apart, and `X i = T.splitGen q i` is the element of the edge `i`.

* The ambient algebra is the tensor product of the triangle algebras: the generators of one
  face, numbered clockwise, satisfy the relations of the triangle algebra of the source
  (`triangle_relations_clockwise`), those of different faces commute (`faces_commute`), and
  these relations present the algebra (`existsUnique_algHom_split_gen`).
* The element of an edge: `A * B` for an edge between two faces (`coe_splitGen_of_ne`),
  `q⁻¹ • (A * B) = q • (B * A)` for two sides of one face (`coe_splitGen_of_succ`), one of the
  two on a surface without boundary (`coe_splitGen_of_not_isBoundaryEdge`), and the generator of
  the side for a boundary edge (`coe_splitGen_of_isBoundaryEdge`).
* The elements of the edges satisfy `X i * X j = q ^ (2 * σ i j) • (X j * X i)`
  (`splitGen_mul_splitGen`, `splitGen_mul_splitGen_card`), and the subalgebra that they
  generate with their inverses is isomorphic to the Chekhov–Fock algebra
  `Skein.ChekhovFock R q T.side` of the triangulation, generators going to generators
  (`exists_algEquiv_chekhovFockSubalgebra`).
* Membership: a monomial of the ambient algebra lies in the subalgebra exactly when its exponent
  is the same at the sides lying on the same edge (`monomial_mem_chekhovFockSubalgebra_iff`); the
  generator of a glued side does not (`gen_mem_chekhovFockSubalgebra_iff`); the subalgebra is
  everything only when nothing is glued (`chekhovFockSubalgebra_eq_top_iff`).
* Values: the ideal triangle, whose Chekhov–Fock algebra is its triangle algebra; the
  once-punctured torus, where `X k` is the product of the generators of the sides `k` of the
  two faces and `X (k + 1) * X k = q ^ 4 • (X k * X (k + 1))`; the thrice-punctured sphere
  glued from two triangles folded onto themselves, where the Weyl factor `q⁻¹` appears and
  cannot be left out unless `q = 1`.
-/

namespace Surface

namespace ChekhovFockSubalgebraSanity

open Skein IdealTriangulation

/-! ### The tensor product of the triangle algebras -/

section Ambient

variable {F : Type*} [Fintype F] [DecidableEq F] {R : Type*} [CommRing R]

/-- The triangle algebra of a face in the words of the source.  Number the sides of the face `f`
clockwise: `X₁ = X (f, 0)`, `X₂ = X (f, 2)`, `X₃ = X (f, 1)`.  Then `X₁ X₂ = q² X₂ X₁`,
`X₂ X₃ = q² X₃ X₂` and `X₃ X₁ = q² X₁ X₃`. -/
theorem triangle_relations_clockwise (q : Rˣ) (f : F) :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 0) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 2) =
        ((q ^ 2 : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 2) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 0)) ∧
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 2) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 1) =
        ((q ^ 2 : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 1) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 2)) ∧
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 1) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 0) =
        ((q ^ 2 : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 0) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, 1)) :=
  ⟨split_gen_mul_gen q f 2, split_gen_mul_gen q f 1, split_gen_mul_gen q f 0⟩

/-- The generators of the sides of different faces commute, as the elements `A ⊗ 1` and `1 ⊗ B`
of a tensor product do. -/
theorem faces_commute (q : Rˣ) {f g : F} (hfg : f ≠ g) (k l : Fin 3) :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, l) =
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, l) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :=
  split_gen_commute q hfg k l

/-- The ambient algebra is presented by the invertible generators of the sides, the relations of
the triangle algebras and the commutation of the generators of different faces, which is the
presentation of the tensor product of the triangle algebras of the faces. -/
theorem existsUnique_algHom_split_gen (q : Rˣ) {B : Type*} [Ring B] [Algebra R B]
    (u : F × Fin 3 → Bˣ)
    (htri : ∀ f k, (u (f, k + 1) : B) * u (f, k) =
      ((q ^ 2 : Rˣ) : R) • ((u (f, k) : B) * u (f, k + 1)))
    (hcomm : ∀ f g, f ≠ g → ∀ k l, (u (f, k) : B) * u (g, l) = u (g, l) * u (f, k)) :
    ∃! φ : ChekhovFock R q (fun (f : F) (k : Fin 3) => (f, k)) →ₐ[R] B,
      ∀ p, φ (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) p) = u p :=
  IdealTriangulation.existsUnique_algHom_split_gen q u htri hcomm

end Ambient

/-! ### The element of an edge -/

section Edge

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] {R : Type*} [CommRing R] (T : IdealTriangulation S F E) (q : Rˣ)

/-- Case (1) of the source: an edge that is a side of two different faces gets the product
`A * B` of the generators of these two sides, the element `A ⊗ B` of the tensor product. -/
theorem coe_splitGen_of_ne {f g : F} (hfg : f ≠ g) {a b : Fin 3} {i : E} (hf : T.side f a = i)
    (hg : T.side g b = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) :=
  IdealTriangulation.coe_splitGen_of_ne T q hfg hf hg

/-- Case (2) of the source: an edge that is the two sides `k` and `k + 1` of one face `f`.  The
side `k + 1` comes before the side `k` counterclockwise around their common vertex, so
`A = X (f, k + 1)` and `B = X (f, k)`, and the edge gets `q⁻¹ • (A * B)`, which is
`q • (B * A)`. -/
theorem coe_splitGen_of_succ {f : F} {k : Fin 3} {i : E} (h0 : T.side f k = i)
    (h1 : T.side f (k + 1) = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k)) ∧
      (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        (q : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1)) :=
  ⟨IdealTriangulation.coe_splitGen_of_succ T q h0 h1,
    IdealTriangulation.coe_splitGen_of_succ' T q h0 h1⟩

/-- The setting of the source: on a surface without boundary every edge is two sides, and its
element is given by case (1) or by case (2). -/
theorem coe_splitGen_of_not_isBoundaryEdge {i : E} (hi : ¬T.IsBoundaryEdge i) :
    (∃ (f g : F) (a b : Fin 3), f ≠ g ∧ T.side f a = i ∧ T.side g b = i ∧
        (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
          (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b)) ∨
      ∃ (f : F) (k : Fin 3), T.side f k = i ∧ T.side f (k + 1) = i ∧
        (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
          ((q⁻¹ : Rˣ) : R) •
            ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
                ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
              ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k)) := by
  obtain ⟨f, a, hfa⟩ := T.side_surjective i
  have hex : ∃ p : F × Fin 3, T.side p.1 p.2 = i ∧ p ≠ (f, a) := by
    by_contra hcon
    refine hi ⟨(f, a), hfa, fun p hp => ?_⟩
    by_contra hne
    exact hcon ⟨p, hp, hne⟩
  obtain ⟨⟨g, b⟩, hgb, hne⟩ := hex
  by_cases hfg : f = g
  · subst hfg
    have hab : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
    have hab' : a ≠ b := fun h => hne (by rw [h])
    rcases hab a b hab' with rfl | rfl
    · exact Or.inr ⟨f, a, hfa, hgb, IdealTriangulation.coe_splitGen_of_succ T q hfa hgb⟩
    · exact Or.inr ⟨f, b, hgb, hfa, IdealTriangulation.coe_splitGen_of_succ T q hgb hfa⟩
  · exact Or.inl ⟨f, g, a, b, hfg, hfa, hgb, IdealTriangulation.coe_splitGen_of_ne T q hfg hfa hgb⟩

/-- Outside the source: a boundary edge, which is a side only once, gets the generator of that
side. -/
theorem coe_splitGen_of_isBoundaryEdge {f : F} {a : Fin 3} {i : E} (hf : T.side f a = i)
    (hi : T.IsBoundaryEdge i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :=
  IdealTriangulation.coe_splitGen_of_unique T q hf fun _ hp =>
    hi.unique hp (show T.side (f, a).1 (f, a).2 = i from hf)

omit [DecidableEq F] in
/-- The elements of the edges satisfy the relations of the Chekhov–Fock algebra:
`X i * X j = q ^ (2 * σ i j) • (X j * X i)`, where `σ i j` is the value of the edge form of the
triangulation on the basis weights of the two edges. -/
theorem splitGen_mul_splitGen (i j : E) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) * T.splitGen q j =
      ((q ^ (2 * Surface.edgeForm T.side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((T.splitGen q j : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          T.splitGen q i) :=
  IdealTriangulation.splitGen_mul_splitGen T q i j

omit [DecidableEq F] in
/-- The same relations with the exponent as the source writes it: `σ i j = a i j - a j i`, where
`a i j` is the number of corners of the faces in which the edge `i` comes first counterclockwise
and the edge `j` second. -/
theorem splitGen_mul_splitGen_card (i j : E) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) * T.splitGen q j =
      ((q ^ (2 * ((Fintype.card
            {p : F × Fin 3 // T.side p.1 (p.2 + 1) = i ∧ T.side p.1 p.2 = j} : ℤ) -
          Fintype.card
            {p : F × Fin 3 // T.side p.1 (p.2 + 1) = j ∧ T.side p.1 p.2 = i})) : Rˣ) : R) •
        ((T.splitGen q j : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          T.splitGen q i) := by
  rw [← ChekhovFock.edgeForm_single_one_eq_card]
  exact IdealTriangulation.splitGen_mul_splitGen T q i j

end Edge

/-! ### The subalgebra -/

section Subalgebra

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  {R : Type*} [CommRing R] (T : IdealTriangulation S F E) (q : Rˣ)

/-- The element of every edge lies in the Chekhov–Fock algebra. -/
theorem splitGen_mem (i : E) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) ∈
      T.chekhovFockSubalgebra (R := R) q :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

/-- The inverse of the element of every edge lies in the Chekhov–Fock algebra. -/
theorem splitGen_inv_mem (i : E) :
    (((T.splitGen q i)⁻¹ : (ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k))ˣ) :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) ∈
      T.chekhovFockSubalgebra (R := R) q :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- Case (1) of the source inside the Chekhov–Fock algebra: when the edge `i` is a side of two
different faces, the product `A * B` of the generators of these two sides is the element of the
edge, it is also `B * A`, as `A ⊗ B` in a tensor product, and it lies in the Chekhov–Fock
algebra. -/
theorem gen_mul_gen_mem_chekhovFockSubalgebra [DecidableEq F] {f g : F} (hfg : f ≠ g)
    {a b : Fin 3} {i : E} (hf : T.side f a = i) (hg : T.side g b = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) ∧
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) =
        (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) ∧
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) ∈
        T.chekhovFockSubalgebra (R := R) q :=
  ⟨coe_splitGen_of_ne T q hfg hf hg, faces_commute q hfg a b,
    coe_splitGen_of_ne T q hfg hf hg ▸ splitGen_mem T q i⟩

/-- Case (2) of the source inside the Chekhov–Fock algebra: when the edge `i` is the two sides
`k` and `k + 1` of one face `f`, with `A = X (f, k + 1)` and `B = X (f, k)`, the element of the
edge is `q⁻¹ • (A * B)`, which is `q • (B * A)` by the relation of the triangle algebra, and it
lies in the Chekhov–Fock algebra. -/
theorem smul_gen_mul_gen_mem_chekhovFockSubalgebra [DecidableEq F] {f : F} {k : Fin 3} {i : E}
    (h0 : T.side f k = i) (h1 : T.side f (k + 1) = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k)) ∧
      (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        (q : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1)) ∧
      ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
              ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k)) ∈
        T.chekhovFockSubalgebra (R := R) q :=
  ⟨(coe_splitGen_of_succ T q h0 h1).1, (coe_splitGen_of_succ T q h0 h1).2,
    (coe_splitGen_of_succ T q h0 h1).1 ▸ splitGen_mem T q i⟩

/-- The Chekhov–Fock algebra inside the tensor product of the triangle algebras is the
Chekhov–Fock algebra `Skein.ChekhovFock R q T.side` of the triangulation, the algebra with one
invertible generator for each edge and the relations `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`:
there is an isomorphism between the two that sends the generator of every edge to the element
of that edge. -/
theorem exists_algEquiv_chekhovFockSubalgebra :
    ∃ φ : ChekhovFock R q T.side ≃ₐ[R] T.chekhovFockSubalgebra (R := R) q,
      ∀ i, (φ (ChekhovFock.gen q T.side i) : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        T.splitGen q i :=
  IdealTriangulation.exists_algEquiv_chekhovFockSubalgebra T q

/-- Over a nontrivial ring a monomial of the ambient algebra lies in the Chekhov–Fock algebra
exactly when its exponent is the same at the sides lying on the same edge. -/
theorem monomial_mem_chekhovFockSubalgebra_iff [Nontrivial R] (l : F × Fin 3 → ℤ) :
    ChekhovFock.monomial q (fun (f : F) (k : Fin 3) => (f, k)) l ∈
        T.chekhovFockSubalgebra (R := R) q ↔
      ∀ p p' : F × Fin 3, T.side p.1 p.2 = T.side p'.1 p'.2 → l p = l p' :=
  IdealTriangulation.monomial_mem_chekhovFockSubalgebra_iff T q

/-- Over a nontrivial ring the generator of a side lies in the Chekhov–Fock algebra only when
no other side lies on its edge: the generator of one of two glued sides is not in it. -/
theorem gen_mem_chekhovFockSubalgebra_iff [Nontrivial R] [DecidableEq F] (p : F × Fin 3) :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) p :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) ∈ T.chekhovFockSubalgebra (R := R) q ↔
      ∀ p' : F × Fin 3, T.side p'.1 p'.2 = T.side p.1 p.2 → p' = p :=
  IdealTriangulation.gen_mem_chekhovFockSubalgebra_iff T q

/-- Over a nontrivial ring the Chekhov–Fock algebra is the whole tensor product of the triangle
algebras exactly when no two sides are glued. -/
theorem chekhovFockSubalgebra_eq_top_iff [Nontrivial R] [DecidableEq F] :
    T.chekhovFockSubalgebra (R := R) q = ⊤ ↔
      Function.Injective fun p : F × Fin 3 => T.side p.1 p.2 :=
  IdealTriangulation.chekhovFockSubalgebra_eq_top_iff T q

end Subalgebra

/-! ### Values -/

/-- The labelling of the ideal triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The labelling of the thrice-punctured sphere glued from two folded triangles: the sides `0`
and `1` of the face `0` lie on the edge `0`, the sides `0` and `1` of the face `1` on the edge
`1`, and the sides `2` of the two faces on the edge `2`. -/
def foldSide : Fin 2 → Fin 3 → Fin 3 := ![![0, 0, 2], ![1, 1, 2]]

/-- The thrice-punctured sphere, glued from two ideal triangles each folded onto itself along
two of its sides. -/
def foldedSphere : IdealTriangulation (IdealRealization foldSide) (Fin 2) (Fin 3) :=
  ofSide foldSide (by decide) (by unfold SideLeTwo; decide)

section Values

variable {R : Type*} [CommRing R]

/-- In the ideal triangle the element of an edge is the generator of the side lying on it. -/
theorem tri_coe_splitGen (q : Rˣ) (k : Fin 3) :
    (tri.splitGen q k : ChekhovFock R q fun (f : Unit) (k : Fin 3) => (f, k)) =
      ChekhovFock.gen q (fun (f : Unit) (k : Fin 3) => (f, k)) ((), k) := by
  refine IdealTriangulation.coe_splitGen_of_unique tri q (f := ()) (a := k) rfl ?_
  rintro ⟨⟨⟩, l⟩ hl
  exact Prod.ext rfl hl

/-- The Chekhov–Fock algebra of the ideal triangle is its triangle algebra. -/
theorem tri_chekhovFockSubalgebra [Nontrivial R] (q : Rˣ) :
    tri.chekhovFockSubalgebra (R := R) q = ⊤ := by
  rw [IdealTriangulation.chekhovFockSubalgebra_eq_top_iff]
  rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, l⟩ h
  exact Prod.ext rfl h

/-- On the once-punctured torus the element of the edge `k` is the product of the generators of
the sides `k` of the two triangles: the element `A ⊗ B`. -/
theorem torus_coe_splitGen (q : Rˣ) (k : Fin 3) :
    (torus.splitGen q k : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
      (ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, k) :
          ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (1, k) :=
  IdealTriangulation.coe_splitGen_of_ne torus q (by decide) rfl rfl

/-- On the once-punctured torus the elements of the edges satisfy
`X (k + 1) * X k = q ^ 4 • (X k * X (k + 1))`. -/
theorem torus_splitGen_mul_splitGen (q : Rˣ) (k : Fin 3) :
    (torus.splitGen q (k + 1) : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
        torus.splitGen q k =
      ((q ^ 4 : Rˣ) : R) •
        ((torus.splitGen q k : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
          torus.splitGen q (k + 1)) := by
  have h : Surface.edgeForm torus.side (Pi.single (k + 1) 1) (Pi.single k 1) = 2 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [IdealTriangulation.splitGen_mul_splitGen, h]
  rfl

/-- On the once-punctured torus no generator of a side lies in the Chekhov–Fock algebra: every
side is glued to a side of the other triangle. -/
theorem torus_gen_notMem [Nontrivial R] (q : Rˣ) (p : Fin 2 × Fin 3) :
    (ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) p :
        ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) ∉
      torus.chekhovFockSubalgebra (R := R) q := by
  rw [IdealTriangulation.gen_mem_chekhovFockSubalgebra_iff]
  intro h
  have h1 := h (p.1 + 1, p.2) rfl
  have h2 : ∀ a : Fin 2, a + 1 ≠ a := by decide
  exact h2 p.1 (congrArg Prod.fst h1)

/-- The Chekhov–Fock algebra of the once-punctured torus is a proper subalgebra of the tensor
product of its two triangle algebras. -/
theorem torus_chekhovFockSubalgebra_ne_top [Nontrivial R] (q : Rˣ) :
    torus.chekhovFockSubalgebra (R := R) q ≠ ⊤ := by
  intro h
  refine torus_gen_notMem q (0, 0) ?_
  rw [h]
  exact Algebra.mem_top

/-- On the sphere glued from two folded triangles the edge `0` is the sides `0` and `1` of the
face `0`; the side `1` comes first counterclockwise around their common vertex, and the element
of the edge is `q⁻¹ • (X (0, 1) * X (0, 0)) = q • (X (0, 0) * X (0, 1))`. -/
theorem foldedSphere_coe_splitGen_zero (q : Rˣ) :
    (foldedSphere.splitGen q 0 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
        ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) :
              ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0)) ∧
      (foldedSphere.splitGen q 0 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
        (q : R) •
          ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0) :
              ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1)) :=
  ⟨IdealTriangulation.coe_splitGen_of_succ foldedSphere q (f := 0) (k := 0) rfl rfl,
    IdealTriangulation.coe_splitGen_of_succ' foldedSphere q (f := 0) (k := 0) rfl rfl⟩

/-- On the sphere glued from two folded triangles the edge `2` lies between the two faces and
its element is the product of the generators of the sides `2`. -/
theorem foldedSphere_coe_splitGen_two (q : Rˣ) :
    (foldedSphere.splitGen q 2 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
      (ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 2) :
          ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (1, 2) :=
  IdealTriangulation.coe_splitGen_of_ne foldedSphere q (by decide) rfl rfl

/-- The Weyl factor cannot be left out: on the sphere glued from two folded triangles the
element of the edge `0` is the plain product `X (0, 1) * X (0, 0)` of the two generators only
when `q = 1`. -/
theorem foldedSphere_coe_splitGen_zero_eq_mul_iff (q : Rˣ) :
    (foldedSphere.splitGen q 0 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
        (ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) :
            ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0) ↔
      q = 1 := by
  rw [(foldedSphere_coe_splitGen_zero q).1]
  constructor
  · intro h
    have hu : IsUnit ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) :
        ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0)) :=
      (ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) *
        ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0)).isUnit
    have h1 : algebraMap R (ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k))
        ((q⁻¹ : Rˣ) : R) = algebraMap R _ ((1 : Rˣ) : R) := by
      rw [Units.val_one, map_one]
      apply hu.mul_right_cancel
      rw [one_mul, ← Algebra.smul_def]
      exact h
    exact inv_eq_one.mp (Units.ext (QuantumTorus.algebraMap_injective h1))
  · rintro rfl
    rw [inv_one, Units.val_one, one_smul]

/-- The Chekhov–Fock algebra of the ideal triangle: the element of the edge `k` is the generator
of the side `k`, and it lies in the algebra. -/
theorem tri_gen_mem_chekhovFockSubalgebra (q : Rˣ) (k : Fin 3) :
    (tri.splitGen q k : ChekhovFock R q fun (f : Unit) (k : Fin 3) => (f, k)) =
        ChekhovFock.gen q (fun (f : Unit) (k : Fin 3) => (f, k)) ((), k) ∧
      (ChekhovFock.gen q (fun (f : Unit) (k : Fin 3) => (f, k)) ((), k) :
          ChekhovFock R q fun (f : Unit) (k : Fin 3) => (f, k)) ∈
        tri.chekhovFockSubalgebra (R := R) q :=
  ⟨tri_coe_splitGen q k, tri_coe_splitGen q k ▸ splitGen_mem tri q k⟩

/-- The Chekhov–Fock algebra of the sphere glued from two folded triangles: the element of the
edge `0`, which is the sides `0` and `1` of the face `0`, is
`q⁻¹ • (X (0, 1) * X (0, 0)) = q • (X (0, 0) * X (0, 1))`, and it lies in the algebra. -/
theorem foldedSphere_smul_gen_mul_gen_mem_chekhovFockSubalgebra (q : Rˣ) :
    (foldedSphere.splitGen q 0 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
        ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) :
              ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0)) ∧
      (foldedSphere.splitGen q 0 : ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) =
        (q : R) •
          ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0) :
              ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1)) ∧
      ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 1) :
              ChekhovFock R q fun (f : Fin 2) (k : Fin 3) => (f, k)) *
            ChekhovFock.gen q (fun (f : Fin 2) (k : Fin 3) => (f, k)) (0, 0)) ∈
        foldedSphere.chekhovFockSubalgebra (R := R) q :=
  ⟨(foldedSphere_coe_splitGen_zero q).1, (foldedSphere_coe_splitGen_zero q).2,
    (foldedSphere_coe_splitGen_zero q).1 ▸ splitGen_mem foldedSphere q 0⟩

/-- The setting of the source: over the complex numbers, for a nonzero `q`, the elements of the
edges of the once-punctured torus satisfy `X (k + 1) * X k = q ^ 4 • (X k * X (k + 1))`. -/
theorem complex_torus_splitGen_mul_splitGen (q : ℂ) (hq : q ≠ 0) (k : Fin 3) :
    (torus.splitGen (Units.mk0 q hq) (k + 1) :
        ChekhovFock ℂ (Units.mk0 q hq) fun (f : Fin 2) (k : Fin 3) => (f, k)) *
        torus.splitGen (Units.mk0 q hq) k =
      (q ^ 4) •
        ((torus.splitGen (Units.mk0 q hq) k :
            ChekhovFock ℂ (Units.mk0 q hq) fun (f : Fin 2) (k : Fin 3) => (f, k)) *
          torus.splitGen (Units.mk0 q hq) (k + 1)) :=
  torus_splitGen_mul_splitGen (Units.mk0 q hq) k

end Values

end ChekhovFockSubalgebraSanity

end Surface
