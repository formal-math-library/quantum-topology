import Canon.Skein.ChekhovFock
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Surface.EdgeForm
import Canon.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.EdgeForm.Sanity
import Canon.Surface.IdealTriangulation.Smooth.Sanity
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Chekhov–Fock algebra

The Chekhov–Fock algebra, its monomials, its generators, its balanced subalgebra and the
embedding of the algebra with parameter `q ^ 4` are tested on side labellings: the ideal
triangle (the triangle algebra), the once-punctured torus, a triangle with two sides on the
same edge, and triangles cut apart. The tests establish the commutation relations of the
generators with the exponents `1`, `2` and `0` of the first three examples, that the generators
and their inverses generate the algebra and present it, that the algebra depends only on the
square of its parameter while its monomials do not, that it has Frobenius homomorphisms and
satisfies the Ore condition, that it embeds in the algebra of the triangles cut apart, in which
the generators of each triangle satisfy the relations of the triangle algebra and those of
different triangles commute, that the monomials are a basis given by the Weyl quantum ordering
of products of generators, which monomials are balanced, that the balanced subalgebra is
commutative when `q ^ 4 = 1` and every edge is a side twice but not for the ideal triangle, and
what the embedding does to the generators and to the division algebras of fractions.

The last section is about the orientation. The sides of a triangle are listed counterclockwise;
on oriented surfaces with smooth ideal triangulations (a triangle, the once-punctured torus,
the thrice-punctured sphere) the generators, numbered clockwise as in the sources, satisfy the
relations of the sources; listing the sides clockwise gives the relations with `q⁻¹`, that is
the algebra with parameter `q⁻¹`, which is not the same algebra on the same generators unless
`q ^ 4 = 1`.
-/

namespace Skein.ChekhovFockSanity

/-! ### Side labellings -/

/-- One triangle with its three sides on three different edges: the ideal triangle. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- Two triangles with the side `k` of each on the edge `k`: the once-punctured torus. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- One triangle with its sides `0` and `1` on the edge `0` and its side `2` on the edge `1`. -/
def foldSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- The triangles indexed by `F` cut apart: every side of every triangle is an edge of its own. -/
def splitSide (F : Type*) : F → Fin 3 → F × Fin 3 := fun f k => (f, k)

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-! ### The algebra: relations, generation, commutativity -/

/-- The generators satisfy `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`, where `σ i j` is the
value of the edge form on the basis weights of the two edges. -/
theorem gen_mul_gen [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i j : E) :
    (ChekhovFock.gen q side i : ChekhovFock R q side) * ChekhovFock.gen q side j =
      ((q ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((ChekhovFock.gen q side j : ChekhovFock R q side) * ChekhovFock.gen q side i) :=
  ChekhovFock.gen_mul_gen q side i j

/-- The triangle algebra: for the ideal triangle, with sides `0, 1, 2` counterclockwise, the
generators satisfy `Z (k + 1) * Z k = q ^ 2 • (Z k * Z (k + 1))` for the three `k`. Listing the
sides clockwise as `1, 2, 3` these are the relations `X₁ X₂ = q ^ 2 X₂ X₁`,
`X₂ X₃ = q ^ 2 X₃ X₂` and `X₃ X₁ = q ^ 2 X₁ X₃`. -/
theorem triangle_gen_mul_gen (q : Rˣ) (k : Fin 3) :
    (ChekhovFock.gen q triSide (k + 1) : ChekhovFock R q triSide) * ChekhovFock.gen q triSide k =
      ((q ^ 2 : Rˣ) : R) •
        ((ChekhovFock.gen q triSide k : ChekhovFock R q triSide) *
          ChekhovFock.gen q triSide (k + 1)) := by
  have h : Surface.edgeForm triSide (Pi.single (k + 1) 1) (Pi.single k 1) = 1 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [ChekhovFock.gen_mul_gen, h]
  rfl

/-- On the once-punctured torus every two edges bound two corners, and the generators satisfy
`Z (k + 1) * Z k = q ^ 4 • (Z k * Z (k + 1))`. -/
theorem torus_gen_mul_gen (q : Rˣ) (k : Fin 3) :
    (ChekhovFock.gen q torusSide (k + 1) : ChekhovFock R q torusSide) *
        ChekhovFock.gen q torusSide k =
      ((q ^ 4 : Rˣ) : R) •
        ((ChekhovFock.gen q torusSide k : ChekhovFock R q torusSide) *
          ChekhovFock.gen q torusSide (k + 1)) := by
  have h : Surface.edgeForm torusSide (Pi.single (k + 1) 1) (Pi.single k 1) = 2 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [ChekhovFock.gen_mul_gen, h]
  rfl

/-- When two sides of a triangle lie on the same edge, the generators of the two edges of that
triangle commute for every `q`. -/
theorem fold_gen_mul_gen (q : Rˣ) :
    (ChekhovFock.gen q foldSide 0 : ChekhovFock R q foldSide) * ChekhovFock.gen q foldSide 1 =
      (ChekhovFock.gen q foldSide 1 : ChekhovFock R q foldSide) * ChekhovFock.gen q foldSide 0 := by
  have h : Surface.edgeForm foldSide (Pi.single 0 1) (Pi.single 1 1) = 0 := by
    rw [Surface.edgeForm_apply]
    decide
  rw [ChekhovFock.gen_mul_gen, h, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- The triangle algebra is not commutative unless `q ^ 2 = 1`: two of its generators commute
only in that case. -/
theorem triangle_gen_commute_iff (q : Rˣ) :
    (ChekhovFock.gen q triSide 1 : ChekhovFock R q triSide) * ChekhovFock.gen q triSide 0 =
        (ChekhovFock.gen q triSide 0 : ChekhovFock R q triSide) * ChekhovFock.gen q triSide 1 ↔
      q ^ 2 = 1 := by
  have hrel := triangle_gen_mul_gen (R := R) q 0
  rw [zero_add] at hrel
  constructor
  · intro h
    rw [h] at hrel
    have hx : IsUnit ((ChekhovFock.gen q triSide 0 : ChekhovFock R q triSide) *
        ChekhovFock.gen q triSide 1) :=
      (ChekhovFock.gen q triSide 0 * ChekhovFock.gen q triSide 1).isUnit
    have h1 : algebraMap R (ChekhovFock R q triSide) ((q ^ 2 : Rˣ) : R) =
        algebraMap R (ChekhovFock R q triSide) ((1 : Rˣ) : R) := by
      rw [Units.val_one, map_one]
      apply hx.mul_right_cancel
      rw [one_mul, ← Algebra.smul_def]
      exact hrel.symm
    exact Units.ext (QuantumTorus.algebraMap_injective h1)
  · intro h
    exact ChekhovFock.mul_comm_of_sq_eq_one q triSide h _ _

/-- When `q ^ 2 = 1` the Chekhov–Fock algebra is commutative: the classical case. -/
theorem mul_comm_of_sq_eq_one (q : Rˣ) (side : F → Fin 3 → E) (hq : q ^ 2 = 1)
    (x y : ChekhovFock R q side) : x * y = y * x :=
  ChekhovFock.mul_comm_of_sq_eq_one q side hq x y

/-- With finitely many edges, the generators and their inverses generate the algebra. -/
theorem adjoin_gen [DecidableEq E] [Finite E] (q : Rˣ) (side : F → Fin 3 → E) :
    Algebra.adjoin R
      (Set.range (fun i => (ChekhovFock.gen q side i : ChekhovFock R q side)) ∪
        Set.range fun i => (((ChekhovFock.gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) = ⊤ :=
  ChekhovFock.adjoin_gen q side

/-- The presentation of the algebra: with finitely many edges, for units `u i` of an algebra `B`
that satisfy `u i * u j = q ^ (2 * σ i j) • (u j * u i)` there is exactly one algebra map to `B`
sending the generator of every edge `i` to `u i`. So the algebra is the one defined by the
generators `Z i`, their inverses and the relations `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`. -/
theorem existsUnique_algHom_gen [DecidableEq E] [Fintype E] (q : Rˣ) (side : F → Fin 3 → E)
    {B : Type*} [Ring B] [Algebra R B] (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((u j : B) * u i)) :
    ∃! φ : ChekhovFock R q side →ₐ[R] B, ∀ i, φ (ChekhovFock.gen q side i) = u i :=
  ChekhovFock.existsUnique_algHom_gen q side u hu

/-- The relations with the exponents written as in the sources:
`Z i * Z j = q ^ (2 * (a i j - a j i)) • (Z j * Z i)`, where `a i j` is the number of corners of
the triangles in which the edge `i` comes first counterclockwise and the edge `j` second, that
is, the number of pairs `(f, k)` with `side f (k + 1) = i` and `side f k = j`. -/
theorem gen_mul_gen_card [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i j : E) :
    (ChekhovFock.gen q side i : ChekhovFock R q side) * ChekhovFock.gen q side j =
      ((q ^ (2 * ((Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = i ∧ side p.1 p.2 = j} : ℤ) -
          Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = j ∧ side p.1 p.2 = i})) : Rˣ) : R) •
        ((ChekhovFock.gen q side j : ChekhovFock R q side) * ChekhovFock.gen q side i) :=
  ChekhovFock.gen_mul_gen_card q side i j

/-- The setting of the sources: an ideal triangulation `T` of a surface, with finitely many
edges, and a nonzero complex number `q`. The Chekhov–Fock algebra of the side labelling of `T`
is the complex algebra defined by the generators `Z i` attached to the edges of `T`, their
inverses, and the relations `Z i * Z j = q ^ (2 * (a i j - a j i)) • (Z j * Z i)`, where `a i j`
is the number of corners of the faces of `T` in which the edge `i` comes first counterclockwise
and the edge `j` second: for units `u i` of a complex algebra `B` that satisfy these relations
there is exactly one algebra map to `B` sending the generator of every edge `i` to `u i`. -/
theorem idealTriangulation_existsUnique_algHom_gen {S : Type*} [TopologicalSpace S]
    [DecidableEq E] [Fintype E] (T : Surface.IdealTriangulation S F E) (q : ℂˣ)
    {B : Type*} [Ring B] [Algebra ℂ B] (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ((Fintype.card
            {p : F × Fin 3 // T.side p.1 (p.2 + 1) = i ∧ T.side p.1 p.2 = j} : ℤ) -
          Fintype.card
            {p : F × Fin 3 // T.side p.1 (p.2 + 1) = j ∧ T.side p.1 p.2 = i})) : ℂˣ) : ℂ) •
        ((u j : B) * u i)) :
    ∃! φ : ChekhovFock ℂ q T.side →ₐ[ℂ] B, ∀ i, φ (ChekhovFock.gen q T.side i) = u i := by
  refine ChekhovFock.existsUnique_algHom_gen q T.side u fun i j => ?_
  rw [ChekhovFock.edgeForm_single_one_eq_card]
  exact hu i j

/-- The algebra depends only on the square of its parameter: when `q ^ 2 = q' ^ 2` there is an
isomorphism between the algebras with parameters `q` and `q'` that sends the generator of every
edge to the generator of the same edge. -/
theorem exists_algEquiv_of_sq_eq [DecidableEq E] [Fintype E] (side : F → Fin 3 → E) {q q' : Rˣ}
    (h : q ^ 2 = q' ^ 2) :
    ∃ φ : ChekhovFock R q side ≃ₐ[R] ChekhovFock R q' side,
      ∀ i, φ (ChekhovFock.gen q side i) = ChekhovFock.gen q' side i :=
  ChekhovFock.exists_algEquiv_of_sq_eq side h

/-- The Frobenius homomorphisms: for every natural number `N` there is an algebra homomorphism
from the algebra with parameter `q ^ N ^ 2` to the algebra with parameter `q` that sends the
generator of every edge to the `N`-th power of the generator of the same edge. -/
theorem exists_algHom_gen_pow [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (N : ℕ) :
    ∃ φ : ChekhovFock R (q ^ N ^ 2) side →ₐ[R] ChekhovFock R q side,
      ∀ i, φ (ChekhovFock.gen (q ^ N ^ 2) side i) =
        (ChekhovFock.gen q side i : ChekhovFock R q side) ^ N :=
  ChekhovFock.exists_algHom_gen_pow q side N

/-- The Ore condition, which gives the algebra over a domain its division algebra of fractions:
two nonzero elements have a nonzero common right multiple and a nonzero common left multiple. -/
theorem exists_common_multiple [IsDomain R] (q : Rˣ) (side : F → Fin 3 → E)
    {P Q : ChekhovFock R q side} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (∃ U V : ChekhovFock R q side, P * U = Q * V ∧ P * U ≠ 0) ∧
      ∃ U V : ChekhovFock R q side, U * P = V * Q ∧ U * P ≠ 0 := by
  obtain ⟨U, V, hU, -, h⟩ :=
    QuantumTorus.exists_right_common_multiple (q := q) (ω := Surface.edgeForm side) hP hQ
  obtain ⟨U', V', hU', -, h'⟩ :=
    QuantumTorus.exists_left_common_multiple (q := q) (ω := Surface.edgeForm side) hP hQ
  exact ⟨⟨U, V, h, mul_ne_zero (M₀ := QuantumTorus R q (Surface.edgeForm side)) hP hU⟩,
    U', V', h', mul_ne_zero (M₀ := QuantumTorus R q (Surface.edgeForm side)) hU' hP⟩

/-! ### The algebra inside the tensor product of the triangle algebras -/

/-- For the triangles cut apart, the generators of the sides of one triangle satisfy the relations
of the triangle algebra. -/
theorem split_gen_mul_gen [DecidableEq F] (q : Rˣ) (f : F) (k : Fin 3) :
    (ChekhovFock.gen q (splitSide F) (f, k + 1) : ChekhovFock R q (splitSide F)) *
        ChekhovFock.gen q (splitSide F) (f, k) =
      ((q ^ 2 : Rˣ) : R) •
        ((ChekhovFock.gen q (splitSide F) (f, k) : ChekhovFock R q (splitSide F)) *
          ChekhovFock.gen q (splitSide F) (f, k + 1)) := by
  have h : Surface.edgeForm (splitSide F) (Pi.single (f, k + 1) 1) (Pi.single (f, k) 1) = 1 := by
    rw [Surface.edgeForm_apply, Finset.sum_eq_single f]
    · simp only [splitSide, Pi.single_apply, Prod.mk.injEq, true_and]
      fin_cases k <;> simp [Fin.sum_univ_three]
    · intro g _ hg
      simp [splitSide, hg]
    · intro h
      exact absurd (Finset.mem_univ f) h
  rw [ChekhovFock.gen_mul_gen, h, mul_one]
  rfl

/-- For the triangles cut apart, the generators of sides of different triangles commute. With
`split_gen_mul_gen` these are the relations of the tensor product of the triangle algebras of
the triangles. -/
theorem split_gen_commute [DecidableEq F] (q : Rˣ) {f f' : F} (hf : f ≠ f') (k k' : Fin 3) :
    (ChekhovFock.gen q (splitSide F) (f, k) : ChekhovFock R q (splitSide F)) *
        ChekhovFock.gen q (splitSide F) (f', k') =
      (ChekhovFock.gen q (splitSide F) (f', k') : ChekhovFock R q (splitSide F)) *
        ChekhovFock.gen q (splitSide F) (f, k) := by
  have h : Surface.edgeForm (splitSide F) (Pi.single (f, k) 1) (Pi.single (f', k') 1) = 0 := by
    rw [Surface.edgeForm_apply]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [splitSide, Pi.single_apply, Prod.mk.injEq]
    by_cases hg : g = f
    · subst hg
      simp [hf]
    · simp [hg]
  rw [ChekhovFock.gen_mul_gen, h, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- The algebra inside the algebra of the triangles cut apart: when every edge is a side, there is
an injective algebra homomorphism sending the monomial of a weight `k` to the monomial of the
weight that gives every side the value of `k` on its edge. So the generator of an edge goes to the
Weyl ordered product of the generators of the sides lying on it. -/
theorem exists_injective_algHom_split (q : Rˣ) (side : F → Fin 3 → E)
    (hside : ∀ e : E, ∃ f k, side f k = e) :
    ∃ φ : ChekhovFock R q side →ₐ[R] ChekhovFock R q (splitSide F),
      Function.Injective φ ∧ ∀ k : E → ℤ, φ (ChekhovFock.monomial q side k) =
        ChekhovFock.monomial q (splitSide F) fun p => k (side p.1 p.2) :=
  ChekhovFock.exists_injective_algHom_split q side hside

/-- The once-punctured torus inside the tensor product of its two triangle algebras: the
generator of the edge `k` goes to the product of the generators of the sides `k` of the two
triangles, which commute. -/
theorem torus_exists_injective_algHom_split (q : Rˣ) :
    ∃ φ : ChekhovFock R q torusSide →ₐ[R] ChekhovFock R q (splitSide (Fin 2)),
      Function.Injective φ ∧ ∀ k : Fin 3, φ (ChekhovFock.gen q torusSide k) =
        (ChekhovFock.gen q (splitSide (Fin 2)) (0, k) : ChekhovFock R q (splitSide (Fin 2))) *
          ChekhovFock.gen q (splitSide (Fin 2)) (1, k) := by
  obtain ⟨φ, hφ, h⟩ := exists_injective_algHom_split (R := R) q torusSide
    (fun e => ⟨0, e, rfl⟩)
  refine ⟨φ, hφ, fun k => ?_⟩
  have hw : (fun p : Fin 2 × Fin 3 => (Pi.single k 1 : Fin 3 → ℤ) (torusSide p.1 p.2)) =
      Pi.single (0, k) 1 + Pi.single (1, k) 1 := by
    funext p
    revert p k
    decide
  have hσ : Surface.edgeForm (splitSide (Fin 2)) (Pi.single (0, k) 1) (Pi.single (1, k) 1) =
      0 := by
    rw [Surface.edgeForm_apply]
    revert k
    decide
  rw [ChekhovFock.coe_gen, h, hw, ChekhovFock.monomial_single_add_single, hσ, mul_zero, neg_zero,
    zpow_zero, Units.val_one, one_smul, zpow_one, zpow_one]

/-- The triangle with two sides on one edge inside its triangle algebra: the generator of the
edge carrying the sides `0` and `1` goes to `q⁻¹ • (X 1 * X 0)`, where the side `1` comes first
counterclockwise around the common vertex of the two sides, and the generator of the other edge
goes to the generator of the side `2`. -/
theorem fold_exists_injective_algHom_split (q : Rˣ) :
    ∃ φ : ChekhovFock R q foldSide →ₐ[R] ChekhovFock R q (splitSide Unit),
      Function.Injective φ ∧
        φ (ChekhovFock.gen q foldSide 0) = ((q⁻¹ : Rˣ) : R) •
          ((ChekhovFock.gen q (splitSide Unit) ((), 1) : ChekhovFock R q (splitSide Unit)) *
            ChekhovFock.gen q (splitSide Unit) ((), 0)) ∧
        φ (ChekhovFock.gen q foldSide 1) = ChekhovFock.gen q (splitSide Unit) ((), 2) := by
  obtain ⟨φ, hφ, h⟩ := exists_injective_algHom_split (R := R) q foldSide (by decide)
  refine ⟨φ, hφ, ?_, ?_⟩
  · have hw : (fun p : Unit × Fin 3 => (Pi.single 0 1 : Fin 2 → ℤ) (foldSide p.1 p.2)) =
        Pi.single ((), 1) 1 + Pi.single ((), 0) 1 := by
      funext p
      revert p
      decide
    have hσ : Surface.edgeForm (splitSide Unit) (Pi.single ((), 1) 1) (Pi.single ((), 0) 1) =
        1 := by
      rw [Surface.edgeForm_apply]
      decide
    rw [ChekhovFock.coe_gen, h, hw, ChekhovFock.monomial_single_add_single, hσ, mul_one, mul_one,
      zpow_neg, zpow_one, zpow_one, zpow_one]
  · have hw : (fun p : Unit × Fin 3 => (Pi.single 1 1 : Fin 2 → ℤ) (foldSide p.1 p.2)) =
        Pi.single ((), 2) 1 := by
      funext p
      revert p
      decide
    rw [ChekhovFock.coe_gen, h, hw, ChekhovFock.coe_gen]

/-! ### Monomials -/

/-- The monomial with exponent `0` is the unit. -/
theorem monomial_zero (q : Rˣ) (side : F → Fin 3 → E) :
    ChekhovFock.monomial (R := R) q side 0 = 1 :=
  ChekhovFock.monomial_zero q side

/-- Monomials multiply by adding exponents, up to the power of `q` given by the edge form. -/
theorem monomial_mul_monomial (q : Rˣ) (side : F → Fin 3 → E) (k l : E → ℤ) :
    ChekhovFock.monomial q side k * ChekhovFock.monomial q side l =
      ((q ^ Surface.edgeForm side k l : Rˣ) : R) • ChekhovFock.monomial q side (k + l) :=
  ChekhovFock.monomial_mul_monomial q side k l

/-- The monomials are linearly independent. -/
theorem linearIndependent_monomial (q : Rˣ) (side : F → Fin 3 → E) :
    LinearIndependent R (ChekhovFock.monomial (R := R) q side) :=
  ChekhovFock.linearIndependent_monomial q side

/-- The monomials span the algebra. -/
theorem span_monomial (q : Rˣ) (side : F → Fin 3 → E) :
    Submodule.span R (Set.range (ChekhovFock.monomial (R := R) q side)) = ⊤ :=
  ChekhovFock.span_monomial q side

/-- The monomial with exponents `n u` at edges `i u` is the Weyl quantum ordering of the product
of the powers `Z (i u) ^ n u`, whose commutation exponents are `n u * n v * σ (i u) (i v)`. -/
theorem monomial_eq_weylOrdering [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) {l : ℕ}
    (i : Fin l → E) (n : Fin l → ℤ) :
    ChekhovFock.monomial q side (∑ u, (Pi.single (i u) (n u) : E → ℤ)) =
      weylOrdering q
        (fun u v => n u * n v * Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
        (fun u => ((ChekhovFock.gen q side (i u) ^ n u : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) :=
  ChekhovFock.monomial_eq_weylOrdering q side i n

/-- With finitely many edges the monomial with exponent `k` is the Weyl quantum ordering of the
product of the powers `Z (i u) ^ k (i u)`, for every list `i` of all the edges without
repetition: the order in which the edges are listed does not matter. -/
theorem monomial_eq_weylOrdering_of_bijective [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E)
    {n : ℕ} (i : Fin n → E) (hi : Function.Bijective i) (k : E → ℤ) :
    ChekhovFock.monomial q side k =
      weylOrdering q
        (fun u v => k (i u) * k (i v) *
          Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
        (fun u => ((ChekhovFock.gen q side (i u) ^ k (i u) : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) :=
  ChekhovFock.monomial_eq_weylOrdering_of_bijective q side i hi k

/-- For any set of edges, finite or not, the monomial with exponent `k` is the basis vector of
the quantum torus attached to the weight `k`. -/
theorem monomial_eq_e (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    ChekhovFock.monomial q side k = QuantumTorus.e (R := R) q (Surface.edgeForm side) k :=
  ChekhovFock.monomial_eq_e q side k

/-- In the triangle algebra the Weyl ordered monomial of `Z 1 * Z 0` is `q⁻¹ • (Z 1 * Z 0)`. -/
theorem triangle_monomial_pair (q : Rˣ) :
    ChekhovFock.monomial q triSide (Pi.single 1 1 + Pi.single 0 1) =
      ((q⁻¹ : Rˣ) : R) •
        ((ChekhovFock.gen q triSide 1 : ChekhovFock R q triSide) *
          ChekhovFock.gen q triSide 0) := by
  have h : Surface.edgeForm triSide (Pi.single 1 1) (Pi.single 0 1) = 1 := by
    rw [Surface.edgeForm_apply]
    decide
  rw [ChekhovFock.coe_gen, ChekhovFock.coe_gen, ChekhovFock.monomial_mul_monomial, h, smul_smul,
    ← Units.val_mul, zpow_one, inv_mul_cancel, Units.val_one, one_smul]

/-- In the triangle algebra the Weyl ordered monomial of `Z 1 * Z 0` is also `q • (Z 0 * Z 1)`:
it does not depend on the order of the two factors. -/
theorem triangle_monomial_pair_swap (q : Rˣ) :
    ChekhovFock.monomial q triSide (Pi.single 1 1 + Pi.single 0 1) =
      (q : R) •
        ((ChekhovFock.gen q triSide 0 : ChekhovFock R q triSide) *
          ChekhovFock.gen q triSide 1) := by
  have h : Surface.edgeForm triSide (Pi.single 0 1) (Pi.single 1 1) = -1 := by
    rw [Surface.edgeForm_apply]
    decide
  rw [ChekhovFock.coe_gen, ChekhovFock.coe_gen, ChekhovFock.monomial_mul_monomial, h, smul_smul,
    ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one, one_smul, add_comm]

/-- The Weyl ordered monomials depend on the parameter and not only on its square: an isomorphism
from the triangle algebra with parameter `q` to the one with parameter `-q` that matches the
generators sends the monomial of `Z 1 * Z 0` to the opposite of the monomial of `Z 1 * Z 0`. -/
theorem triangle_monomial_pair_neg (q : Rˣ)
    (φ : ChekhovFock R q triSide ≃ₐ[R] ChekhovFock R (-q) triSide)
    (hφ : ∀ i, φ (ChekhovFock.gen q triSide i) = ChekhovFock.gen (-q) triSide i) :
    φ (ChekhovFock.monomial q triSide (Pi.single 1 1 + Pi.single 0 1)) =
      -ChekhovFock.monomial (-q) triSide (Pi.single 1 1 + Pi.single 0 1) := by
  rw [triangle_monomial_pair, triangle_monomial_pair, map_smul, map_mul, hφ, hφ, ← neg_smul]
  congr 1
  rw [inv_neg, Units.val_neg, neg_neg]

/-- For two consecutive sides of the ideal triangle and integer exponents `m`, `n`, the Weyl
ordered monomial is `q ^ (-(m * n)) • (Z (k + 1) ^ m * Z k ^ n)`. -/
theorem triangle_monomial_zpow (q : Rˣ) (k : Fin 3) (m n : ℤ) :
    ChekhovFock.monomial q triSide (Pi.single (k + 1) m + Pi.single k n) =
      ((q ^ (-(m * n)) : Rˣ) : R) •
        (((ChekhovFock.gen q triSide (k + 1) ^ m : (ChekhovFock R q triSide)ˣ) :
            ChekhovFock R q triSide) *
          ((ChekhovFock.gen q triSide k ^ n : (ChekhovFock R q triSide)ˣ) :
            ChekhovFock R q triSide)) := by
  have h : Surface.edgeForm triSide (Pi.single (k + 1) 1) (Pi.single k 1) = 1 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [ChekhovFock.monomial_single_add_single, h, mul_one]

/-- The same monomial with the two factors in the other order:
`q ^ (m * n) • (Z k ^ n * Z (k + 1) ^ m)`. -/
theorem triangle_monomial_zpow_swap (q : Rˣ) (k : Fin 3) (m n : ℤ) :
    ChekhovFock.monomial q triSide (Pi.single (k + 1) m + Pi.single k n) =
      ((q ^ (m * n) : Rˣ) : R) •
        (((ChekhovFock.gen q triSide k ^ n : (ChekhovFock R q triSide)ˣ) :
            ChekhovFock R q triSide) *
          ((ChekhovFock.gen q triSide (k + 1) ^ m : (ChekhovFock R q triSide)ˣ) :
            ChekhovFock R q triSide)) := by
  have h : Surface.edgeForm triSide (Pi.single k 1) (Pi.single (k + 1) 1) = -1 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [add_comm, ChekhovFock.monomial_single_add_single, h]
  congr 4
  ring

/-! ### Generators -/

/-- The powers of a generator are the monomials with exponent supported at its edge; for the
exponent `-1` this gives the inverse. -/
theorem coe_gen_zpow [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i : E) (n : ℤ) :
    ((ChekhovFock.gen q side i ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) =
      ChekhovFock.monomial q side (Pi.single i n) :=
  ChekhovFock.coe_gen_zpow q side i n

/-- Different edges have different generators, over a nontrivial ring. -/
theorem gen_injective [DecidableEq E] [Nontrivial R] (q : Rˣ) (side : F → Fin 3 → E) :
    Function.Injective (ChekhovFock.gen (R := R) q side) :=
  ChekhovFock.gen_injective q side

/-! ### The balanced subalgebra -/

/-- A monomial is balanced exactly when, in every triangle, the exponents of the three sides add
up to an even number. -/
theorem monomial_mem_balanced_iff [Nontrivial R] (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    ChekhovFock.monomial (R := R) q side k ∈ ChekhovFock.balanced q side ↔
      ∀ f, Even (k (side f 0) + k (side f 1) + k (side f 2)) :=
  ChekhovFock.monomial_mem_balanced_iff q side

/-- In the triangle algebra no generator is balanced. -/
theorem triangle_gen_notMem_balanced [Nontrivial R] (q : Rˣ) (i : Fin 3) :
    (ChekhovFock.gen q triSide i : ChekhovFock R q triSide) ∉ ChekhovFock.balanced q triSide := by
  rw [ChekhovFock.coe_gen, ChekhovFock.monomial_mem_balanced_iff]
  intro h
  have h' := h ()
  revert h'
  fin_cases i <;> decide

/-- In the triangle algebra the monomial `[Z 0 * Z 1]` is balanced. -/
theorem triangle_monomial_mem_balanced (q : Rˣ) :
    ChekhovFock.monomial (R := R) q triSide (Pi.single 0 1 + Pi.single 1 1) ∈
      ChekhovFock.balanced q triSide :=
  ChekhovFock.monomial_mem_balanced q triSide (by decide : ∀ f : Unit, Even _)

/-- In the triangle algebra the product of two different generators is balanced. -/
theorem triangle_gen_mul_gen_mem_balanced (q : Rˣ) :
    (ChekhovFock.gen q triSide 0 : ChekhovFock R q triSide) * ChekhovFock.gen q triSide 1 ∈
      ChekhovFock.balanced q triSide := by
  rw [ChekhovFock.coe_gen, ChekhovFock.coe_gen, ChekhovFock.monomial_mul_monomial]
  exact Subalgebra.smul_mem _ (triangle_monomial_mem_balanced q) _

/-- The square of a generator is always balanced. -/
theorem gen_sq_mem_balanced [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i : E) :
    (ChekhovFock.gen q side i : ChekhovFock R q side) ^ 2 ∈ ChekhovFock.balanced q side :=
  ChekhovFock.gen_sq_mem_balanced q side i

/-- When an edge carries two sides of a triangle its exponent is counted twice: for the folded
triangle the generator of the doubled edge is balanced. -/
theorem fold_gen_mem_balanced (q : Rˣ) :
    (ChekhovFock.gen q foldSide 0 : ChekhovFock R q foldSide) ∈
      ChekhovFock.balanced q foldSide := by
  rw [ChekhovFock.coe_gen]
  exact ChekhovFock.monomial_mem_balanced q foldSide (by decide : ∀ f : Unit, Even _)

/-- For the folded triangle the generator of the edge carrying one side is not balanced. -/
theorem fold_gen_notMem_balanced [Nontrivial R] (q : Rˣ) :
    (ChekhovFock.gen q foldSide 1 : ChekhovFock R q foldSide) ∉
      ChekhovFock.balanced q foldSide := by
  rw [ChekhovFock.coe_gen, ChekhovFock.monomial_mem_balanced_iff]
  intro h
  have h' := h ()
  revert h'
  decide

/-- The balanced subalgebra of the triangle algebra is a proper subalgebra. -/
theorem triangle_balanced_ne_top [Nontrivial R] (q : Rˣ) :
    ChekhovFock.balanced (R := R) q triSide ≠ ⊤ := by
  intro h
  have h0 := triangle_gen_notMem_balanced (R := R) q 0
  rw [h] at h0
  exact h0 trivial

/-- The balanced subalgebra is the quantum torus of the lattice of balanced exponents with the
restricted edge form: there is an isomorphism sending the basis vector of every balanced exponent
to its monomial. In particular the balanced monomials are a basis of the balanced subalgebra. -/
theorem exists_algEquiv_balanced (q : Rˣ) (side : F → Fin 3 → E) :
    ∃ φ : QuantumTorus R q (((Surface.edgeForm side).compl₂
        (Surface.balancedExponents side).subtype).comp
          (Surface.balancedExponents side).subtype) ≃ₐ[R] ChekhovFock.balanced q side,
      ∀ k : Surface.balancedExponents side,
        (φ (QuantumTorus.e q _ k) : ChekhovFock R q side) =
          ChekhovFock.monomial q side (k : E → ℤ) :=
  ⟨ChekhovFock.balancedEquiv q side, ChekhovFock.coe_balancedEquiv_e q side⟩

/-- When every edge is a side of the triangles an even number of times, as for the faces of an
ideal triangulation of a surface without boundary, where every edge is a side twice, and
`q ^ 4 = 1`, the balanced subalgebra is commutative. -/
theorem mul_comm_of_mem_balanced (q : Rˣ) (side : F → Fin 3 → E)
    (hside : ∀ e : E, Even (Nat.card {p : F × Fin 3 // side p.1 p.2 = e})) (hq : q ^ 4 = 1)
    {x y : ChekhovFock R q side} (hx : x ∈ ChekhovFock.balanced q side)
    (_hy : y ∈ ChekhovFock.balanced q side) : x * y = y * x :=
  ChekhovFock.mul_comm_of_mem_balanced q side hside hq hx y

/-- The once-punctured torus: when `q ^ 4 = 1` its balanced subalgebra is commutative. -/
theorem torus_mul_comm_of_mem_balanced (q : Rˣ) (hq : q ^ 4 = 1)
    {x y : ChekhovFock R q torusSide} (hx : x ∈ ChekhovFock.balanced q torusSide)
    (hy : y ∈ ChekhovFock.balanced q torusSide) : x * y = y * x := by
  refine mul_comm_of_mem_balanced q torusSide (fun e => ?_) hq hx hy
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The ideal triangle, whose edges are sides only once: its balanced subalgebra is not
commutative unless `q ^ 2 = 1`, so `q ^ 4 = 1` does not suffice there. -/
theorem triangle_balanced_not_comm (q : Rˣ) (hq : q ^ 2 ≠ 1) :
    ∃ x ∈ ChekhovFock.balanced (R := R) q triSide, ∃ y ∈ ChekhovFock.balanced q triSide,
      x * y ≠ y * x := by
  have hk : (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ∈ Surface.balancedExponents triSide :=
    (by decide : ∀ f : Unit, Even _)
  have hl : (Pi.single 0 1 + Pi.single 2 1 : Fin 3 → ℤ) ∈ Surface.balancedExponents triSide :=
    (by decide : ∀ f : Unit, Even _)
  have hσ : Surface.edgeForm triSide (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ)
      (Pi.single 0 1 + Pi.single 2 1) = 1 := by
    rw [Surface.edgeForm_apply]
    decide
  refine ⟨_, ChekhovFock.monomial_mem_balanced q triSide hk, _,
    ChekhovFock.monomial_mem_balanced q triSide hl, fun h => hq ?_⟩
  have hrel := ChekhovFock.monomial_mul_comm (R := R) q triSide
    (Pi.single 0 1 + Pi.single 1 1) (Pi.single 0 1 + Pi.single 2 1)
  rw [hσ, mul_one, zpow_ofNat, h] at hrel
  have hx : IsUnit (ChekhovFock.monomial (R := R) q triSide (Pi.single 0 1 + Pi.single 2 1) *
      ChekhovFock.monomial q triSide (Pi.single 0 1 + Pi.single 1 1)) :=
    (ChekhovFock.isUnit_monomial q triSide _).mul (ChekhovFock.isUnit_monomial q triSide _)
  have h1 : algebraMap R (ChekhovFock R q triSide) ((q ^ 2 : Rˣ) : R) =
      algebraMap R (ChekhovFock R q triSide) ((1 : Rˣ) : R) := by
    rw [Units.val_one, map_one]
    apply hx.mul_right_cancel
    rw [one_mul, ← Algebra.smul_def]
    exact hrel.symm
  exact Units.ext (QuantumTorus.algebraMap_injective h1)

/-! ### The embedding of the algebra with parameter `q ^ 4` -/

/-- The embedding sends the generator of an edge to the square of the generator of that edge. -/
theorem squareHom_gen [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i : E) :
    ChekhovFock.squareHom q side (ChekhovFock.gen (R := R) (q ^ 4) side i) =
      (ChekhovFock.gen q side i : ChekhovFock R q side) ^ 2 :=
  ChekhovFock.squareHom_gen q side i

/-- The embedding is injective. -/
theorem squareHom_injective (q : Rˣ) (side : F → Fin 3 → E) :
    Function.Injective (ChekhovFock.squareHom (R := R) q side) :=
  ChekhovFock.squareHom_injective q side

/-- With finitely many edges, the image of the embedding is the subalgebra generated by the
squares of the generators and of their inverses. -/
theorem range_squareHom_eq_adjoin [DecidableEq E] [Finite E] (q : Rˣ) (side : F → Fin 3 → E) :
    (ChekhovFock.squareHom (R := R) q side).range =
      Algebra.adjoin R
        (Set.range (fun i => (ChekhovFock.gen q side i : ChekhovFock R q side) ^ 2) ∪
          Set.range fun i => (((ChekhovFock.gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) :
            ChekhovFock R q side) ^ 2) :=
  ChekhovFock.range_squareHom_eq_adjoin q side

/-- The image of the embedding is spanned by the monomials with even exponents. -/
theorem mem_range_squareHom_iff (q : Rˣ) (side : F → Fin 3 → E) (x : ChekhovFock R q side) :
    x ∈ (ChekhovFock.squareHom (R := R) q side).range ↔
      x ∈ Submodule.span R
        (Set.range fun k : E → ℤ => ChekhovFock.monomial (R := R) q side (2 • k)) :=
  ChekhovFock.mem_range_squareHom_iff q side

/-- The image of the embedding lies in the balanced subalgebra. -/
theorem range_squareHom_le_balanced (q : Rˣ) (side : F → Fin 3 → E) :
    (ChekhovFock.squareHom (R := R) q side).range ≤ ChekhovFock.balanced q side :=
  ChekhovFock.range_squareHom_le_balanced q side

/-- In the triangle algebra the balanced monomial `[Z 0 * Z 1]` is not in the image of the
embedding: the image is smaller than the balanced subalgebra. -/
theorem triangle_monomial_notMem_range_squareHom [Nontrivial R] (q : Rˣ) :
    ChekhovFock.monomial (R := R) q triSide (Pi.single 0 1 + Pi.single 1 1) ∉
      (ChekhovFock.squareHom (R := R) q triSide).range := by
  have hrange : (Set.range fun k : Fin 3 → ℤ => ChekhovFock.monomial (R := R) q triSide (2 • k)) =
      ChekhovFock.monomial (R := R) q triSide '' Set.range fun k : Fin 3 → ℤ => 2 • k :=
    Set.range_comp (ChekhovFock.monomial (R := R) q triSide) fun k : Fin 3 → ℤ => 2 • k
  rw [ChekhovFock.mem_range_squareHom_iff, hrange, ChekhovFock.monomial_mem_span_image_iff]
  rintro ⟨k, hk⟩
  have h0 := congrFun hk 0
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.add_apply, Pi.single_eq_same] at h0
  rw [Pi.single_eq_of_ne (by decide)] at h0
  omega

/-- The embedding induces an inclusion of the fraction division algebras: over a domain there is
an injective homomorphism from the skew field of fractions of the algebra with parameter `q ^ 4`
to that of the algebra with parameter `q` which extends the embedding. -/
theorem exists_injective_fractionField_squareHom [IsDomain R] (q : Rˣ) (side : F → Fin 3 → E) :
    ∃ Φ : QuantumTorus.FractionField R (q ^ 4) (Surface.edgeForm side) →ₐ[R]
        QuantumTorus.FractionField R q (Surface.edgeForm side),
      Function.Injective Φ ∧ ∀ P : ChekhovFock R (q ^ 4) side,
        Φ (QuantumTorus.toFractionField (q ^ 4) (Surface.edgeForm side) P) =
          QuantumTorus.toFractionField q (Surface.edgeForm side) (ChekhovFock.squareHom q side P) :=
  ⟨QuantumTorus.FractionField.map (ChekhovFock.squareHom q side)
      (ChekhovFock.squareHom_injective q side),
    QuantumTorus.FractionField.map_injective _ _,
    fun P => QuantumTorus.FractionField.map_toFractionField _ _ P⟩

/-- The embedding respects the Weyl quantum ordering: it sends the monomial with exponent `k` of
the algebra with parameter `q ^ 4` to the monomial with exponent `2 • k`. -/
theorem squareHom_monomial (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    ChekhovFock.squareHom q side (ChekhovFock.monomial (R := R) (q ^ 4) side k) =
      ChekhovFock.monomial q side (2 • k) :=
  ChekhovFock.squareHom_monomial q side k

/-- The embedding sends the inverse of the generator of an edge to the square of the inverse of
the generator of that edge. -/
theorem squareHom_gen_inv [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i : E) :
    ChekhovFock.squareHom q side
        (((ChekhovFock.gen (R := R) (q ^ 4) side i)⁻¹ : (ChekhovFock R (q ^ 4) side)ˣ) :
          ChekhovFock R (q ^ 4) side) =
      (((ChekhovFock.gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) ^ 2 :=
  ChekhovFock.squareHom_gen_inv q side i

/-! ### Orientation -/

section Orientation

open scoped Manifold ContDiff

/-- One triangle with its sides listed clockwise: the side `k` of this labelling is the side
`-k` of the ideal triangle `triSide`. -/
def clockSide : Unit → Fin 3 → Fin 3 := fun _ k => -k

/-- The thrice-punctured sphere: two triangles with the same three edges, which the second
triangle carries in the opposite cyclic order. -/
def sphereSide : Fin 2 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1]]

/-- The triangle algebra in the numbering of the sources. Let `c` number the sides of the ideal
triangle clockwise, `c (j + 1) = c j - 1`, and put `X j = Z (c j)`. Then
`X j * X (j + 1) = q ^ 2 • (X (j + 1) * X j)` for the three `j`: the relations
`X₁ X₂ = q² X₂ X₁`, `X₂ X₃ = q² X₃ X₂` and `X₃ X₁ = q² X₁ X₃`. -/
theorem triangle_clockwise_gen_mul_gen (q : Rˣ) (c : Fin 3 → Fin 3)
    (hc : ∀ j, c (j + 1) = c j - 1) (j : Fin 3) :
    (ChekhovFock.gen q triSide (c j) : ChekhovFock R q triSide) *
        ChekhovFock.gen q triSide (c (j + 1)) =
      ((q ^ 2 : Rˣ) : R) •
        ((ChekhovFock.gen q triSide (c (j + 1)) : ChekhovFock R q triSide) *
          ChekhovFock.gen q triSide (c j)) := by
  have h := triangle_gen_mul_gen (R := R) q (c (j + 1))
  rw [hc j, sub_add_cancel] at h
  rw [hc j]
  exact h

/-- One triangle with three different edges: the generators of two consecutive sides satisfy
`Z (side (k + 1)) * Z (side k) = q ^ 2 • (Z (side k) * Z (side (k + 1)))`, whatever the names
of the edges. -/
theorem gen_mul_gen_of_injective [DecidableEq E] (side : Unit → Fin 3 → E)
    (hinj : Function.Injective (side ())) (q : Rˣ) (k : Fin 3) :
    (ChekhovFock.gen q side (side () (k + 1)) : ChekhovFock R q side) *
        ChekhovFock.gen q side (side () k) =
      ((q ^ 2 : Rˣ) : R) •
        ((ChekhovFock.gen q side (side () k) : ChekhovFock R q side) *
          ChekhovFock.gen q side (side () (k + 1))) := by
  have h : Surface.edgeForm side (Pi.single (side () (k + 1)) 1) (Pi.single (side () k) 1) =
      1 := by
    rw [Surface.edgeForm_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.single_apply, hinj.eq_iff,
      PUnit.default_eq_unit]
    revert k
    decide
  rw [ChekhovFock.gen_mul_gen, h]
  rfl

/-- An oriented triangle. Let the ideal triangulation `T` of a surface with the orientation `o`
have one face, with three different edges, and let it be smooth for `o`: the vertices `0, 1, 2`
of the face follow each other counterclockwise for `o`. Then `T` is not smooth for the opposite
orientation, and for every clockwise numbering `c` of the sides, `c (j + 1) = c j - 1`, the
generators `X j = Z (T.side () (c j))` satisfy `X j * X (j + 1) = q ^ 2 • (X (j + 1) * X j)`:
the relations of the triangle algebra, whose sides are numbered clockwise. -/
theorem isSmooth_triangle_clockwise_gen_mul_gen [DecidableEq E] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (T : Surface.IdealTriangulation S Unit E)
    (hT : T.IsSmooth (𝓡∂ 2) o) (hinj : Function.Injective (T.side ())) (q : Rˣ)
    (c : Fin 3 → Fin 3) (hc : ∀ j, c (j + 1) = c j - 1) (j : Fin 3) :
    ¬ T.IsSmooth (𝓡∂ 2) (-o) ∧
      (ChekhovFock.gen q T.side (T.side () (c j)) : ChekhovFock R q T.side) *
          ChekhovFock.gen q T.side (T.side () (c (j + 1))) =
        ((q ^ 2 : Rˣ) : R) •
          ((ChekhovFock.gen q T.side (T.side () (c (j + 1))) : ChekhovFock R q T.side) *
            ChekhovFock.gen q T.side (T.side () (c j))) := by
  refine ⟨Surface.IdealTriangulationSmoothSanity.not_isSmooth_neg hT, ?_⟩
  have h := gen_mul_gen_of_injective (R := R) T.side hinj q (c (j + 1))
  rw [hc j, sub_add_cancel] at h
  rw [hc j]
  exact h

/-- Such an oriented triangle exists: there are a surface with an orientation `o` and an ideal
triangulation of it by one face with three edges which is smooth for `o` and not for `-o`, and
the generators of its sides, numbered clockwise, satisfy
`X j * X (j + 1) = q ^ 2 • (X (j + 1) * X j)`. -/
theorem exists_isSmooth_triangle_clockwise_gen_mul_gen (q : Rˣ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : Surface.IdealTriangulation S Unit (Fin 3)),
      T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) ∧
        ∀ c : Fin 3 → Fin 3, (∀ j, c (j + 1) = c j - 1) → ∀ j,
          (ChekhovFock.gen q T.side (T.side () (c j)) : ChekhovFock R q T.side) *
              ChekhovFock.gen q T.side (T.side () (c (j + 1))) =
            ((q ^ 2 : Rˣ) : R) •
              ((ChekhovFock.gen q T.side (T.side () (c (j + 1))) : ChekhovFock R q T.side) *
                ChekhovFock.gen q T.side (T.side () (c j))) := by
  obtain ⟨S, i1, i2, i3, o, T, hside, hT, hT'⟩ :=
    Surface.IdealTriangulationSmoothSanity.exists_isSmooth_triangle
  have hinj : Function.Injective (T.side ()) := by
    rw [hside]
    exact fun _ _ h => h
  exact ⟨S, i1, i2, i3, o, T, hT, hT', fun c hc j =>
    (isSmooth_triangle_clockwise_gen_mul_gen o T hT hinj q c hc j).2⟩

/-- The once-punctured torus as an oriented surface: there are a surface with an orientation
`o` and an ideal triangulation of it by two faces with the same three edges in the same cyclic
order which is smooth for `o` and not for `-o`, and its generators satisfy
`Z (k + 1) * Z k = q ^ 4 • (Z k * Z (k + 1))`. -/
theorem exists_isSmooth_torus_gen_mul_gen (q : Rˣ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : Surface.IdealTriangulation S (Fin 2) (Fin 3)),
      T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) ∧ (∀ f k, T.side f k = k) ∧
        ∀ k : Fin 3,
          (ChekhovFock.gen q T.side (k + 1) : ChekhovFock R q T.side) * ChekhovFock.gen q T.side k =
            ((q ^ 4 : Rˣ) : R) •
              ((ChekhovFock.gen q T.side k : ChekhovFock R q T.side) *
                ChekhovFock.gen q T.side (k + 1)) := by
  obtain ⟨S, i1, i2, i3, o, T, hside, hT, hT'⟩ :=
    Surface.IdealTriangulationSmoothSanity.exists_isSmooth_puncturedTorus
  refine ⟨S, i1, i2, i3, o, T, hT, hT', fun f k => ?_, fun k => ?_⟩
  · rw [hside]
    revert f k
    decide
  · have h : Surface.edgeForm T.side (Pi.single (k + 1) 1) (Pi.single k 1) = 2 := by
      rw [hside, Surface.edgeForm_apply]
      revert k
      decide
    rw [ChekhovFock.gen_mul_gen, h]
    rfl

/-- The thrice-punctured sphere: every two edges bound one corner in each order, and the
generators commute for every `q`. -/
theorem sphere_gen_commute (q : Rˣ) (i j : Fin 3) :
    (ChekhovFock.gen q sphereSide i : ChekhovFock R q sphereSide) *
        ChekhovFock.gen q sphereSide j =
      (ChekhovFock.gen q sphereSide j : ChekhovFock R q sphereSide) *
        ChekhovFock.gen q sphereSide i := by
  have h : Surface.edgeForm sphereSide (Pi.single i 1) (Pi.single j 1) = 0 := by
    rw [Surface.edgeForm_apply]
    revert i j
    decide
  rw [ChekhovFock.gen_mul_gen, h, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- The thrice-punctured sphere as an oriented surface: there are a surface with an orientation
`o` and an ideal triangulation of it by two faces with the same three edges in opposite cyclic
orders which is smooth for `o` and not for `-o`, and all its generators commute, for
every `q`. -/
theorem exists_isSmooth_sphere_gen_commute (q : Rˣ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : Surface.IdealTriangulation S (Fin 2) (Fin 3)),
      T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) ∧ T.side = sphereSide ∧
        ∀ i j : Fin 3,
          (ChekhovFock.gen q T.side i : ChekhovFock R q T.side) * ChekhovFock.gen q T.side j =
            (ChekhovFock.gen q T.side j : ChekhovFock R q T.side) * ChekhovFock.gen q T.side i := by
  obtain ⟨S, i1, i2, i3, o, T, hside, hT, hT'⟩ :=
    Surface.IdealTriangulationSmoothSanity.exists_isSmooth_puncturedSphere
  refine ⟨S, i1, i2, i3, o, T, hT, hT', hside, fun i j => ?_⟩
  have h : Surface.edgeForm T.side (Pi.single i 1) (Pi.single j 1) = 0 := by
    rw [hside, Surface.edgeForm_apply]
    revert i j
    decide
  rw [ChekhovFock.gen_mul_gen, h, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- Listing the sides of the triangle clockwise gives the relations with the inverse power of
`q`: `Z (k + 1) * Z k = q ^ (-2) • (Z k * Z (k + 1))`. -/
theorem clockSide_gen_mul_gen (q : Rˣ) (k : Fin 3) :
    (ChekhovFock.gen q clockSide (k + 1) : ChekhovFock R q clockSide) *
        ChekhovFock.gen q clockSide k =
      ((q ^ (-2 : ℤ) : Rˣ) : R) •
        ((ChekhovFock.gen q clockSide k : ChekhovFock R q clockSide) *
          ChekhovFock.gen q clockSide (k + 1)) := by
  have h : Surface.edgeForm clockSide (Pi.single (k + 1) 1) (Pi.single k 1) = -1 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  rw [ChekhovFock.gen_mul_gen, h]
  rfl

/-- The orientation matters: an isomorphism from the algebra of the triangle listed clockwise to
the algebra of the triangle listed counterclockwise that matches the generators of the three
edges exists only when `q ^ 4 = 1`. -/
theorem clockSide_algEquiv_gen (q : Rˣ)
    (φ : ChekhovFock R q clockSide ≃ₐ[R] ChekhovFock R q triSide)
    (hφ : ∀ i, φ (ChekhovFock.gen q clockSide i) = ChekhovFock.gen q triSide i) :
    q ^ 4 = 1 := by
  have h1 := congrArg φ (clockSide_gen_mul_gen (R := R) q 0)
  rw [map_smul, map_mul, map_mul, hφ, hφ, triangle_gen_mul_gen] at h1
  have hx : IsUnit ((ChekhovFock.gen q triSide 0 : ChekhovFock R q triSide) *
      ChekhovFock.gen q triSide (0 + 1)) :=
    (ChekhovFock.gen q triSide 0 * ChekhovFock.gen q triSide (0 + 1)).isUnit
  have h2 : algebraMap R (ChekhovFock R q triSide) ((q ^ 2 : Rˣ) : R) =
      algebraMap R (ChekhovFock R q triSide) ((q ^ (-2 : ℤ) : Rˣ) : R) := by
    apply hx.mul_right_cancel
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact h1
  have h3 : q ^ 2 = q ^ (-2 : ℤ) := Units.ext (QuantumTorus.algebraMap_injective h2)
  have h4 : q ^ 4 = q ^ 2 * q ^ 2 := by rw [← pow_add]
  rw [h4]
  nth_rewrite 2 [h3]
  rw [← zpow_natCast q 2, ← zpow_add]
  norm_num

/-- Reversing the orientation inverts the parameter: the algebra of a labelling with the sides
of every triangle listed in the opposite sense is the algebra of the labelling itself with
`q⁻¹` in place of `q`, by an isomorphism that matches the monomials, hence the generators. -/
theorem exists_algEquiv_reverse (q : Rˣ) (side : F → Fin 3 → E) :
    ∃ φ : ChekhovFock R q (fun f k => side f (-k)) ≃ₐ[R] ChekhovFock R q⁻¹ side,
      ∀ k : E → ℤ, φ (ChekhovFock.monomial q (fun f k => side f (-k)) k) =
        ChekhovFock.monomial q⁻¹ side k := by
  have hrev : ∀ a b : E → ℤ, Surface.edgeForm (fun f k => side f (-k)) a b =
      -Surface.edgeForm side a b := Surface.EdgeFormSanity.edgeForm_reverse side
  let f : ChekhovFock R q (fun f k => side f (-k)) →ₐ[R] ChekhovFock R q⁻¹ side :=
    QuantumTorus.lift (fun k => QuantumTorus.e q⁻¹ (Surface.edgeForm side) k)
      (fun a b => by rw [QuantumTorus.e_mul_e, hrev, zpow_neg, inv_zpow])
      QuantumTorus.e_zero
  let g : ChekhovFock R q⁻¹ side →ₐ[R] ChekhovFock R q (fun f k => side f (-k)) :=
    QuantumTorus.lift (fun k => QuantumTorus.e q (Surface.edgeForm fun f k => side f (-k)) k)
      (fun a b => by rw [QuantumTorus.e_mul_e, hrev, zpow_neg, inv_zpow])
      QuantumTorus.e_zero
  refine ⟨AlgEquiv.ofAlgHom f g (QuantumTorus.algHom_ext fun a => ?_)
    (QuantumTorus.algHom_ext fun a => ?_), fun k => ?_⟩
  · rw [AlgHom.comp_apply, QuantumTorus.lift_e, QuantumTorus.lift_e]
    rfl
  · rw [AlgHom.comp_apply, QuantumTorus.lift_e, QuantumTorus.lift_e]
    rfl
  · rw [ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e]
    exact QuantumTorus.lift_e _ _ _ k

/-- For an ideal triangulation, where every edge is a side at most twice, the generators of two
edges satisfy `Z i * Z j = q ^ (2 * σ) • (Z j * Z i)` with an exponent `σ` among
`-2, -1, 0, 1, 2`. -/
theorem idealTriangulation_gen_mul_gen_abs_le_two [DecidableEq E] {S : Type*}
    [TopologicalSpace S] (T : Surface.IdealTriangulation S F E) (q : Rˣ) (i j : E) :
    ∃ σ : ℤ, |σ| ≤ 2 ∧
      (ChekhovFock.gen q T.side i : ChekhovFock R q T.side) * ChekhovFock.gen q T.side j =
        ((q ^ (2 * σ) : Rˣ) : R) •
          ((ChekhovFock.gen q T.side j : ChekhovFock R q T.side) * ChekhovFock.gen q T.side i) :=
  ⟨_, Surface.EdgeFormSanity.abs_edgeForm_side_le_two T i j, ChekhovFock.gen_mul_gen q T.side i j⟩

end Orientation

end Skein.ChekhovFockSanity
