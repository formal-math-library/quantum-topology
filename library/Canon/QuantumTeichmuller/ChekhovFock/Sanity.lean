/-
Tests of the Chekhov–Fock algebra of an ideal triangulation given on the Farey set.
-/
import Canon.QuantumTeichmuller.ChekhovFock
import Canon.Lemmas.FareySet.Annulus
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.SurfaceQuotient
import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Canon.Lemmas.Surface.EdgeForm
import Canon.Skein.ChekhovFock
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests of the Chekhov–Fock algebra of an ideal triangulation

The examples are the triangle, whose three sides `0, 1, 2` are met in this order
counterclockwise, the square `0 1 2 3` cut by the diagonal from `0` to `2`, of index `4`, the
annulus with one marked point on each boundary circle, and the sphere with three punctures with
its triangulation by three edges and two faces.  For the triangle and the square the edge form
is computed, and it is the edge form of the table of the sides of the faces, so that the algebra
is the Chekhov–Fock algebra of that table.  On the triangle the generators satisfy
`X (k + 1) * X k = q ^ 2 • (X k * X (k + 1))`, in the algebra and in its fraction algebra, and
they do not commute unless `q ^ 2 = 1`.  On the annulus the generators of the two arcs commute
up to `q ^ 4`.  On the sphere with three punctures the adjacency matrix vanishes and the
generators commute.

In general the algebra is the one presented by the generators, their inverses and the relations
`X i * X j = q ^ (2 * σ i j) • (X j * X i)`; it is the Chekhov–Fock algebra of the table of the
sides of the surface glued from the triangulation; for `q = 1` it is the algebra of Laurent
polynomials; over a domain it is an Ore domain.  The fraction algebra consists of the fractions
`P * Q⁻¹`, it is determined by this and does not depend on the choices made in its construction,
and it carries the coordinate change of a diagonal exchange, which is computed on the square.
Re-indexing the edges permutes the generators, and a diagonal exchange inverts the scalars by
which the generator of the exchanged edge commutes with the others.
-/

namespace FareySet

namespace ChekhovFockSanity

open IdealTriangulation Polygon Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-! ### The edge form -/

/-- Value.  On the basis weights of two edges `i` and `j` the edge form is the entry `σ i j` of
the adjacency matrix. -/
theorem edgeForm_single_single (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.edgeForm (Pi.single i 1) (Pi.single j 1) = T.adjacency i j := by
  have h := Finset.sum_sum_mul_single_mul_single T.adjacency i j 1 1
  rw [mul_one, mul_one] at h
  exact h

omit [DecidableEq ι] in
/-- Property.  The edge form is antisymmetric. -/
theorem edgeForm_antisymm (T : IdealTriangulation G p cusp ι) (a b : ι → ℤ) :
    T.edgeForm a b = -T.edgeForm b a := by
  change ∑ i, ∑ j, T.adjacency i j * (a i * b j) = -∑ i, ∑ j, T.adjacency i j * (b i * a j)
  refine Finset.sum_comm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [adjacency]
  ring

/-- Value.  On the triangle the side `k + 1` comes first counterclockwise and the side `k`
second at their common vertex, and the edge form of their basis weights is `1`. -/
theorem triangle_edgeForm (k : Fin 3) :
    triangle.edgeForm (Pi.single (k + 1) 1) (Pi.single k 1) = 1 := by
  rw [edgeForm_single_single, triangle_adjacency, if_pos rfl]

/-- Value.  On the square `0 1 2 3` cut by the diagonal from `0` to `2`, of index `4`, the edge
form of a side and the diagonal is `1` for the sides `0` and `2` and `-1` for the sides `1` and
`3`. -/
theorem square_edgeForm_diagonal :
    (square true).edgeForm (Pi.single 0 1) (Pi.single 4 1) = 1 ∧
      (square true).edgeForm (Pi.single 2 1) (Pi.single 4 1) = 1 ∧
      (square true).edgeForm (Pi.single 1 1) (Pi.single 4 1) = -1 ∧
      (square true).edgeForm (Pi.single 3 1) (Pi.single 4 1) = -1 := by
  simp only [edgeForm_single_single, square_adjacency]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Value.  Two opposite sides of the square have no common corner: their edge form is `0`. -/
theorem square_edgeForm_opposite :
    (square true).edgeForm (Pi.single 0 1) (Pi.single 2 1) = 0 ∧
      (square true).edgeForm (Pi.single 1 1) (Pi.single 3 1) = 0 := by
  simp only [edgeForm_single_single, square_adjacency]
  exact ⟨rfl, rfl⟩

/-- The table of the sides of the one face of the triangle, read counterclockwise. -/
def triangleSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The table of the sides of the two faces `0 1 2` and `0 2 3` of the square cut by the
diagonal from `0` to `2`, each read counterclockwise. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 4], ![4, 2, 3]]

/-- Link.  The edge form of the triangle is the edge form of the table of the sides of its
face. -/
theorem triangle_edgeForm_eq_surface : triangle.edgeForm = Surface.edgeForm triangleSide := by
  refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
  rw [Surface.edgeForm_apply]
  change ∑ i, ∑ j, triangle.adjacency i j * (a i * b j) = _
  simp only [triangle_adjacency, triangleSide, Finset.univ_unique, Finset.sum_singleton,
    Fin.sum_univ_three]
  simp
  ring

/-- Link.  The edge form of the square cut by a diagonal is the edge form of the table of the
sides of its two faces. -/
theorem square_edgeForm_eq_surface : (square true).edgeForm = Surface.edgeForm squareSide := by
  refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
  rw [Surface.edgeForm_apply]
  change ∑ i, ∑ j, (square true).adjacency i j * (a i * b j) = _
  simp only [square_adjacency, squareSide, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_five]
  simp
  ring

/-! ### The algebra and its generators -/

section Algebra

variable {R : Type*} [CommRing R]

/-- Property.  The generators commute up to the powers of `q` given by the adjacency matrix:
`X i * X j = q ^ (2 * σ i j) • (X j * X i)`. -/
theorem gen_mul_gen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    ChekhovFock.gen q T i * ChekhovFock.gen q T j =
      ((q ^ (2 * T.adjacency i j) : Rˣ) : R) •
        (ChekhovFock.gen q T j * ChekhovFock.gen q T i) := by
  have h : T.adjacency i j - T.adjacency j i = 2 * T.adjacency i j := by
    simp only [adjacency]
    ring
  rw [← h, ← edgeForm_single_single, ← edgeForm_single_single]
  exact e_mul_e_comm _ _

/-- Property.  The generators are invertible. -/
theorem isUnit_gen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i : ι) :
    IsUnit (ChekhovFock.gen (R := R) q T i) :=
  isUnit_e _

/-- Property.  The relations with the exponent written as in the sources:
`X i * X j = q ^ (2 * (a i j - a j i)) • (X j * X i)`, where `a i j` is the number of corners of
faces in which the edge `i` comes first counterclockwise and the edge `j` second. -/
theorem gen_mul_gen_cornerCount (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    ChekhovFock.gen q T i * ChekhovFock.gen q T j =
      ((q ^ (2 * ((T.cornerCount i j : ℤ) - (T.cornerCount j i : ℤ))) : Rˣ) : R) •
        (ChekhovFock.gen q T j * ChekhovFock.gen q T i) :=
  gen_mul_gen T q i j

/-- Property.  The generators of two edges commute up to `q ^ (2 * n)` for an integer `n` among
`-2`, `-1`, `0`, `1`, `2`. -/
theorem exists_gen_mul_gen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    ∃ n : ℤ, -2 ≤ n ∧ n ≤ 2 ∧ ChekhovFock.gen q T i * ChekhovFock.gen q T j =
      ((q ^ (2 * n) : Rˣ) : R) • (ChekhovFock.gen q T j * ChekhovFock.gen q T i) := by
  have := T.isFareyAction
  exact ⟨T.adjacency i j, (T.adjacency_bounds i j).1, (T.adjacency_bounds i j).2,
    gen_mul_gen T q i j⟩

omit [DecidableEq ι] in
/-- Value.  When `q ^ 2 = 1`, in particular for `q = 1`, the Chekhov–Fock algebra is
commutative. -/
theorem mul_comm_of_sq_eq_one (T : IdealTriangulation G p cusp ι) (q : Rˣ) (hq : q ^ 2 = 1)
    (x y : T.ChekhovFock R q) : x * y = y * x := by
  refine mul_comm_of_symm (fun a b => ?_) x y
  rw [edgeForm_antisymm T b a, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← two_mul, zpow_mul,
    zpow_ofNat, hq, one_zpow]

omit [DecidableEq ι] in
/-- Value.  For `q = 1` the Chekhov–Fock algebra is the algebra of Laurent polynomials in the
generators: it is isomorphic to the group algebra of the lattice `ι → ℤ` of the exponents, the
monomial of exponents `k` being sent to the basis element of `k`. -/
theorem exists_algEquiv_addMonoidAlgebra (T : IdealTriangulation G p cusp ι) :
    ∃ φ : T.ChekhovFock R 1 ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ),
      ∀ k : ι → ℤ, φ (e 1 T.edgeForm k) = AddMonoidAlgebra.single k 1 := by
  let f : T.ChekhovFock R 1 →ₐ[R] AddMonoidAlgebra R (ι → ℤ) :=
    lift (fun a => AddMonoidAlgebra.single a (1 : R))
      (fun a b => by simp [AddMonoidAlgebra.single_mul_single])
      (by simp [AddMonoidAlgebra.one_def])
  have hf : ∀ k : ι → ℤ, f (e 1 T.edgeForm k) = AddMonoidAlgebra.single k 1 := fun k =>
    lift_e _ _ _ k
  let g : AddMonoidAlgebra R (ι → ℤ) →ₐ[R] T.ChekhovFock R 1 :=
    AddMonoidAlgebra.lift R (T.ChekhovFock R 1) (ι → ℤ)
      { toFun := fun a => e 1 T.edgeForm a.toAdd
        map_one' := e_zero
        map_mul' := fun a b => by
          rw [e_mul_e]
          simp }
  exact ⟨AlgEquiv.ofAlgHom f g
      (AddMonoidAlgebra.algHom_ext (fun a => by simp [f, g, hf]) (Subsingleton.elim _ _))
      (algHom_ext fun a => by simp [f, g, hf]), hf⟩

/-- Property.  The basis vector of the sum of the basis weights of two edges is the Weyl ordered
product of their generators: `q ^ (-σ i j) • (X i * X j)`. -/
theorem e_single_add_single (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    (e q T.edgeForm (Pi.single i 1 + Pi.single j 1) : T.ChekhovFock R q) =
      ((q ^ (-T.adjacency i j) : Rˣ) : R) • (ChekhovFock.gen q T i * ChekhovFock.gen q T j) := by
  rw [ChekhovFock.gen, ChekhovFock.gen, e_mul_e, edgeForm_single_single, smul_smul,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- Property.  Over a non-zero ring different edges have different generators. -/
theorem gen_injective [Nontrivial R] (T : IdealTriangulation G p cusp ι) (q : Rˣ) :
    Function.Injective (ChekhovFock.gen (R := R) q T) := by
  intro i j h
  have h' := congrFun (e_injective h) i
  rw [Pi.single_eq_same] at h'
  by_contra hij
  rw [Pi.single_eq_of_ne hij] at h'
  exact one_ne_zero h'

/-- Value.  On the triangle, whose sides `k` and `k + 1` are met in this order counterclockwise
around the triangle, `X (k + 1) * X k = q ^ 2 • (X k * X (k + 1))`. -/
theorem triangle_gen_mul_gen (q : Rˣ) (k : Fin 3) :
    ChekhovFock.gen q triangle (k + 1) * ChekhovFock.gen q triangle k =
      ((q ^ 2 : Rˣ) : R) • (ChekhovFock.gen q triangle k * ChekhovFock.gen q triangle (k + 1)) := by
  rw [gen_mul_gen, triangle_adjacency, if_pos rfl, mul_one]
  rfl

/-- Non-example.  The algebra of the triangle is not commutative when `q ^ 2 ≠ 1`: the
generators of two sides do not commute. -/
theorem triangle_gen_not_commute (q : Rˣ) (hq : q ^ 2 ≠ 1) :
    ChekhovFock.gen (R := R) q triangle 1 * ChekhovFock.gen q triangle 0 ≠
      ChekhovFock.gen q triangle 0 * ChekhovFock.gen q triangle 1 := by
  intro h
  have h1 : e q triangle.edgeForm (Pi.single 1 1) * e q triangle.edgeForm (Pi.single 0 1) =
      (1 : R) •
        (e q triangle.edgeForm (Pi.single 0 1) * e q triangle.edgeForm (Pi.single 1 1)) := by
    rw [one_smul]
    exact h
  have h2 := coe_zpow_eq_mul_of_e_mul_e_eq_smul h1
  rw [edgeForm_single_single, edgeForm_single_single, triangle_adjacency, triangle_adjacency,
    one_mul] at h2
  have h3 : q ^ (1 : ℤ) = q ^ (-1 : ℤ) := Units.ext h2
  rw [zpow_one, zpow_neg_one] at h3
  refine hq ?_
  rw [pow_two]
  nth_rewrite 1 [h3]
  exact inv_mul_cancel q

/-- Value.  On the square `0 1 2 3` cut by the diagonal from `0` to `2`, of index `4`, the
generator of the diagonal satisfies `X 0 * X 4 = q ^ 2 • (X 4 * X 0)` with the side `0` and
`X 1 * X 4 = q ^ (-2) • (X 4 * X 1)` with the side `1`, and the generators of the opposite
sides `0` and `2` commute. -/
theorem square_gen_mul_gen (q : Rˣ) :
    ChekhovFock.gen q (square true) 0 * ChekhovFock.gen q (square true) 4 =
        ((q ^ 2 : Rˣ) : R) •
          (ChekhovFock.gen q (square true) 4 * ChekhovFock.gen q (square true) 0) ∧
      ChekhovFock.gen q (square true) 1 * ChekhovFock.gen q (square true) 4 =
        (((q ^ 2)⁻¹ : Rˣ) : R) •
          (ChekhovFock.gen q (square true) 4 * ChekhovFock.gen q (square true) 1) ∧
      ChekhovFock.gen q (square true) 0 * ChekhovFock.gen q (square true) 2 =
        ChekhovFock.gen q (square true) 2 * ChekhovFock.gen q (square true) 0 := by
  have h04 : (square true).adjacency 0 4 = 1 := by rw [square_adjacency]; rfl
  have h14 : (square true).adjacency 1 4 = -1 := by rw [square_adjacency]; rfl
  have h02 : (square true).adjacency 0 2 = 0 := by rw [square_adjacency]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [gen_mul_gen, h04, mul_one]
    rfl
  · rw [gen_mul_gen, h14, mul_neg, mul_one, zpow_neg]
    rfl
  · rw [gen_mul_gen, h02, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- Value.  A diagonal exchange in the edge `i` inverts the scalars by which the generator of `i`
commutes with the others: in the algebra of the new triangulation
`X' h * X' i = q ^ (-2 * σ h i) • (X' i * X' h)`, with `σ` the adjacency matrix of the old one,
so that `q ^ 2` becomes `q ^ (-2)` and `q ^ 4` becomes `q ^ (-4)`. -/
theorem gen_mul_gen_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (q : Rˣ) (h : ι) :
    ChekhovFock.gen q T' h * ChekhovFock.gen q T' i =
      ((q ^ (-(2 * T.adjacency h i)) : Rˣ) : R) •
        (ChekhovFock.gen q T' i * ChekhovFock.gen q T' h) := by
  have := T.isFareyAction
  rw [gen_mul_gen, hf.adjacency_right, mul_neg]

/-- Value.  On the square `0 1 2 3` cut by the other diagonal, from `1` to `3`, the generator of
the diagonal satisfies `X 0 * X 4 = q ^ (-2) • (X 4 * X 0)` with the side `0`, where the square
cut by the diagonal from `0` to `2` has `q ^ 2`. -/
theorem square_flip_gen_mul_gen (q : Rˣ) :
    ChekhovFock.gen q (square false) 0 * ChekhovFock.gen q (square false) 4 =
      (((q ^ 2)⁻¹ : Rˣ) : R) •
        (ChekhovFock.gen q (square false) 4 * ChekhovFock.gen q (square false) 0) := by
  have h04 : (square true).adjacency 0 4 = 1 := by rw [square_adjacency]; rfl
  rw [gen_mul_gen_of_isFlip square_isFlip, h04, mul_one, zpow_neg]
  rfl

/-- Example.  On the annulus with one marked point on each boundary circle, triangulated by the
arcs of winding numbers `k` and `k + 1`, of indices `2` and `3`, the two arcs are adjacent in two
corners, in the same order, and their generators satisfy `X 3 * X 2 = q ^ 4 • (X 2 * X 3)`. -/
theorem annulus_gen_mul_gen (q : Rˣ) (k : ℤ) :
    ChekhovFock.gen q (Annulus.tri k true) 3 * ChekhovFock.gen q (Annulus.tri k true) 2 =
      ((q ^ 4 : Rˣ) : R) •
        (ChekhovFock.gen q (Annulus.tri k true) 2 * ChekhovFock.gen q (Annulus.tri k true) 3) := by
  have h : (Annulus.tri k true).adjacency 3 2 = 2 := Annulus.adjacency_spokes k true
  rw [gen_mul_gen, h]
  rfl

/-- Example.  On the sphere with three punctures, with its triangulation by three edges and two
faces, every pair of different edges meets in two corners, once in each order: the adjacency
matrix vanishes, and any two generators of the Chekhov–Fock algebra commute. -/
theorem thricePuncturedSphere_gen_mul_gen (q : Rˣ) (i j : Fin 3) :
    ChekhovFock.gen (R := R) q Modular.thricePuncturedSphere i *
        ChekhovFock.gen q Modular.thricePuncturedSphere j =
      ChekhovFock.gen q Modular.thricePuncturedSphere j *
        ChekhovFock.gen q Modular.thricePuncturedSphere i := by
  rw [gen_mul_gen, Modular.adjacency_thricePuncturedSphere, mul_zero, zpow_zero, Units.val_one,
    one_smul]

/-- Link.  When the edge form of a triangulation is the edge form of a table of the sides of
faces, its Chekhov–Fock algebra is the Chekhov–Fock algebra of that table, generator by
generator. -/
theorem exists_algEquiv_skein {F : Type*} [Fintype F] (T : IdealTriangulation G p cusp ι)
    (side : F → Fin 3 → ι) (h : T.edgeForm = Surface.edgeForm side) (q : Rˣ) :
    ∃ φ : T.ChekhovFock R q ≃ₐ[R] Skein.ChekhovFock R q side,
      ∀ i, φ (ChekhovFock.gen q T i) =
        ((Skein.ChekhovFock.gen q side i : (Skein.ChekhovFock R q side)ˣ) :
          Skein.ChekhovFock R q side) := by
  change ∃ φ : Skein.QuantumTorus R q T.edgeForm ≃ₐ[R]
      Skein.QuantumTorus R q (Surface.edgeForm side),
    ∀ i, φ (e q T.edgeForm (Pi.single i 1)) = e q (Surface.edgeForm side) (Pi.single i 1)
  rw [h]
  exact ⟨AlgEquiv.refl, fun i => rfl⟩

/-- Link.  The edge form of an ideal triangulation is the edge form of a table of the sides of
faces as soon as the two have the same matrix. -/
theorem edgeForm_eq_surface_of_adjacency {F : Type*} [Fintype F] (T : IdealTriangulation G p cusp ι)
    (side : F → Fin 3 → ι)
    (h : ∀ i j, T.adjacency i j = Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) :
    T.edgeForm = Surface.edgeForm side := by
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  refine AddMonoidHom.functions_ext _ _ _ fun j y => ?_
  rw [Skein.ChekhovFock.edgeForm_single_single, ← h]
  exact (Finset.sum_sum_mul_single_mul_single T.adjacency i j x y).trans (by ring)

/-- Link.  An ideal triangulation with finitely many edges covers the ideal triangulation of the
surface glued from finitely many triangles along a table of their sides, and its Chekhov–Fock
algebra is the Chekhov–Fock algebra of that table, generator by generator. -/
theorem exists_surface_algEquiv_skein (T : IdealTriangulation G p cusp ι) (q : Rˣ) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (φ : T.ChekhovFock R q ≃ₐ[R] Skein.ChekhovFock R q side),
      T₀.side = side ∧ ∀ i, φ (ChekhovFock.gen q T i) =
        ((Skein.ChekhovFock.gen q side i : (Skein.ChekhovFock R q side)ˣ) :
          Skein.ChekhovFock R q side) := by
  have := T.isFareyAction
  obtain ⟨n, side, T₀, -, hside, hadj, -⟩ := T.exists_surface_lift
  obtain ⟨φ, hφ⟩ := exists_algEquiv_skein (R := R) T side
    (edgeForm_eq_surface_of_adjacency T side hadj) q
  exact ⟨n, side, T₀, φ, hside, hφ⟩

/-- Property.  The presentation of the algebra: for units `u i` of an `R`-algebra `B` with
`u i * u j = q ^ (2 * σ i j) • (u j * u i)` there is exactly one algebra map from the
Chekhov–Fock algebra to `B` that sends the generator of every edge `i` to `u i`.  So the algebra
is the one defined by the generators `X i`, their inverses and the relations
`X i * X j = q ^ (2 * σ i j) • (X j * X i)`. -/
theorem existsUnique_algHom_gen (T : IdealTriangulation G p cusp ι) (q : Rˣ) {B : Type*} [Ring B]
    [Algebra R B] (u : ι → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * T.adjacency i j) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : T.ChekhovFock R q →ₐ[R] B, ∀ i, φ (ChekhovFock.gen q T i) = u i := by
  have := T.isFareyAction
  obtain ⟨n, side, -, -, -, hadj, -⟩ := T.exists_surface_lift
  have h := edgeForm_eq_surface_of_adjacency T side hadj
  change ∃! φ : Skein.QuantumTorus R q T.edgeForm →ₐ[R] B,
    ∀ i, φ (e q T.edgeForm (Pi.single i 1)) = u i
  rw [h]
  exact Skein.ChekhovFock.existsUnique_algHom_gen q side u fun i j => by
    rw [← hadj]
    exact hu i j

/-- Property.  The algebra with parameter `p ^ 4` embeds in the algebra with parameter `p`: there
is an injective algebra map sending the generator of every edge to the square of the generator
of the same edge. -/
theorem exists_injective_algHom_gen_sq (T : IdealTriangulation G p cusp ι) (p : Rˣ) :
    ∃ φ : T.ChekhovFock R (p ^ 4) →ₐ[R] T.ChekhovFock R p, Function.Injective φ ∧
      ∀ i, φ (ChekhovFock.gen (p ^ 4) T i) = ChekhovFock.gen p T i ^ 2 := by
  have := T.isFareyAction
  obtain ⟨n, side, -, -, -, hadj, -⟩ := T.exists_surface_lift
  have h := edgeForm_eq_surface_of_adjacency T side hadj
  change ∃ φ : Skein.QuantumTorus R (p ^ 4) T.edgeForm →ₐ[R] Skein.QuantumTorus R p T.edgeForm,
    Function.Injective φ ∧
      ∀ i, φ (e (p ^ 4) T.edgeForm (Pi.single i 1)) = e p T.edgeForm (Pi.single i 1) ^ 2
  rw [h]
  exact ⟨Skein.ChekhovFock.squareHom p side, Skein.ChekhovFock.squareHom_injective p side,
    fun i => Skein.ChekhovFock.squareHom_gen p side i⟩

/-- Property.  Re-indexing the edges does not change the algebra: for a permutation `α` of the
indices there is an isomorphism from the Chekhov–Fock algebra of `T.reindex α`, whose edge `i`
is the edge `α i` of `T`, to that of `T` that sends the generator `X i` to the generator
`X (α i)`. -/
theorem exists_algEquiv_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (q : Rˣ) :
    ∃ Φ : (T.reindex α).ChekhovFock R q ≃ₐ[R] T.ChekhovFock R q,
      ∀ i, Φ (ChekhovFock.gen q (T.reindex α) i) = ChekhovFock.gen q T (α i) := by
  refine ⟨AlgEquiv.ofAlgHom (map (q := q) (reindexMap α) (T.edgeForm_reindexMap α))
    (map (q := q) (reindexMap α.symm) (T.edgeForm_reindex_reindexMap_symm α))
    (algHom_ext fun x => ?_) (algHom_ext fun x => ?_), fun i => ?_⟩
  · rw [AlgHom.comp_apply, map_e, map_e, AlgHom.id_apply]
    congr 1
    ext j
    rw [reindexMap_apply, reindexMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  · rw [AlgHom.comp_apply, map_e, map_e, AlgHom.id_apply]
    congr 1
    ext j
    rw [reindexMap_apply, reindexMap_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  · rw [AlgEquiv.ofAlgHom_apply, ChekhovFock.gen, map_e, reindexMap_single]
    rfl

/-- Link.  The Chekhov–Fock algebra of the triangle is the Chekhov–Fock algebra of the table of
the sides of its one face, generator by generator. -/
theorem triangle_exists_algEquiv_skein (q : Rˣ) :
    ∃ φ : triangle.ChekhovFock R q ≃ₐ[R] Skein.ChekhovFock R q triangleSide,
      ∀ i, φ (ChekhovFock.gen q triangle i) =
        ((Skein.ChekhovFock.gen q triangleSide i : (Skein.ChekhovFock R q triangleSide)ˣ) :
          Skein.ChekhovFock R q triangleSide) :=
  exists_algEquiv_skein triangle triangleSide triangle_edgeForm_eq_surface q

/-- Link.  The Chekhov–Fock algebra of the square cut by a diagonal is the Chekhov–Fock algebra
of the table of the sides of its two faces, generator by generator. -/
theorem square_exists_algEquiv_skein (q : Rˣ) :
    ∃ φ : (square true).ChekhovFock R q ≃ₐ[R] Skein.ChekhovFock R q squareSide,
      ∀ i, φ (ChekhovFock.gen q (square true) i) =
        ((Skein.ChekhovFock.gen q squareSide i : (Skein.ChekhovFock R q squareSide)ˣ) :
          Skein.ChekhovFock R q squareSide) :=
  exists_algEquiv_skein (square true) squareSide square_edgeForm_eq_surface q

end Algebra

/-! ### The fraction algebra -/

section Fractions

variable {R : Type*} [CommRing R] [IsDomain R]

omit [DecidableEq ι] in
/-- Property.  Over a domain the Chekhov–Fock algebra has no zero divisors. -/
theorem mul_eq_zero_iff (T : IdealTriangulation G p cusp ι) (q : Rˣ) (x y : T.ChekhovFock R q) :
    x * y = 0 ↔ x = 0 ∨ y = 0 :=
  mul_eq_zero

omit [DecidableEq ι] in
/-- Property.  Over a domain the Chekhov–Fock algebra satisfies the Ore condition on both sides:
two non-zero elements have a non-zero common right multiple and a non-zero common left
multiple. -/
theorem exists_common_multiple (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    {a b : T.ChekhovFock R q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ u v : T.ChekhovFock R q, a * u = b * v ∧ a * u ≠ 0) ∧
      ∃ u v : T.ChekhovFock R q, u * a = v * b ∧ u * a ≠ 0 := by
  obtain ⟨u, v, hu, -, h⟩ := exists_right_common_multiple ha hb
  obtain ⟨u', v', hu', -, h'⟩ := exists_left_common_multiple ha hb
  exact ⟨⟨u, v, h, mul_ne_zero ha hu⟩, ⟨u', v', h', mul_ne_zero hu' ha⟩⟩

omit [DecidableEq ι] in
/-- Link.  The fraction algebra is the skew field of fractions of the quantum torus of the edge
form. -/
theorem fractionAlgebra_eq (T : IdealTriangulation G p cusp ι) (q : Rˣ) :
    T.FractionAlgebra R q = Skein.QuantumTorus.FractionField R q T.edgeForm :=
  rfl

/-- Property.  The generators of the fraction algebra commute up to the powers of `q` given by
the adjacency matrix: `X i * X j = q ^ (2 * σ i j) • (X j * X i)`. -/
theorem fractionGen_mul_fractionGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    T.fractionGen q i * T.fractionGen q j =
      ((q ^ (2 * T.adjacency i j) : Rˣ) : R) • (T.fractionGen q j * T.fractionGen q i) := by
  change toFractionField q T.edgeForm (ChekhovFock.gen q T i) *
      toFractionField q T.edgeForm (ChekhovFock.gen q T j) =
    ((q ^ (2 * T.adjacency i j) : Rˣ) : R) • (toFractionField q T.edgeForm
      (ChekhovFock.gen q T j) * toFractionField q T.edgeForm (ChekhovFock.gen q T i))
  rw [← map_mul, ← map_mul, ← map_smul, ← gen_mul_gen]

/-- Property.  The generators of the fraction algebra are not zero, hence invertible. -/
theorem fractionGen_ne_zero (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i : ι) :
    T.fractionGen (R := R) q i ≠ 0 :=
  toFractionField_ne_zero (e_ne_zero _)

omit [DecidableEq ι] in
/-- Property.  The Chekhov–Fock algebra embeds in its fraction algebra: two elements with the
same image are equal. -/
theorem injective_toFractionField (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (P Q : T.ChekhovFock R q)
    (h : (toFractionField q T.edgeForm P : T.FractionAlgebra R q) =
      toFractionField q T.edgeForm Q) : P = Q :=
  toFractionField_injective h

omit [DecidableEq ι] in
/-- Property.  Every element of the fraction algebra is a left fraction `Q⁻¹ * P` of two
elements of the Chekhov–Fock algebra. -/
theorem exists_eq_inv_mul (T : IdealTriangulation G p cusp ι) (q : Rˣ) (x : T.FractionAlgebra R q) :
    ∃ P Q : T.ChekhovFock R q, Q ≠ 0 ∧
      x = (toFractionField q T.edgeForm Q : T.FractionAlgebra R q)⁻¹ *
        (toFractionField q T.edgeForm P : T.FractionAlgebra R q) :=
  FractionField.exists_eq_inv_mul x

omit [DecidableEq ι] in
/-- Property.  Every element of the fraction algebra is a right fraction `P * Q⁻¹` of two
elements of the Chekhov–Fock algebra with `Q ≠ 0`. -/
theorem exists_eq_mul_inv (T : IdealTriangulation G p cusp ι) (q : Rˣ) (x : T.FractionAlgebra R q) :
    ∃ P Q : T.ChekhovFock R q, Q ≠ 0 ∧
      x = (toFractionField q T.edgeForm P : T.FractionAlgebra R q) *
        (toFractionField q T.edgeForm Q : T.FractionAlgebra R q)⁻¹ :=
  FractionField.exists_eq_mul_inv x

omit [DecidableEq ι] in
/-- Property.  Two right fractions `P₁ * Q₁⁻¹` and `P₂ * Q₂⁻¹` are equal in the fraction algebra
exactly when `P₁ * S₁ = P₂ * S₂` and `Q₁ * S₁ = Q₂ * S₂` for some non-zero `S₁` and `S₂`. -/
theorem mul_inv_eq_mul_inv_iff (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    {P₁ P₂ Q₁ Q₂ : T.ChekhovFock R q} (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) :
    (toFractionField q T.edgeForm P₁ : T.FractionAlgebra R q) *
          (toFractionField q T.edgeForm Q₁ : T.FractionAlgebra R q)⁻¹ =
        (toFractionField q T.edgeForm P₂ : T.FractionAlgebra R q) *
          (toFractionField q T.edgeForm Q₂ : T.FractionAlgebra R q)⁻¹ ↔
      ∃ S₁ S₂ : T.ChekhovFock R q, S₁ ≠ 0 ∧ S₂ ≠ 0 ∧ P₁ * S₁ = P₂ * S₂ ∧ Q₁ * S₁ = Q₂ * S₂ :=
  FractionField.mul_inv_eq_mul_inv_iff h₁ h₂

omit [DecidableEq ι] in
/-- Property.  The universal property of the fraction algebra: an injective algebra homomorphism
from the Chekhov–Fock algebra to a division algebra extends in exactly one way to the fraction
algebra. -/
theorem existsUnique_algHom_extending (T : IdealTriangulation G p cusp ι) (q : Rˣ) {D : Type*}
    [DivisionRing D] [Algebra R D] (f : T.ChekhovFock R q →ₐ[R] D) (hf : Function.Injective f) :
    ∃! φ : T.FractionAlgebra R q →ₐ[R] D, ∀ P, φ (toFractionField q T.edgeForm P) = f P :=
  ⟨FractionField.lift f hf, FractionField.lift_toFractionField f hf,
    fun φ hφ => FractionField.eq_lift f hf φ hφ⟩

omit [DecidableEq ι] in
/-- Property.  The fraction algebra is determined by its properties: a division algebra in which
the Chekhov–Fock algebra embeds and all of whose elements are fractions is isomorphic to it, by
an isomorphism that respects the embeddings. -/
theorem exists_algEquiv_of_fractions (T : IdealTriangulation G p cusp ι) (q : Rˣ) {D : Type*}
    [DivisionRing D] [Algebra R D] (j : T.ChekhovFock R q →ₐ[R] D) (hj : Function.Injective j)
    (hfrac : ∀ d : D, ∃ P Q : T.ChekhovFock R q, Q ≠ 0 ∧ d = (j Q)⁻¹ * j P) :
    ∃ Φ : T.FractionAlgebra R q ≃ₐ[R] D, ∀ P, Φ (toFractionField q T.edgeForm P) = j P :=
  ⟨AlgEquiv.ofBijective (FractionField.lift j hj)
      ⟨FractionField.lift_injective j hj, FractionField.lift_surjective j hj hfrac⟩,
    FractionField.lift_toFractionField j hj⟩

omit [DecidableEq ι] in
/-- Property.  The fraction algebra does not depend on the common multiples chosen in its
construction: the localization built from any Ore set structure on the non-zero-divisors of the
Chekhov–Fock algebra is isomorphic to it, by an isomorphism that respects the embeddings of the
Chekhov–Fock algebra. -/
theorem exists_algEquiv_of_oreSet (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (inst : OreLocalization.OreSet (nonZeroDivisors (T.ChekhovFock R q))) :
    ∃ Φ : @OreLocalization (T.ChekhovFock R q) _ (nonZeroDivisors (T.ChekhovFock R q)) inst
          (T.ChekhovFock R q) _ ≃ₐ[R] T.FractionAlgebra R q,
      ∀ P, Φ (@OreLocalization.numeratorHom _ _ _ inst P) = toFractionField q T.edgeForm P :=
  OreLocalization.exists_algEquiv_of_oreSet inst instOreSet

omit [DecidableEq ι] in
/-- Property.  The scalars of the fraction algebra are those of the Chekhov–Fock algebra. -/
theorem algebraMap_eq (T : IdealTriangulation G p cusp ι) (q : Rˣ) (r : R) :
    algebraMap R (T.FractionAlgebra R q) r =
      toFractionField q T.edgeForm (algebraMap R (T.ChekhovFock R q) r) :=
  ((toFractionField q T.edgeForm).commutes r).symm

/-- Property.  The image in the fraction algebra of the basis vector of the sum of the basis
weights of two edges is the Weyl ordered product `q ^ (-σ i j) • (X i * X j)` of their
generators. -/
theorem toFractionField_e_single_add_single (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    (toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1 + Pi.single j 1)) :
        T.FractionAlgebra R q) =
      ((q ^ (-T.adjacency i j) : Rˣ) : R) • (T.fractionGen q i * T.fractionGen q j) := by
  change _ = ((q ^ (-T.adjacency i j) : Rˣ) : R) • (toFractionField q T.edgeForm
      (ChekhovFock.gen q T i) * toFractionField q T.edgeForm (ChekhovFock.gen q T j))
  rw [← map_mul, ← map_smul, ← e_single_add_single]

/-- Value.  In the fraction algebra of the triangle the image of the basis vector of the sum of
the basis weights of the sides `1` and `0` is `q⁻¹ • (X 1 * X 0)`. -/
theorem triangle_toFractionField_e (q : Rˣ) :
    (toFractionField q triangle.edgeForm (e q triangle.edgeForm (Pi.single 1 1 + Pi.single 0 1)) :
        triangle.FractionAlgebra R q) =
      ((q⁻¹ : Rˣ) : R) • (triangle.fractionGen q 1 * triangle.fractionGen q 0) := by
  have h : triangle.adjacency 1 0 = 1 := by
    rw [triangle_adjacency]
    rfl
  rw [toFractionField_e_single_add_single, h, zpow_neg_one]

/-- Property.  The inverse of the generator of an edge is the image of the basis vector of the
opposite of its basis weight. -/
theorem inv_fractionGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i : ι) :
    (T.fractionGen q i)⁻¹ =
      (toFractionField q T.edgeForm (e q T.edgeForm (-Pi.single i 1)) : T.FractionAlgebra R q) := by
  have h := FractionField.inv_toFractionField_e (q := q) (ω := T.edgeForm) (Pi.single i 1)
  have h0 : T.edgeForm (Pi.single i 1) (Pi.single i 1) = 0 := by
    rw [edgeForm_single_single, adjacency, sub_self]
  rw [h0, zpow_zero, Units.val_one, one_smul] at h
  exact h

/-- Property.  The fraction algebra is generated, as a division algebra, by the generators of
the edges: a subalgebra that contains them and is stable under inversion is the whole fraction
algebra. -/
theorem eq_top_of_fractionGen_mem (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (S : Subalgebra R (T.FractionAlgebra R q)) (hX : ∀ i, T.fractionGen q i ∈ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : S = ⊤ := by
  have hcl : AddSubgroup.closure (Set.range fun i : ι => (Pi.single i 1 : ι → ℤ)) = ⊤ := by
    refine top_unique fun a _ => ?_
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have h : (Pi.single i (a i) : ι → ℤ) = a i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  refine FractionField.eq_top_of_inv_mem S (fun a => ?_) hinv
  refine FractionField.toFractionField_mem_of_closure S _ hcl ?_ _
  rintro _ ⟨i, rfl⟩
  refine ⟨hX i, ?_⟩
  have h := inv_fractionGen (R := R) T q i
  rw [← h]
  exact hinv _ (hX i)

/-- Value.  In the fraction algebra of the triangle,
`X (k + 1) * X k = q ^ 2 • (X k * X (k + 1))`. -/
theorem triangle_fractionGen_mul_fractionGen (q : Rˣ) (k : Fin 3) :
    triangle.fractionGen q (k + 1) * triangle.fractionGen q k =
      ((q ^ 2 : Rˣ) : R) • (triangle.fractionGen q k * triangle.fractionGen q (k + 1)) := by
  rw [fractionGen_mul_fractionGen, triangle_adjacency, if_pos rfl, mul_one]
  rfl

/-- Example.  In the fraction algebra of the sphere with three punctures any two generators
commute. -/
theorem thricePuncturedSphere_fractionGen_mul_fractionGen (q : Rˣ) (i j : Fin 3) :
    Modular.thricePuncturedSphere.fractionGen (R := R) q i *
        Modular.thricePuncturedSphere.fractionGen q j =
      Modular.thricePuncturedSphere.fractionGen q j *
        Modular.thricePuncturedSphere.fractionGen q i := by
  rw [fractionGen_mul_fractionGen, Modular.adjacency_thricePuncturedSphere, mul_zero, zpow_zero,
    Units.val_one, one_smul]

/-- Example.  In the fraction algebra of the annulus with one marked point on each boundary
circle the generators of the two arcs satisfy `X 3 * X 2 = q ^ 4 • (X 2 * X 3)`. -/
theorem annulus_fractionGen_mul_fractionGen (q : Rˣ) (k : ℤ) :
    (Annulus.tri k true).fractionGen q 3 * (Annulus.tri k true).fractionGen q 2 =
      ((q ^ 4 : Rˣ) : R) •
        ((Annulus.tri k true).fractionGen q 2 * (Annulus.tri k true).fractionGen q 3) := by
  have h : (Annulus.tri k true).adjacency 3 2 = 2 := Annulus.adjacency_spokes k true
  rw [fractionGen_mul_fractionGen, h]
  rfl

omit [DecidableEq ι] in
/-- Value.  When `q ^ 2 = 1`, in particular for `q = 1`, the fraction algebra is commutative. -/
theorem fractionAlgebra_mul_comm_of_sq_eq_one (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (hq : q ^ 2 = 1) (x y : T.FractionAlgebra R q) : x * y = y * x := by
  have hT : ∀ P Q : T.ChekhovFock R q, Commute
      (toFractionField q T.edgeForm P : T.FractionAlgebra R q) (toFractionField q T.edgeForm Q) :=
    fun P Q => show _ = _ by rw [← map_mul, ← map_mul, mul_comm_of_sq_eq_one T q hq]
  obtain ⟨P₁, Q₁, -, rfl⟩ := exists_eq_inv_mul T q x
  obtain ⟨P₂, Q₂, -, rfl⟩ := exists_eq_inv_mul T q y
  have h1 := (hT Q₁ Q₂).inv_left₀.inv_right₀
  have h2 := (hT Q₁ P₂).inv_left₀
  have h3 := (hT P₁ Q₂).inv_right₀
  exact ((h1.mul_right h2).mul_left (h3.mul_right (hT P₁ P₂))).eq

omit [DecidableEq ι] in
/-- Value.  For `q = 1` the fraction algebra is the field of rational fractions in the
generators: it is isomorphic to the field of fractions of the algebra of Laurent polynomials,
the group algebra of the lattice `ι → ℤ` of the exponents. -/
theorem exists_algEquiv_fractionRing (T : IdealTriangulation G p cusp ι) :
    ∃ Φ : T.FractionAlgebra R 1 ≃ₐ[R] FractionRing (AddMonoidAlgebra R (ι → ℤ)),
      ∀ k : ι → ℤ, Φ (toFractionField 1 T.edgeForm (e 1 T.edgeForm k)) =
        algebraMap (AddMonoidAlgebra R (ι → ℤ)) (FractionRing (AddMonoidAlgebra R (ι → ℤ)))
          (AddMonoidAlgebra.single k 1) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_addMonoidAlgebra (R := R) T
  let j : T.ChekhovFock R 1 →ₐ[R] FractionRing (AddMonoidAlgebra R (ι → ℤ)) :=
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (ι → ℤ))
      (FractionRing (AddMonoidAlgebra R (ι → ℤ)))).comp (φ : _ →ₐ[R] AddMonoidAlgebra R (ι → ℤ))
  have hj : Function.Injective j :=
    (IsFractionRing.injective (AddMonoidAlgebra R (ι → ℤ))
      (FractionRing (AddMonoidAlgebra R (ι → ℤ)))).comp φ.injective
  have hfrac : ∀ d : FractionRing (AddMonoidAlgebra R (ι → ℤ)),
      ∃ P Q : T.ChekhovFock R 1, Q ≠ 0 ∧ d = (j Q)⁻¹ * j P := by
    intro d
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra R (ι → ℤ)) d
    refine ⟨φ.symm a, φ.symm s, ?_, ?_⟩
    · intro h0
      rw [EmbeddingLike.map_eq_zero_iff] at h0
      exact nonZeroDivisors.ne_zero hs h0
    · simp [j, div_eq_inv_mul]
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_of_fractions T 1 j hj hfrac
  exact ⟨Φ, fun k => by rw [hΦ]; simp [j, hφ]⟩

/-- Property.  The fraction algebra with parameter `p ^ 4` embeds in the fraction algebra with
parameter `p`: there is an injective algebra map sending the generator of every edge to the
square of the generator of the same edge. -/
theorem exists_injective_algHom_fractionGen_sq (T : IdealTriangulation G p cusp ι) (p : Rˣ) :
    ∃ Φ : T.FractionAlgebra R (p ^ 4) →ₐ[R] T.FractionAlgebra R p, Function.Injective Φ ∧
      ∀ i, Φ (T.fractionGen (p ^ 4) i) = T.fractionGen p i ^ 2 := by
  obtain ⟨φ, hφ, hgen⟩ := exists_injective_algHom_gen_sq (R := R) T p
  refine ⟨FractionField.map φ hφ, FractionField.map_injective φ hφ, fun i => ?_⟩
  change FractionField.map φ hφ
      (toFractionField (p ^ 4) T.edgeForm (ChekhovFock.gen (p ^ 4) T i)) =
    toFractionField p T.edgeForm (ChekhovFock.gen p T i) ^ 2
  rw [FractionField.map_toFractionField, hgen, map_pow]
  rfl

/-- Value.  The coordinate change of Chekhov and Fock.  When `T'` is obtained from `T` by the
diagonal exchange in the edge `i`, there is an isomorphism from the fraction algebra of `T'` to
that of `T` that sends `X' i` to `(X i)⁻¹` and, for an edge `h` other than `i`, sends `X' h` to
`(1 + q X i) X h` when `σ h i = 1` and no corner goes from `i` to `h`, to
`(1 + q (X i)⁻¹)⁻¹ X h` when `σ h i = -1` and one corner goes from `i` to `h`, and to `X h` when
the two edges have no corner in common. -/
theorem exists_algEquiv_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) (q : Rˣ) :
    ∃ Φ : T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q,
      Φ (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧ ∀ h, h ≠ i →
        (T.adjacency h i = 1 → T.cornerCount i h = 0 →
          Φ (T'.fractionGen q h) = (1 + (q : R) • T.fractionGen q i) * T.fractionGen q h) ∧
        (T.adjacency h i = -1 → T.cornerCount i h = 1 →
          Φ (T'.fractionGen q h) =
            (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q h) ∧
        (T.adjacency h i = 0 → T.cornerCount i h = 0 →
          Φ (T'.fractionGen q h) = T.fractionGen q h) := by
  have := T.isFareyAction
  exact ⟨flipAlgEquiv q hf, flipAlgEquiv_fractionGen_self q hf, fun h hh =>
    ⟨flipAlgEquiv_fractionGen_one q hf hh, flipAlgEquiv_fractionGen_neg_one q hf hh,
      flipAlgEquiv_fractionGen_zero q hf hh⟩⟩

/-- Value.  The coordinate change for the square `0 1 2 3`, whose two diagonals are exchanged:
there is an isomorphism from the fraction algebra of the square cut by the diagonal from `1` to
`3` to that of the square cut by the diagonal from `0` to `2` that sends the generator `X' 4` of
the diagonal to `(X 4)⁻¹`, the generator `X' 0` to `(1 + q X 4) X 0` and the generator `X' 1` to
`(1 + q (X 4)⁻¹)⁻¹ X 1`. -/
theorem square_exists_algEquiv_flip (q : Rˣ) :
    ∃ Φ : (square false).FractionAlgebra R q ≃ₐ[R] (square true).FractionAlgebra R q,
      Φ ((square false).fractionGen q 4) = ((square true).fractionGen q 4)⁻¹ ∧
      Φ ((square false).fractionGen q 0) =
        (1 + (q : R) • (square true).fractionGen q 4) * (square true).fractionGen q 0 ∧
      Φ ((square false).fractionGen q 1) =
        (1 + (q : R) • ((square true).fractionGen q 4)⁻¹)⁻¹ * (square true).fractionGen q 1 := by
  obtain ⟨Φ, h4, h⟩ := exists_algEquiv_of_isFlip (R := R) square_isFlip q
  have h04 : (square true).adjacency 0 4 = 1 := by rw [square_adjacency]; rfl
  have h14 : (square true).adjacency 1 4 = -1 := by rw [square_adjacency]; rfl
  have c40 : (square true).cornerCount 4 0 = 0 := by rw [square_cornerCount]; rfl
  have c41 : (square true).cornerCount 4 1 = 1 := by rw [square_cornerCount]; rfl
  exact ⟨Φ, h4, (h 0 (by decide)).1 h04 c40, (h 1 (by decide)).2.1 h14 c41⟩

/-- Property.  Re-indexing the edges does not change the fraction algebra: for a permutation `α`
of the indices there is an isomorphism from the fraction algebra of `T.reindex α` to that of `T`
that sends the generator `X i` to the generator `X (α i)`. -/
theorem exists_algEquiv_fractionAlgebra_reindex (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) (q : Rˣ) :
    ∃ Φ : (T.reindex α).FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q,
      ∀ i, Φ ((T.reindex α).fractionGen q i) = T.fractionGen q (α i) := by
  have := T.isFareyAction
  refine ⟨reindexEquiv q T α, fun i => ?_⟩
  refine (isMonomial_reindexHom (R := R) q T α (Pi.single i 1)).trans ?_
  rw [reindexMap_single]
  rfl

/-- Value.  In the fraction algebra of the triangulation obtained by a diagonal exchange in the
edge `i`, `X' h * X' i = q ^ (-2 * σ h i) • (X' i * X' h)`, with `σ` the adjacency matrix of the
old triangulation. -/
theorem fractionGen_mul_fractionGen_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) (q : Rˣ) (h : ι) :
    T'.fractionGen q h * T'.fractionGen q i =
      ((q ^ (-(2 * T.adjacency h i)) : Rˣ) : R) • (T'.fractionGen q i * T'.fractionGen q h) := by
  have := T.isFareyAction
  rw [fractionGen_mul_fractionGen, hf.adjacency_right, mul_neg]

/-- Non-example.  The fraction algebra of the triangle is not commutative when `q ^ 2 ≠ 1`. -/
theorem triangle_fractionGen_not_commute (q : Rˣ) (hq : q ^ 2 ≠ 1) :
    triangle.fractionGen (R := R) q 1 * triangle.fractionGen q 0 ≠
      triangle.fractionGen q 0 * triangle.fractionGen q 1 := by
  intro h
  refine triangle_gen_not_commute q hq (toFractionField_injective ?_)
  rw [map_mul, map_mul]
  exact h

end Fractions

end ChekhovFockSanity

end FareySet
