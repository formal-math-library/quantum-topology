import Canon.Skein.ChekhovFock.TriangleAlgebra
import Canon.Skein.ChekhovFock
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.Surface.EdgeForm
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the triangle algebra

The triangle algebra is tested as a presented algebra and against the quantum torus that the
library already has.

* The generators satisfy the three relations of the source, in the cyclic form, and with the
  inverse factor when read in the other order.
* The elements that the source gives to the edges of a triangulation: `q⁻¹ • (X k * X (k + 1))`
  equals `q • (X (k + 1) * X k)`, and in the tensor product of two triangle algebras the
  elements `X a ⊗ X b` and `X (a + 1) ⊗ X (b + 1)` commute up to `q ^ 4`.
* The algebra is presented by its generators: algebra maps out of it are the triples of units
  satisfying the relations.
* It is isomorphic to `Skein.ChekhovFock` of a single triangle, the generator of the side
  numbered `k` clockwise going to the generator of the side numbered `-k` counterclockwise.
  Hence the scalars embed, the three generators are different, and the ordered monomials
  `X 0 ^ a * X 1 ^ b * X 2 ^ c` are a basis.
* Two consecutive generators commute only when `q ^ 2 = 1`, the algebra is commutative in that
  case, and over the rational numbers with `q = 2` it is not. Read against the numbering the
  relations hold only when `q ^ 4 = 1`.
* The product of the three generators is central.
* The rotation of the sides is an automorphism, the other numbering of the sides gives the
  algebra with `q⁻¹`, and the algebra depends only on `q ^ 2`.
* Over the complex numbers the relations are those of the source.
-/

namespace Skein.ChekhovFockTriangleAlgebraSanity

open ChekhovFockTriangleAlgebra

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-! ### The generators and the relations -/

/-- The generator `X k` is the class of the letter `Sum.inl k`. -/
theorem coe_gen (q : Rˣ) (k : Fin 3) :
    (gen q k : ChekhovFockTriangleAlgebra R q) =
      RingQuot.mkAlgHom R (ChekhovFockTriangleAlgebra.Rel q) (FreeAlgebra.ι R (Sum.inl k)) :=
  rfl

/-- The inverse of the generator `X k` is the class of the letter `Sum.inr k`. -/
theorem coe_gen_inv (q : Rˣ) (k : Fin 3) :
    (((gen q k)⁻¹ : (ChekhovFockTriangleAlgebra R q)ˣ) : ChekhovFockTriangleAlgebra R q) =
      RingQuot.mkAlgHom R (ChekhovFockTriangleAlgebra.Rel q) (FreeAlgebra.ι R (Sum.inr k)) :=
  rfl

/-- The relations of the triangle algebra: `X k * X (k + 1) = q ^ 2 • (X (k + 1) * X k)` for the
three `k`. -/
theorem gen_mul_gen_succ (q : Rˣ) (k : Fin 3) :
    (gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 1) =
      ((q ^ 2 : Rˣ) : R) • ((gen q (k + 1) : ChekhovFockTriangleAlgebra R q) * gen q k) := by
  rw [coe_gen, coe_gen, ← map_mul, ← map_mul, ← map_smul]
  exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inr ⟨k, rfl, rfl⟩))

/-- The first relation of the source: `X 0 * X 1 = q ^ 2 • (X 1 * X 0)`. -/
theorem gen_zero_mul_gen_one (q : Rˣ) :
    (gen q 0 : ChekhovFockTriangleAlgebra R q) * gen q 1 =
      ((q ^ 2 : Rˣ) : R) • ((gen q 1 : ChekhovFockTriangleAlgebra R q) * gen q 0) :=
  gen_mul_gen_succ q 0

/-- The second relation of the source: `X 1 * X 2 = q ^ 2 • (X 2 * X 1)`. -/
theorem gen_one_mul_gen_two (q : Rˣ) :
    (gen q 1 : ChekhovFockTriangleAlgebra R q) * gen q 2 =
      ((q ^ 2 : Rˣ) : R) • ((gen q 2 : ChekhovFockTriangleAlgebra R q) * gen q 1) :=
  gen_mul_gen_succ q 1

/-- The third relation of the source, which closes the cycle: `X 2 * X 0 = q ^ 2 • (X 0 * X 2)`,
and not `X 0 * X 2 = q ^ 2 • (X 2 * X 0)`. -/
theorem gen_two_mul_gen_zero (q : Rˣ) :
    (gen q 2 : ChekhovFockTriangleAlgebra R q) * gen q 0 =
      ((q ^ 2 : Rˣ) : R) • ((gen q 0 : ChekhovFockTriangleAlgebra R q) * gen q 2) :=
  gen_mul_gen_succ q 2

/-- Read in the other order the relations have the inverse factor:
`X (k + 1) * X k = q ^ (-2) • (X k * X (k + 1))`. -/
theorem gen_succ_mul_gen (q : Rˣ) (k : Fin 3) :
    (gen q (k + 1) : ChekhovFockTriangleAlgebra R q) * gen q k =
      ((q ^ (-2 : ℤ) : Rˣ) : R) •
        ((gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 1)) := by
  have h : ((q ^ (-2 : ℤ) : Rˣ) : R) * ((q ^ 2 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, zpow_neg, zpow_ofNat, inv_mul_cancel, Units.val_one]
  rw [gen_mul_gen_succ, smul_smul, h, one_smul]

/-- The two products of the generators of two sides that follow each other, each with its power
of `q`, agree: `q⁻¹ • (X k * X (k + 1)) = q • (X (k + 1) * X k)`. This is the element that the
source gives to an edge of a triangulation on which two sides of one face are glued. -/
theorem inv_smul_gen_mul_gen_succ (q : Rˣ) (k : Fin 3) :
    ((q⁻¹ : Rˣ) : R) • ((gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 1)) =
      (q : R) • ((gen q (k + 1) : ChekhovFockTriangleAlgebra R q) * gen q k) := by
  have h : ((q⁻¹ : Rˣ) : R) * ((q ^ 2 : Rˣ) : R) = (q : R) := by
    rw [← Units.val_mul, pow_two, inv_mul_cancel_left]
  rw [gen_mul_gen_succ, smul_smul, h]

/-- In the tensor product of the triangle algebras of two faces the source gives the element
`X a ⊗ X b` to an edge that separates the two faces, on the side `a` of the first and on the
side `b` of the second. When two such edges follow each other clockwise in both faces, as two
edges of the triangulation of the once punctured torus do, their elements commute up to
`q ^ 4`. -/
theorem tmul_gen_mul_tmul_gen_succ (q : Rˣ) (a b : Fin 3) :
    ((gen q a : ChekhovFockTriangleAlgebra R q) ⊗ₜ[R]
          (gen q b : ChekhovFockTriangleAlgebra R q)) *
        ((gen q (a + 1) : ChekhovFockTriangleAlgebra R q) ⊗ₜ[R]
          (gen q (b + 1) : ChekhovFockTriangleAlgebra R q)) =
      ((q ^ 4 : Rˣ) : R) •
        (((gen q (a + 1) : ChekhovFockTriangleAlgebra R q) ⊗ₜ[R]
            (gen q (b + 1) : ChekhovFockTriangleAlgebra R q)) *
          ((gen q a : ChekhovFockTriangleAlgebra R q) ⊗ₜ[R]
            (gen q b : ChekhovFockTriangleAlgebra R q))) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    gen_mul_gen_succ, gen_mul_gen_succ, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← pow_add]

/-! ### The presentation -/

section Presentation

variable {B : Type*} [Ring B] [Algebra R B]

/-- The triangle algebra maps to every algebra with three units `u 0`, `u 1`, `u 2` that satisfy
`u k * u (k + 1) = q ^ 2 • (u (k + 1) * u k)`, by an algebra map sending `X k` to `u k`. -/
theorem exists_algHom_gen (q : Rˣ) (u : Fin 3 → Bˣ)
    (hu : ∀ k, (u k : B) * u (k + 1) = ((q ^ 2 : Rˣ) : R) • ((u (k + 1) : B) * u k)) :
    ∃ φ : ChekhovFockTriangleAlgebra R q →ₐ[R] B, ∀ k, φ (gen q k) = u k := by
  let f : FreeAlgebra R (Fin 3 ⊕ Fin 3) →ₐ[R] B :=
    FreeAlgebra.lift R (Sum.elim (fun k => (u k : B)) fun k => (((u k)⁻¹ : Bˣ) : B))
  have hf : ∀ ⦃x y : FreeAlgebra R (Fin 3 ⊕ Fin 3)⦄,
      ChekhovFockTriangleAlgebra.Rel q x y → f x = f y := by
    rintro x y (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
    · simp [f]
    · simp [f]
    · simp [f, hu k]
  refine ⟨RingQuot.liftAlgHom R ⟨f, hf⟩, fun k => ?_⟩
  rw [coe_gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [f]

/-- Two algebra maps out of the triangle algebra that agree on the three generators are
equal. -/
theorem algHom_ext_gen {q : Rˣ} {φ ψ : ChekhovFockTriangleAlgebra R q →ₐ[R] B}
    (h : ∀ k, φ (gen q k) = ψ (gen q k)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
  rcases a with k | k
  · exact h k
  · have h' : Units.map (φ : ChekhovFockTriangleAlgebra R q →* B) (gen q k) =
        Units.map (ψ : ChekhovFockTriangleAlgebra R q →* B) (gen q k) := Units.ext (h k)
    have h'' := congrArg (fun v : Bˣ => ((v⁻¹ : Bˣ) : B)) h'
    simp only [← map_inv, Units.coe_map] at h''
    exact h''

/-- The presentation of the triangle algebra: for units `u 0`, `u 1`, `u 2` of an algebra `B`
with `u k * u (k + 1) = q ^ 2 • (u (k + 1) * u k)` there is exactly one algebra map to `B`
sending every `X k` to `u k`. -/
theorem existsUnique_algHom_gen (q : Rˣ) (u : Fin 3 → Bˣ)
    (hu : ∀ k, (u k : B) * u (k + 1) = ((q ^ 2 : Rˣ) : R) • ((u (k + 1) : B) * u k)) :
    ∃! φ : ChekhovFockTriangleAlgebra R q →ₐ[R] B, ∀ k, φ (gen q k) = u k := by
  obtain ⟨φ, hφ⟩ := exists_algHom_gen q u hu
  exact ⟨φ, hφ, fun ψ hψ => algHom_ext_gen fun k => (hψ k).trans (hφ k).symm⟩

end Presentation

/-! ### The quantum torus of one triangle -/

/-- One triangle with its three sides on three different edges. `Skein.ChekhovFock` wants the
sides of a triangle listed counterclockwise: here the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The edge form of the single triangle on the basis weights of two edges that follow each
other counterclockwise. -/
theorem edgeForm_triSide_succ (k : Fin 3) :
    Surface.edgeForm triSide (Pi.single (k + 1) 1) (Pi.single k 1) = 1 := by
  rw [Surface.edgeForm_apply]
  fin_cases k <;> decide

/-- In the Chekhov–Fock algebra of one triangle the generators of the edges `-k`, read in the
order `k = 0, 1, 2`, satisfy the relations of the triangle algebra: the edges `0, 2, 1` follow
each other clockwise. -/
theorem chekhovFock_gen_neg_mul_gen_neg_succ (q : Rˣ) (k : Fin 3) :
    (ChekhovFock.gen q triSide (-k) : ChekhovFock R q triSide) *
        ChekhovFock.gen q triSide (-(k + 1)) =
      ((q ^ 2 : Rˣ) : R) • ((ChekhovFock.gen q triSide (-(k + 1)) : ChekhovFock R q triSide) *
        ChekhovFock.gen q triSide (-k)) := by
  have e : -k = -(k + 1) + 1 := by
    revert k
    decide
  rw [ChekhovFock.gen_mul_gen, e, edgeForm_triSide_succ, ← e]
  rfl

/-- The generators of the triangle algebra, read in the order `-i`, satisfy the relations of the
Chekhov–Fock algebra of one triangle. -/
theorem gen_neg_mul_gen_neg (q : Rˣ) (i j : Fin 3) :
    (gen q (-i) : ChekhovFockTriangleAlgebra R q) * gen q (-j) =
      ((q ^ (2 * Surface.edgeForm triSide (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((gen q (-j) : ChekhovFockTriangleAlgebra R q) * gen q (-i)) := by
  have h : i = j ∨ i = j + 1 ∨ j = i + 1 := by
    revert i j
    decide
  rcases h with rfl | rfl | rfl
  · rw [Surface.edgeForm_self, mul_zero, zpow_zero, Units.val_one, one_smul]
  · have e : -j = -(j + 1) + 1 := by
      revert j
      decide
    rw [edgeForm_triSide_succ, e, gen_mul_gen_succ]
    rfl
  · have e : -i = -(i + 1) + 1 := by
      revert i
      decide
    rw [Surface.edgeForm_antisymm, edgeForm_triSide_succ, e, gen_succ_mul_gen]
    rfl

/-- The triangle algebra is the Chekhov–Fock algebra of one triangle, the quantum torus of rank
three: there is an isomorphism of algebras sending the generator `X k` of the side numbered `k`
clockwise to the generator of the edge `-k`, which is the side numbered `-k`
counterclockwise. -/
theorem exists_algEquiv_chekhovFock (q : Rˣ) :
    ∃ φ : ChekhovFockTriangleAlgebra R q ≃ₐ[R] ChekhovFock R q triSide,
      ∀ k, φ (gen q k) = ChekhovFock.gen q triSide (-k) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_gen (B := ChekhovFock R q triSide) q
    (fun k => ChekhovFock.gen q triSide (-k)) (chekhovFock_gen_neg_mul_gen_neg_succ q)
  obtain ⟨ψ, hψ⟩ := ChekhovFock.exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q) q
    triSide (fun i => gen q (-i)) (gen_neg_mul_gen_neg q)
  refine ⟨AlgEquiv.ofAlgHom φ ψ (ChekhovFock.algHom_ext_gen q triSide fun i => ?_)
    (algHom_ext_gen fun k => ?_), hφ⟩
  · rw [AlgHom.comp_apply, hψ, hφ, neg_neg, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, hψ, neg_neg, AlgHom.id_apply]

/-- The scalars embed in the triangle algebra: it is not the zero algebra unless `R` is. -/
theorem algebraMap_injective (q : Rˣ) :
    Function.Injective (algebraMap R (ChekhovFockTriangleAlgebra R q)) := by
  obtain ⟨φ, -⟩ := exists_algEquiv_chekhovFock (R := R) q
  intro r s h
  apply QuantumTorus.algebraMap_injective (q := q) (ω := Surface.edgeForm triSide)
  have h' := congrArg φ h
  rwa [AlgEquiv.commutes, AlgEquiv.commutes] at h'

/-- The three generators are different, over a ring that is not zero. -/
theorem gen_injective [Nontrivial R] (q : Rˣ) :
    Function.Injective (gen (R := R) q) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_chekhovFock (R := R) q
  intro i j h
  have h' : ChekhovFock.gen (R := R) q triSide (-i) = ChekhovFock.gen q triSide (-j) :=
    Units.ext (by rw [← hφ, ← hφ, h])
  exact neg_injective (ChekhovFock.gen_injective q triSide h')

/-! ### Generation, commutativity, the centre -/

/-- The three generators and their inverses generate the triangle algebra. -/
theorem adjoin_gen (q : Rˣ) :
    Algebra.adjoin R
      (Set.range (fun k => (gen q k : ChekhovFockTriangleAlgebra R q)) ∪
        Set.range fun k => (((gen q k)⁻¹ : (ChekhovFockTriangleAlgebra R q)ˣ) :
          ChekhovFockTriangleAlgebra R q)) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (ChekhovFockTriangleAlgebra.Rel q) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 a =>
    rcases a with k | k
    · exact Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

/-- Two generators that follow each other commute only when `q ^ 2 = 1`. -/
theorem gen_commute_iff (q : Rˣ) (k : Fin 3) :
    (gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 1) = gen q (k + 1) * gen q k ↔
      q ^ 2 = 1 := by
  constructor
  · intro h
    have hrel := gen_mul_gen_succ (R := R) q k
    rw [h] at hrel
    have hx : IsUnit ((gen q (k + 1) : ChekhovFockTriangleAlgebra R q) * gen q k) :=
      (gen q (k + 1) * gen q k).isUnit
    have h1 : algebraMap R (ChekhovFockTriangleAlgebra R q) ((q ^ 2 : Rˣ) : R) =
        algebraMap R (ChekhovFockTriangleAlgebra R q) ((1 : Rˣ) : R) := by
      rw [Units.val_one, map_one]
      apply hx.mul_right_cancel
      rw [one_mul, ← Algebra.smul_def]
      exact hrel.symm
    exact Units.ext (algebraMap_injective q h1)
  · intro h
    rw [gen_mul_gen_succ, h, Units.val_one, one_smul]

/-- The rational number `2`, as a unit. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- Over the rational numbers with `q = 2` the triangle algebra is not commutative. -/
theorem gen_zero_mul_gen_one_ne_rat :
    (gen two 0 : ChekhovFockTriangleAlgebra ℚ two) *
        (gen two 1 : ChekhovFockTriangleAlgebra ℚ two) ≠
      (gen two 1 : ChekhovFockTriangleAlgebra ℚ two) *
        (gen two 0 : ChekhovFockTriangleAlgebra ℚ two) := by
  intro h
  have h2 := (gen_commute_iff two 0).mp h
  have h3 := congrArg (fun u : ℚˣ => (u : ℚ)) h2
  norm_num [two] at h3

/-- When `q ^ 2 = 1` the triangle algebra is commutative: the classical case, the algebra of
Laurent polynomials in three variables. -/
theorem mul_comm_of_sq_eq_one (q : Rˣ) (hq : q ^ 2 = 1) (x y : ChekhovFockTriangleAlgebra R q) :
    x * y = y * x := by
  obtain ⟨φ, -⟩ := exists_algEquiv_chekhovFock (R := R) q
  apply φ.injective
  rw [map_mul, map_mul, ChekhovFock.mul_comm_of_sq_eq_one q triSide hq]

/-- Read against the numbering, the relations hold only when `q ^ 4 = 1`:
`X k * X (k + 2) = q ^ 2 • (X (k + 2) * X k)` if and only if `q ^ 4 = 1`. So the numbering of the
sides in the other sense, counterclockwise, does not give the relations of the source. -/
theorem gen_mul_gen_add_two_iff (q : Rˣ) (k : Fin 3) :
    (gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 2) =
        ((q ^ 2 : Rˣ) : R) • ((gen q (k + 2) : ChekhovFockTriangleAlgebra R q) * gen q k) ↔
      q ^ 4 = 1 := by
  have e : k + 2 + 1 = k := by
    revert k
    decide
  have hrel := gen_mul_gen_succ (R := R) q (k + 2)
  rw [e] at hrel
  constructor
  · intro h
    rw [hrel, smul_smul, ← Units.val_mul (q ^ 2) (q ^ 2), ← pow_add] at h
    have hx : IsUnit ((gen q k : ChekhovFockTriangleAlgebra R q) * gen q (k + 2)) :=
      (gen q k * gen q (k + 2)).isUnit
    have h1 : algebraMap R (ChekhovFockTriangleAlgebra R q) ((q ^ (2 + 2) : Rˣ) : R) =
        algebraMap R (ChekhovFockTriangleAlgebra R q) ((1 : Rˣ) : R) := by
      rw [Units.val_one, map_one]
      apply hx.mul_right_cancel
      rw [one_mul, ← Algebra.smul_def]
      exact h.symm
    exact Units.ext (algebraMap_injective q h1)
  · intro h
    rw [hrel, smul_smul, ← Units.val_mul (q ^ 2) (q ^ 2), ← pow_add, h, Units.val_one, one_smul]

/-- Over the rational numbers with `q = 2` the first relation fails for the sides `0` and `2`:
`X 0 * X 2` is not `2 ^ 2 • (X 2 * X 0)`. -/
theorem gen_zero_mul_gen_two_ne_rat :
    (gen two 0 : ChekhovFockTriangleAlgebra ℚ two) *
        (gen two 2 : ChekhovFockTriangleAlgebra ℚ two) ≠
      ((two ^ 2 : ℚˣ) : ℚ) • ((gen two 2 : ChekhovFockTriangleAlgebra ℚ two) *
        (gen two 0 : ChekhovFockTriangleAlgebra ℚ two)) := by
  intro h
  have h2 := (gen_mul_gen_add_two_iff two 0).mp h
  have h3 := congrArg (fun u : ℚˣ => (u : ℚ)) h2
  norm_num [two] at h3

/-! ### Monomials -/

/-- The ordered monomial `X 0 ^ n 0 * X 1 ^ n 1 * X 2 ^ n 2` of the triangle algebra, for integer
exponents. -/
noncomputable def monomial (q : Rˣ) (n : Fin 3 → ℤ) : ChekhovFockTriangleAlgebra R q :=
  ((gen q 0 ^ n 0 * gen q 1 ^ n 1 * gen q 2 ^ n 2 : (ChekhovFockTriangleAlgebra R q)ˣ) :
    ChekhovFockTriangleAlgebra R q)

/-- An isomorphism as in `exists_algEquiv_chekhovFock` sends every ordered monomial to a unit
multiple of a monomial of the Chekhov–Fock algebra of one triangle. -/
theorem exists_map_monomial (q : Rˣ)
    (φ : ChekhovFockTriangleAlgebra R q ≃ₐ[R] ChekhovFock R q triSide)
    (hφ : ∀ k, φ (gen q k) = ChekhovFock.gen q triSide (-k)) (n : Fin 3 → ℤ) :
    ∃ c : Rˣ,
      φ (monomial q n) = (c : R) • ChekhovFock.monomial q triSide fun i => n (-i) := by
  have hu : ∀ k, Units.map (φ : ChekhovFockTriangleAlgebra R q →* ChekhovFock R q triSide)
      (gen q k) = ChekhovFock.gen q triSide (-k) := fun k => Units.ext (hφ k)
  have h1 : φ (monomial q n) =
      ((ChekhovFock.gen q triSide (-0) ^ n 0 * ChekhovFock.gen q triSide (-1) ^ n 1 *
        ChekhovFock.gen q triSide (-2) ^ n 2 : (ChekhovFock R q triSide)ˣ) :
          ChekhovFock R q triSide) := by
    rw [← hu, ← hu, ← hu, ← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul]
    rfl
  have a1 : (-1 : Fin 3) = 2 := by decide
  have a2 : (-2 : Fin 3) = 1 := by decide
  rw [neg_zero, a1, a2] at h1
  have h2 : (Pi.single 0 (n 0) + Pi.single 2 (n 1) + Pi.single 1 (n 2) : Fin 3 → ℤ) =
      fun i => n (-i) := by
    funext i
    fin_cases i
    · simp
    · simp [a1]
    · simp [a2]
  rw [h1, Units.val_mul, Units.val_mul, ChekhovFock.coe_gen_zpow, ChekhovFock.coe_gen_zpow,
    ChekhovFock.coe_gen_zpow, ChekhovFock.monomial_mul_monomial, smul_mul_assoc,
    ChekhovFock.monomial_mul_monomial, smul_smul, ← Units.val_mul, h2]
  exact ⟨_, rfl⟩

/-- The ordered monomials `X 0 ^ a * X 1 ^ b * X 2 ^ c`, with integer exponents, are linearly
independent over `R`. -/
theorem linearIndependent_monomial (q : Rˣ) : LinearIndependent R (monomial (R := R) q) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_algEquiv_chekhovFock (R := R) q
  choose c hc using exists_map_monomial q φ hφ
  have hinj : Function.Injective fun (n : Fin 3 → ℤ) (i : Fin 3) => n (-i) := by
    intro n m h
    funext i
    have := congrFun h (-i)
    simpa only [neg_neg] using this
  have h1 := ((ChekhovFock.linearIndependent_monomial (R := R) q triSide).comp _ hinj).units_smul c
  have h2 : (φ.toLinearMap : ChekhovFockTriangleAlgebra R q →ₗ[R] ChekhovFock R q triSide) ∘
      monomial q = c • (ChekhovFock.monomial (R := R) q triSide ∘ fun (n : Fin 3 → ℤ)
        (i : Fin 3) => n (-i)) := by
    funext n
    exact hc n
  rw [← h2] at h1
  exact LinearIndependent.of_comp _ h1

/-- The ordered monomials span the triangle algebra; with the last test they are a basis. -/
theorem span_monomial (q : Rˣ) :
    Submodule.span R (Set.range (monomial (R := R) q)) = ⊤ := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_chekhovFock (R := R) q
  choose c hc using exists_map_monomial q φ hφ
  rw [← Submodule.map_eq_top_iff (e := φ.toLinearEquiv), Submodule.map_span, eq_top_iff,
    ← ChekhovFock.span_monomial (R := R) q triSide, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hk : (fun i => (fun j => k (-j)) (-i)) = k := by
    funext i
    simp only [neg_neg]
  have h := hc fun j => k (-j)
  rw [hk] at h
  have h' : ChekhovFock.monomial (R := R) q triSide k =
      ((c fun j => k (-j))⁻¹ : Rˣ) • φ (monomial q fun j => k (-j)) := by
    rw [h, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  rw [h', Units.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)

/-! ### The central element -/

/-- The edge form of one triangle vanishes on the weight `1` of every edge. -/
theorem edgeForm_triSide_one (l : Fin 3 → ℤ) :
    Surface.edgeForm triSide (fun _ => 1) l = 0 := by
  rw [Surface.edgeForm_apply]
  simp only [triSide, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three]
  have e0 : ((0 : Fin 3) + 1) = 1 := rfl
  have e1 : ((1 : Fin 3) + 1) = 2 := rfl
  have e2 : ((2 : Fin 3) + 1) = 0 := rfl
  rw [e0, e1, e2]
  ring

/-- The product `X 0 * X 1 * X 2` of the three generators is central in the triangle algebra.
This needs the third relation in its cyclic form. -/
theorem gen_mul_gen_mul_gen_central (q : Rˣ) (x : ChekhovFockTriangleAlgebra R q) :
    ((gen q 0 * gen q 1 * gen q 2 : (ChekhovFockTriangleAlgebra R q)ˣ) :
        ChekhovFockTriangleAlgebra R q) * x =
      x * ((gen q 0 * gen q 1 * gen q 2 : (ChekhovFockTriangleAlgebra R q)ˣ) :
        ChekhovFockTriangleAlgebra R q) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_chekhovFock (R := R) q
  obtain ⟨c, hc⟩ := exists_map_monomial q φ hφ fun _ => 1
  have hm : monomial q (fun _ => 1) =
      ((gen q 0 * gen q 1 * gen q 2 : (ChekhovFockTriangleAlgebra R q)ˣ) :
        ChekhovFockTriangleAlgebra R q) := by
    rw [monomial, zpow_one, zpow_one, zpow_one]
  have key : ∀ y : ChekhovFock R q triSide,
      ChekhovFock.monomial q triSide (fun _ => 1) * y =
        y * ChekhovFock.monomial q triSide (fun _ => 1) := by
    intro y
    have hy : y ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) q triSide)) := by
      rw [ChekhovFock.span_monomial]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      rw [ChekhovFock.monomial_mul_comm, edgeForm_triSide_one, mul_zero, zpow_zero,
        Units.val_one, one_smul]
    · rw [mul_zero, zero_mul]
    · intro a b _ _ ha hb
      rw [mul_add, add_mul, ha, hb]
    · intro r a _ ha
      rw [mul_smul_comm, smul_mul_assoc, ha]
  apply φ.injective
  rw [map_mul, map_mul, ← hm, hc, smul_mul_assoc, mul_smul_comm, key]

/-! ### Symmetries and the dependence on the parameter -/

/-- The rotation of the triangle: there is an automorphism of the triangle algebra sending every
`X k` to `X (k + 1)`. The relations are the same for the three sides. -/
theorem exists_algEquiv_rotate (q : Rˣ) :
    ∃ ρ : ChekhovFockTriangleAlgebra R q ≃ₐ[R] ChekhovFockTriangleAlgebra R q,
      ∀ k, ρ (gen q k) = gen q (k + 1) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q) q
    (fun k => gen q (k + 1)) fun k => gen_mul_gen_succ q (k + 1)
  obtain ⟨σ, hσ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q) q
    (fun k => gen q (k + 2)) fun k => by
      have e : k + 1 + 2 = k + 2 + 1 := by
        revert k
        decide
      rw [e]
      exact gen_mul_gen_succ q (k + 2)
  refine ⟨AlgEquiv.ofAlgHom ρ σ (algHom_ext_gen fun k => ?_) (algHom_ext_gen fun k => ?_),
    hρ⟩
  · have e : k + 2 + 1 = k := by
      revert k
      decide
    rw [AlgHom.comp_apply, hσ, hρ, AlgHom.id_apply, e]
  · have e : k + 1 + 2 = k := by
      revert k
      decide
    rw [AlgHom.comp_apply, hρ, hσ, AlgHom.id_apply, e]

/-- Read in the order `-k`, the generators satisfy the relations with `q⁻¹` in place of `q`. -/
theorem gen_neg_mul_gen_neg_succ (q : Rˣ) (k : Fin 3) :
    (gen q (-k) : ChekhovFockTriangleAlgebra R q) * gen q (-(k + 1)) =
      ((q⁻¹ ^ 2 : Rˣ) : R) • ((gen q (-(k + 1)) : ChekhovFockTriangleAlgebra R q) *
        gen q (-k)) := by
  have e : -k = -(k + 1) + 1 := by
    revert k
    decide
  have h : (q⁻¹ ^ 2 : Rˣ) = q ^ (-2 : ℤ) := by
    rw [inv_pow, zpow_neg, zpow_ofNat]
  rw [e, gen_succ_mul_gen, h]

/-- Numbering the sides counterclockwise instead of clockwise replaces `q` by `q⁻¹`: there is an
isomorphism from the triangle algebra with parameter `q` to the one with parameter `q⁻¹` sending
`X k` to `X (-k)`. -/
theorem exists_algEquiv_inv (q : Rˣ) :
    ∃ φ : ChekhovFockTriangleAlgebra R q ≃ₐ[R] ChekhovFockTriangleAlgebra R q⁻¹,
      ∀ k, φ (gen q k) = gen q⁻¹ (-k) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q⁻¹) q
    (fun k => gen q⁻¹ (-k)) fun k => by
      have h := gen_neg_mul_gen_neg_succ (R := R) q⁻¹ k
      rwa [inv_inv] at h
  obtain ⟨ψ, hψ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q) q⁻¹
    (fun k => gen q (-k)) (gen_neg_mul_gen_neg_succ q)
  refine ⟨AlgEquiv.ofAlgHom φ ψ (algHom_ext_gen fun k => ?_) (algHom_ext_gen fun k => ?_),
    hφ⟩
  · rw [AlgHom.comp_apply, hψ, hφ, neg_neg, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, hψ, neg_neg, AlgHom.id_apply]

/-- The triangle algebra depends only on `q ^ 2`: for two units with the same square there is an
isomorphism sending every generator to the generator of the same side. -/
theorem exists_algEquiv_of_sq_eq {q q' : Rˣ} (h : q ^ 2 = q' ^ 2) :
    ∃ φ : ChekhovFockTriangleAlgebra R q ≃ₐ[R] ChekhovFockTriangleAlgebra R q',
      ∀ k, φ (gen q k) = gen q' k := by
  obtain ⟨φ, hφ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q') q
    (fun k => gen q' k) fun k => by
      rw [h]
      exact gen_mul_gen_succ q' k
  obtain ⟨ψ, hψ⟩ := exists_algHom_gen (B := ChekhovFockTriangleAlgebra R q) q'
    (fun k => gen q k) fun k => by
      rw [← h]
      exact gen_mul_gen_succ q k
  refine ⟨AlgEquiv.ofAlgHom φ ψ (algHom_ext_gen fun k => ?_) (algHom_ext_gen fun k => ?_),
    hφ⟩
  · rw [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, hψ, AlgHom.id_apply]

/-! ### The source's setting -/

/-- Over the complex numbers, for a non-zero number `q`, the generators satisfy the relations of
the source, `X k * X (k + 1) = q ^ 2 • (X (k + 1) * X k)`, with `q ^ 2` the complex number. -/
theorem complex_gen_mul_gen_succ (q : ℂ) (hq : q ≠ 0) (k : Fin 3) :
    (gen (Units.mk0 q hq) k : ChekhovFockTriangleAlgebra ℂ (Units.mk0 q hq)) *
        (gen (Units.mk0 q hq) (k + 1) : ChekhovFockTriangleAlgebra ℂ (Units.mk0 q hq)) =
      (q ^ 2) •
        ((gen (Units.mk0 q hq) (k + 1) : ChekhovFockTriangleAlgebra ℂ (Units.mk0 q hq)) *
          (gen (Units.mk0 q hq) k : ChekhovFockTriangleAlgebra ℂ (Units.mk0 q hq))) := by
  have h := gen_mul_gen_succ (Units.mk0 q hq) k
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at h

end Skein.ChekhovFockTriangleAlgebraSanity
