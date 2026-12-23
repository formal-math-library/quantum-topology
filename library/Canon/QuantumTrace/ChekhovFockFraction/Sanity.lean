import Canon.QuantumTrace.ChekhovFockFraction
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Tests for the fraction algebra of a Chekhov–Fock algebra

For every ideal triangulation: the Chekhov–Fock algebra embeds in its fraction algebra; every
element is a right fraction and a left fraction; two right fractions are equal exactly when they
agree on a common denominator; every non-zero element has an inverse; the generators of the
edges satisfy the commutation relations of the source, with the exponent counted on the corners
of the faces; `1 + q X i` becomes invertible.  On the once-punctured torus two generators
commute up to `q ^ 4`, and they do not commute unless `q ^ 4 = 1`.  On the thrice-punctured
sphere all generators commute, and `1 + X 0` has no inverse in the Chekhov–Fock algebra, so the
fraction algebra is strictly larger.
-/

namespace Surface.ChekhovFockFractionSanity

open Skein Skein.QuantumTorus

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- The fraction algebra is the skew field of fractions of the quantum torus of the edge form of
the triangulation. -/
theorem chekhovFockFraction_eq (lam : IdealTriangulation S F E) (q : ℂˣ) :
    lam.ChekhovFockFraction q = FractionField ℂ q (edgeForm lam.side) :=
  rfl

/-- The bare function `of` is the function underlying the embedding. -/
theorem of_eq (lam : IdealTriangulation S F E) (q : ℂˣ) (P : ChekhovFock ℂ q lam.side) :
    IdealTriangulation.ChekhovFockFraction.of lam q P = lam.toChekhovFockFraction q P :=
  rfl

/-- The Chekhov–Fock algebra embeds in its fraction algebra. -/
theorem toChekhovFockFraction_injective (lam : IdealTriangulation S F E) (q : ℂˣ) :
    Function.Injective (lam.toChekhovFockFraction q) :=
  toFractionField_injective

/-- Every element of the fraction algebra is a quotient `P * Q⁻¹` of two elements of the
Chekhov–Fock algebra, with `Q ≠ 0`. -/
theorem exists_eq_mul_inv (lam : IdealTriangulation S F E) (q : ℂˣ)
    (x : lam.ChekhovFockFraction q) :
    ∃ P Q : ChekhovFock ℂ q lam.side, Q ≠ 0 ∧
      x = lam.toChekhovFockFraction q P * (lam.toChekhovFockFraction q Q)⁻¹ :=
  FractionField.exists_eq_mul_inv x

/-- Every element of the fraction algebra is also a quotient `Q⁻¹ * P` with the denominator on
the left. -/
theorem exists_eq_inv_mul (lam : IdealTriangulation S F E) (q : ℂˣ)
    (x : lam.ChekhovFockFraction q) :
    ∃ P Q : ChekhovFock ℂ q lam.side, Q ≠ 0 ∧
      x = (lam.toChekhovFockFraction q Q)⁻¹ * lam.toChekhovFockFraction q P :=
  FractionField.exists_eq_inv_mul x

/-- The rule for the equality of fractions: `P₁ * Q₁⁻¹ = P₂ * Q₂⁻¹` exactly when the two
fractions can be brought to a common denominator on which the numerators agree. -/
theorem mul_inv_eq_mul_inv_iff (lam : IdealTriangulation S F E) (q : ℂˣ)
    (P₁ P₂ Q₁ Q₂ : ChekhovFock ℂ q lam.side) (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) :
    lam.toChekhovFockFraction q P₁ * (lam.toChekhovFockFraction q Q₁)⁻¹ =
        lam.toChekhovFockFraction q P₂ * (lam.toChekhovFockFraction q Q₂)⁻¹ ↔
      ∃ S₁ S₂ : ChekhovFock ℂ q lam.side, S₁ ≠ 0 ∧ S₂ ≠ 0 ∧ P₁ * S₁ = P₂ * S₂ ∧
        Q₁ * S₁ = Q₂ * S₂ :=
  FractionField.mul_inv_eq_mul_inv_iff h₁ h₂

/-- The fraction algebra is a division algebra: every non-zero element has a two-sided
inverse. -/
theorem exists_inverse (lam : IdealTriangulation S F E) (q : ℂˣ) (x : lam.ChekhovFockFraction q)
    (hx : x ≠ 0) : ∃ y : lam.ChekhovFockFraction q, x * y = 1 ∧ y * x = 1 :=
  ⟨x⁻¹, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩

/-- The commutation relations of the source hold in the fraction algebra:
`X i * X j = q ^ (2 * (a i j - a j i)) • (X j * X i)`, where `a i j` is the number of corners of
faces at which the edge `i` follows the edge `j` counterclockwise around the face; seen from
inside the face towards the vertex of the corner, `i` is then on the left and `j` on the
right. -/
theorem gen_mul_gen [DecidableEq E] (lam : IdealTriangulation S F E) (q : ℂˣ) (i j : E) :
    lam.toChekhovFockFraction q (ChekhovFock.gen q lam.side i) *
        lam.toChekhovFockFraction q (ChekhovFock.gen q lam.side j) =
      ((q ^ (2 * ((Fintype.card
            {p : F × Fin 3 // lam.side p.1 (p.2 + 1) = i ∧ lam.side p.1 p.2 = j} : ℤ) -
          Fintype.card
            {p : F × Fin 3 // lam.side p.1 (p.2 + 1) = j ∧ lam.side p.1 p.2 = i})) : ℂˣ) : ℂ) •
        (lam.toChekhovFockFraction q (ChekhovFock.gen q lam.side j) *
          lam.toChekhovFockFraction q (ChekhovFock.gen q lam.side i)) := by
  rw [← map_mul, ← map_mul, ChekhovFock.gen_mul_gen_card, map_smul]

/-- The element `1 + q X i`, which is not invertible among the Laurent polynomials, has an
inverse in the fraction algebra. -/
theorem isUnit_one_add_gen [DecidableEq E] (lam : IdealTriangulation S F E) (q : ℂˣ) (i : E) :
    IsUnit (lam.toChekhovFockFraction q
      (1 + (q : ℂ) • (ChekhovFock.gen q lam.side i : ChekhovFock ℂ q lam.side))) := by
  have hi : (Pi.single i 1 : E → ℤ) ≠ 0 := fun h => by
    have := congrFun h i
    simp at this
  have h := one_add_smul_e_ne_zero (q := q) (ω := edgeForm lam.side) (q : ℂ) hi
  rw [ChekhovFock.coe_gen, ChekhovFock.monomial_eq_e]
  exact (toFractionField_ne_zero h).isUnit

end

/-! ### The once-punctured torus -/

/-- The once-punctured torus, triangulated by two ideal triangles glued along three edges: both
triangles have their sides `0`, `1`, `2` on the edges `0`, `1`, `2`. -/
def torus :
    IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- On the once-punctured torus the edge `0` follows the edge `2` in both triangles, and
`X 0 * X 2 = q ^ 4 • (X 2 * X 0)`. -/
theorem torus_gen_mul_gen (q : ℂˣ) :
    torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0) *
        torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) =
      (q : ℂ) ^ 4 • (torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) *
        torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0)) := by
  rw [gen_mul_gen]
  have h : (2 * ((Fintype.card
        {p : Fin 2 × Fin 3 // torus.side p.1 (p.2 + 1) = 0 ∧ torus.side p.1 p.2 = 2} : ℤ) -
      Fintype.card
        {p : Fin 2 × Fin 3 // torus.side p.1 (p.2 + 1) = 2 ∧ torus.side p.1 p.2 = 0})) = 4 := by
    decide
  rw [h]
  norm_cast

/-- On the once-punctured torus the fraction algebra is not commutative unless `q ^ 4 = 1`. -/
theorem torus_gen_mul_gen_ne (q : ℂˣ) (hq : (q : ℂ) ^ 4 ≠ 1) :
    torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0) *
        torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) ≠
      torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) *
        torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0) := by
  intro h
  have h1 := torus_gen_mul_gen q
  rw [h] at h1
  have h2 : torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) *
      torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0) ≠ 0 := by
    rw [← map_mul, ← Units.val_mul]
    exact ((ChekhovFock.gen q torus.side 2 * ChekhovFock.gen q torus.side 0).isUnit.map
      (torus.toChekhovFockFraction q)).ne_zero
  have h3 : ((q : ℂ) ^ 4 - 1) • (torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 2) *
      torus.toChekhovFockFraction q (ChekhovFock.gen q torus.side 0)) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hq (sub_eq_zero.1 h4)
  · exact h2 h4

/-! ### The thrice-punctured sphere -/

/-- The thrice-punctured sphere, triangulated by two ideal triangles glued along three edges:
the second triangle has its sides on the edges `0`, `2`, `1`, in the opposite cyclic order. -/
def sphere :
    IdealTriangulation (IdealRealization (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3))
      (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- On the thrice-punctured sphere the edge form vanishes: at each puncture the two corners
cancel. -/
theorem edgeForm_sphere (a b : Fin 3 → ℤ) : edgeForm sphere.side a b = 0 := by
  rw [edgeForm_apply]
  simp [sphere, IdealTriangulation.ofSide, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- On the thrice-punctured sphere the generators commute, for every `q`. -/
theorem sphere_gen_mul_gen (q : ℂˣ) (i j : Fin 3) :
    sphere.toChekhovFockFraction q (ChekhovFock.gen q sphere.side i) *
        sphere.toChekhovFockFraction q (ChekhovFock.gen q sphere.side j) =
      sphere.toChekhovFockFraction q (ChekhovFock.gen q sphere.side j) *
        sphere.toChekhovFockFraction q (ChekhovFock.gen q sphere.side i) := by
  rw [← map_mul, ← map_mul, ChekhovFock.gen_mul_gen, edgeForm_sphere, mul_zero, zpow_zero,
    Units.val_one, one_smul]

/-- The fraction algebra is strictly larger than the Chekhov–Fock algebra: on the
thrice-punctured sphere the inverse of `1 + X 0` is not a Laurent polynomial, since the algebra
map sending the monomial with exponents `k` to `(-1) ^ k 0` kills `1 + X 0`. -/
theorem sphere_toChekhovFockFraction_not_surjective (q : ℂˣ) :
    ¬ Function.Surjective (sphere.toChekhovFockFraction q) := by
  intro h
  have hi : (Pi.single 0 1 : Fin 3 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have hne : (1 : QuantumTorus ℂ q (edgeForm sphere.side)) +
      e q (edgeForm sphere.side) (Pi.single 0 1) ≠ 0 := by
    have h0 := one_add_smul_e_ne_zero (q := q) (ω := edgeForm sphere.side) (1 : ℂ) hi
    rwa [one_smul] at h0
  have h' : Function.Surjective (toFractionField q (edgeForm sphere.side)) := h
  obtain ⟨t, ht⟩ := h' (toFractionField q (edgeForm sphere.side)
    ((1 : QuantumTorus ℂ q (edgeForm sphere.side)) +
      e q (edgeForm sphere.side) (Pi.single 0 1)))⁻¹
  have h1 : QuantumTorus.toFractionField q (edgeForm sphere.side)
      (t * ((1 : QuantumTorus ℂ q (edgeForm sphere.side)) +
        e q (edgeForm sphere.side) (Pi.single 0 1))) =
      QuantumTorus.toFractionField q (edgeForm sphere.side) 1 := by
    rw [map_mul, map_one]
    exact (congrArg (· * _) ht).trans (inv_mul_cancel₀ (toFractionField_ne_zero hne))
  have hmul : ∀ a b : Fin 3 → ℤ, ((-1 : ℂ) ^ a 0) * (-1 : ℂ) ^ b 0 =
      (((q ^ edgeForm sphere.side a b : ℂˣ) : ℂ)) • (-1 : ℂ) ^ (a + b) 0 := by
    intro a b
    rw [edgeForm_sphere, zpow_zero, Units.val_one, one_smul, Pi.add_apply,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have h2 := congrArg (QuantumTorus.lift (fun k : Fin 3 → ℤ => (-1 : ℂ) ^ k 0) hmul (by simp))
    (toFractionField_injective h1)
  simp only [map_mul, map_add, map_one, lift_e] at h2
  norm_num at h2

/-- The same for the bare function: not every element of the fraction algebra of the
thrice-punctured sphere is a fraction with denominator `1`. -/
theorem sphere_of_not_surjective (q : ℂˣ) :
    ¬ Function.Surjective (IdealTriangulation.ChekhovFockFraction.of sphere q) :=
  sphere_toChekhovFockFraction_not_surjective q

end Surface.ChekhovFockFractionSanity
