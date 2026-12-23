import Canon.Published2.QuantumTorus.Variable
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Skein.Muller.Torus
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests of the basis variables of a quantum torus

* The relations for the quantum torus of an antisymmetric integer matrix, and the universal
  property: the basis variables and these relations present the algebra.
* The variables are invertible and pairwise distinct; the normalized monomial of two variables is
  their product up to a power of the parameter.
* Two variables that do not commute.
* The generators of the Muller algebra of a triangulated surface.
-/

namespace Published2.QuantumTorus.BasisVariableSanity

open Skein Skein.QuantumTorus Cluster.TorusModel

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)

/-- In the quantum torus of an antisymmetric integer matrix `A` the variables satisfy
`x i * x j = (q ^ 2) ^ A i j • (x j * x i)`. -/
theorem basisVariable_mul [Fintype ι] (A : Matrix ι ι ℤ) (hA : ∀ i j, A j i = -A i j) (i j : ι) :
    basisVariable (R := R) q (form A) i * basisVariable q (form A) j =
      (((q ^ 2) ^ A i j : Rˣ) : R) •
        (basisVariable q (form A) j * basisVariable q (form A) i) := by
  rw [basisVariable, basisVariable, e_mul_e_comm, form_single, form_single, hA i j, sub_neg_eq_add,
    ← two_mul, zpow_mul]
  rfl

/-- The presentation: for an antisymmetric integer matrix `A` and invertible elements `u i` of an
algebra with `u i * u j = (q ^ 2) ^ A i j • (u j * u i)` there is exactly one algebra map from the
quantum torus with `x i ↦ u i`. -/
theorem existsUnique_algHom [Fintype ι] (A : Matrix ι ι ℤ) (hA : ∀ i j, A j i = -A i j)
    {B : Type*} [Ring B] [Algebra R B] (u : ι → Bˣ)
    (hu : ∀ i j, (u i : B) * u j = (((q ^ 2) ^ A i j : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : Skein.QuantumTorus R q (form A) →ₐ[R] B, ∀ i, φ (basisVariable q (form A) i) = u i := by
  refine existsUnique_algHom_single q (form A) (fun a b => ?_) u fun i j => ?_
  · have hT : A.transpose = -A := Matrix.ext fun i j => hA i j
    rw [form_apply, form_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  · rw [form_single, zpow_mul]
    exact hu i j

/-- The variables are invertible. -/
theorem isUnit_basisVariable (ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ) (i : ι) :
    IsUnit (basisVariable (R := R) q ω i) :=
  isUnit_e _

/-- Different indices give different variables, over a non-trivial ring. -/
theorem basisVariable_injective [Nontrivial R] (ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ) :
    Function.Injective (basisVariable (R := R) q ω) := fun i j h => by
  have h1 := congrFun (e_injective h) i
  rw [Pi.single_eq_same] at h1
  by_contra hij
  rw [Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

/-- In the quantum torus with two variables and `x 0 * x 1 = q ^ 2 • (x 1 * x 0)`, the normalized
monomial with the exponents `(1, 1)` is `q⁻¹ • (x 0 * x 1)`. -/
theorem e_one_one :
    e (R := R) q (form !![0, 1; -1, 0]) ![1, 1] =
      ((q⁻¹ : Rˣ) : R) • (basisVariable q (form !![0, 1; -1, 0]) 0 *
        basisVariable q (form !![0, 1; -1, 0]) 1) := by
  have h1 : (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℤ) = ![1, 1] := by decide
  have h2 : form !![0, 1; -1, 0] (Pi.single 0 1) (Pi.single 1 1 : Fin 2 → ℤ) = 1 := by decide
  rw [basisVariable, basisVariable, e_mul_e, h1, h2, zpow_one, smul_smul, Units.inv_mul, one_smul]

/-- For the rational parameter `2` the two variables do not commute. -/
theorem not_commute (q : ℚˣ) (hq : (q : ℚ) = 2) :
    ¬ Commute (basisVariable q (form !![0, 1; -1, 0]) (0 : Fin 2))
      (basisVariable q (form !![0, 1; -1, 0]) 1) := by
  intro h
  have h2 : form !![0, 1; -1, 0] (Pi.single 0 1) (Pi.single 1 1 : Fin 2 → ℤ) = 1 := by decide
  have h3 : form !![0, 1; -1, 0] (Pi.single 1 1) (Pi.single 0 1 : Fin 2 → ℤ) = -1 := by decide
  have h1 := h.eq
  rw [basisVariable, basisVariable, e_mul_e, e_mul_e, h2, h3, add_comm (Pi.single 1 1)] at h1
  have h4 := smul_e_injective _ h1
  norm_num [hq, Units.val_zpow_eq_zpow_val] at h4

/-- The generators of the Muller algebra of a triangulated surface are the basis variables of the
quantum torus of its vertex matrix. -/
theorem basisVariable_mullerTorus {S : Type*} [TopologicalSpace S] {F : Type*} [Fintype F]
    [Fintype ι] (r : Rˣ) (T : Surface.IdealTriangulation S F ι) (a : ι) :
    basisVariable (r ^ 4) (form T.vertexMatrix) a =
      Surface.IdealTriangulation.MullerTorus.gen (R := R) r T a :=
  rfl

end Published2.QuantumTorus.BasisVariableSanity
