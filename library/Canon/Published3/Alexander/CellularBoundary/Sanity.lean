/-
Tests for the cellular boundary map of a group presentation.
-/
import Canon.Published3.Alexander.CellularBoundary
import Canon.Lemmas.Alexander.FoxCalculus
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for `Published3.cellularBoundary`

* The rules of the source for the chain of a word.
* The value of the source on the relators `[x_j, y x_k y⁻¹]`.
* The boundary of a boundary is zero.
* The universal covering of the projective plane: its two 2-cells form a sphere.
-/

namespace Published3.CellularBoundaryTest

open FreeGroup (of)

variable {α ι R : Type*} [DecidableEq α] [Ring R]

/-- The chain of the edges of a word. -/
noncomputable def chain (φ : FreeGroup α →* R) (w : FreeGroup α) : α → R :=
  cellularBoundary φ (fun _ : Unit => w) (Finsupp.single () 1)

/-- The boundary of the 2-cell `f_i` is the chain of the relator `r_i`. -/
theorem apply_single (φ : FreeGroup α →* R) (r : ι → FreeGroup α) (i : ι) :
    cellularBoundary φ r (Finsupp.single i 1) = chain φ (r i) := by
  have h : chain φ (r i) = foxJacobian φ (fun _ : Unit => r i) () :=
    (Finsupp.linearCombination_single R _ _).trans (one_smul R _)
  exact ((Finsupp.linearCombination_single R _ _).trans (one_smul R _)).trans h.symm

/-- The coefficients are the images of the Fox derivatives. -/
theorem chain_apply (φ : FreeGroup α →* R) (w : FreeGroup α) (j : α) :
    chain φ w j = MonoidAlgebra.lift ℤ R (FreeGroup α) φ
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)) :=
  congrFun ((Finsupp.linearCombination_single R _ _).trans (one_smul R _)) j

/-- The first rule of the source: the empty word has the chain `0`. -/
theorem chain_one (φ : FreeGroup α →* R) : chain φ 1 = 0 := by
  ext j
  rw [chain_apply, map_one, FreeGroup.foxDerivative_one, map_zero, Pi.zero_apply]

/-- The chain of a word in two parts: the second part starts where the first one ends. -/
theorem chain_mul (φ : FreeGroup α →* R) (u v : FreeGroup α) :
    chain φ (u * v) = chain φ u + φ u • chain φ v := by
  ext j
  rw [Pi.add_apply, Pi.smul_apply, chain_apply, chain_apply, chain_apply,
    FreeGroup.foxDerivative_of_mul, map_add, map_mul, MonoidAlgebra.lift_of, smul_eq_mul]

/-- The chain of a generator is its edge. -/
theorem chain_of (φ : FreeGroup α →* R) (x : α) : chain φ (of x) = Pi.single x 1 := by
  ext j
  rw [chain_apply, FreeGroup.foxDerivative_of_of, Pi.single_apply]
  by_cases h : x = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The second rule of the source: `[x w] = [x] + φ(x) [w]`. -/
theorem chain_of_mul (φ : FreeGroup α →* R) (x : α) (w : FreeGroup α) :
    chain φ (of x * w) = Pi.single x 1 + φ (of x) • chain φ w := by
  rw [chain_mul, chain_of]

/-- The third rule of the source: `[x⁻¹ w] = φ(x)⁻¹ ([w] - [x])`. -/
theorem chain_inv_mul (φ : FreeGroup α →* R) (x : α) (w : FreeGroup α) :
    chain φ ((of x)⁻¹ * w) = φ (of x)⁻¹ • (chain φ w - Pi.single x 1) := by
  have h := chain_of_mul φ x ((of x)⁻¹ * w)
  rw [mul_inv_cancel_left] at h
  rw [h, add_sub_cancel_left, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- The 2-cell of the relator `x²` has the boundary `[x] + φ(x) [x]`. -/
theorem square (φ : FreeGroup Unit →* R) :
    cellularBoundary φ (fun _ : Unit => of () * of ()) (Finsupp.single () 1) () =
      1 + φ (of ()) := by
  rw [apply_single, chain_mul, chain_of]
  simp

/-- The same with rational coefficients. -/
theorem square_rat (φ : FreeGroup Unit →* ℚ) :
    cellularBoundary φ (fun _ : Unit => of () * of ()) (Finsupp.single () 1) () = 1 + φ (of ()) :=
  square φ

/-- The boundary of a boundary is zero: an edge `[x_j]` runs from the vertex `1` to `φ(x_j)`, and
the relators are closed. -/
theorem boundary_boundary [Fintype α] (φ : FreeGroup α →* R) (r : ι → FreeGroup α)
    (hr : ∀ i, φ (r i) = 1) (c : ι →₀ R) :
    ∑ j, cellularBoundary φ r c j * (φ (of j) - 1) = 0 := by
  have h1 : ∀ w, ∑ j, chain φ w j * (φ (of j) - 1) = φ w - 1 := fun w => by
    have h := congrArg (MonoidAlgebra.lift ℤ R (FreeGroup α) φ)
      (FreeGroup.of_sub_one_eq_sum_foxDerivative w)
    simp only [map_sub, map_sum, map_mul, MonoidAlgebra.lift_of, map_one] at h
    simp only [chain_apply, h]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | single i a =>
    have h2 : cellularBoundary φ r (Finsupp.single i a) = a • chain φ (r i) := by
      rw [← apply_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [h2, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, hr, sub_self,
      mul_zero]

/-- The value of the source: for `x_j`, `x_k` with the value `q` and `y` with the value `t`, the
2-cell of the relator `[x_j, y x_k y⁻¹]`, where `[a, b] = a⁻¹ b⁻¹ a b`, has the boundary
`(q⁻¹ - q⁻²) (-[x_j] + t [x_k] - (q - 1) [y])`. -/
theorem source_value (q t : ℚ) (hq : q ≠ 0) (ht : t ≠ 0) (φ : FreeGroup (Fin 3) →* ℚ)
    (h0 : φ (of 0) = q) (h1 : φ (of 1) = q) (h2 : φ (of 2) = t) :
    chain φ ((of 0)⁻¹ * (of 2 * of 1 * (of 2)⁻¹)⁻¹ * of 0 * (of 2 * of 1 * (of 2)⁻¹)) =
      (q⁻¹ - q⁻¹ ^ 2) •
        (-Pi.single 0 1 + t • Pi.single 1 1 - (q - 1) • Pi.single 2 1 : Fin 3 → ℚ) := by
  have hi : ∀ w, φ w⁻¹ = (φ w)⁻¹ := fun w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  have hc : ∀ w, chain φ w⁻¹ = -((φ w)⁻¹ • chain φ w) := fun w => by
    have h := chain_mul φ w⁻¹ w
    rw [inv_mul_cancel, chain_one, hi] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  simp only [chain_mul, hc, chain_of, map_mul, hi, h0, h1, h2]
  ext j
  fin_cases j <;> simp <;> field_simp <;> ring

/-- The class of a word in the generator `x` of the fundamental group `ℤ / 2` of the projective
plane, as an element of the group ring. -/
noncomputable def planeClass : FreeGroup Unit →* MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
  (MonoidAlgebra.of ℤ _).comp (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)

/-- The universal covering of the projective plane, the complex of the relator `x²`: its two 2-cells
have the boundary `[x] + x [x]`, and the cycles are the multiples of the difference of the two
2-cells, which is the fundamental class of a sphere. -/
theorem projective_plane (a b : ℤ) :
    cellularBoundary planeClass (fun _ : Unit => of () * of ())
        (Finsupp.single () (MonoidAlgebra.single (Multiplicative.ofAdd 0) a +
          MonoidAlgebra.single (Multiplicative.ofAdd 1) b)) = 0 ↔ a + b = 0 := by
  have hx : planeClass (of ()) = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
    simp [planeClass]
  have h : ∀ c, cellularBoundary planeClass (fun _ : Unit => of () * of ())
      (Finsupp.single () c) () =
        c * (1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) := fun c => by
    rw [show Finsupp.single () c = c • Finsupp.single () 1 by simp, map_smul, Pi.smul_apply,
      square, hx, smul_eq_mul]
  rw [funext_iff, Unique.forall_iff, show (default : Unit) = () from rfl, h]
  have h1 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := rfl
  have h2 : (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 2)) a +
      MonoidAlgebra.single (Multiplicative.ofAdd 1) b) *
        (1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
      MonoidAlgebra.single 1 (a + b) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (a + b) := by
    rw [mul_add, mul_one, add_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, h1,
      ofAdd_zero, one_mul, mul_one, mul_one, MonoidAlgebra.single_add, MonoidAlgebra.single_add]
    abel
  rw [h2]
  constructor
  · intro e
    have := congrArg (fun u => u.coeff 1) e
    simpa using this
  · intro e
    rw [e]
    simp

end Published3.CellularBoundaryTest
