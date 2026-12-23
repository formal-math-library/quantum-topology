import Canon.Published2.LieSuper.StructureForm
import Canon.LieSuper.TensorCoeff.Sanity

/-!
# Tests for the structure form of a metrized Lie superalgebra
-/

namespace Published2.LieSuper.StructureFormSanity

open LieSuperalgebraB LieSuperalgebraB.Witness LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity Matrix

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

/-- The value at three vectors. -/
theorem structureForm_apply (x y z : L) : structureForm g B x y z = -B (g.bracket x y) z := rfl

/-- The tensor of a Jacobi diagram for a metrized Lie superalgebra is computed by putting the
structure form at every trivalent vertex. -/
theorem tensorCoeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : g.HomogeneousBasis ι) {n m : ℕ}
    (D : Jacobi.Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    g.tensorCoeff B b D a = Jacobi.Diagram.superStateSum b.degree (casimirMatrix B b.basis)
      (fun i j k => structureForm g B (b.basis i) (b.basis j) (b.basis k)) D a := rfl

/-- Exchanging the first two of three homogeneous vectors changes the sign, and two odd vectors give
another sign. -/
theorem structureForm_swap {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) (z : L) :
    structureForm g B x y z = -((-1) ^ (i.val * j.val) * structureForm g B y x z) := by
  simp [structureForm_apply, g.bracket_skew i j x y hx hy]

/-- For a metrized Lie superalgebra the structure form does not change under cyclic permutations, up
to the sign of moving the last vector past the first two. -/
theorem structureForm_rotate (h : g.IsMetrized B) {i j k : ZMod 2} {x y z : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) (hz : z ∈ g.part k) :
    structureForm g B x y z = (-1) ^ ((i + j).val * k.val) * structureForm g B z x y := by
  rw [structureForm_apply, structureForm_apply,
    h.supersymmetric (i + j) k _ z (g.bracket_mem i j x y hx hy) hz, ← h.invariant z x y, mul_neg]

/-- The structure form of a metrized Lie superalgebra is invariant: the action of a homogeneous
vector `w` on the three arguments, with its signs, gives zero. -/
theorem structureForm_invariant (h : g.IsMetrized B) {a i j : ZMod 2} {w x y : L}
    (hw : w ∈ g.part a) (hx : x ∈ g.part i) (hy : y ∈ g.part j) (z : L) :
    structureForm g B (g.bracket w x) y z +
      (-1) ^ (a.val * i.val) * structureForm g B x (g.bracket w y) z +
      (-1) ^ (a.val * (i + j).val) * structureForm g B x y (g.bracket w z) = 0 := by
  have h1 := congrArg (B · z) (g.jacobi a i j w x y hw hx hy)
  have h2 := congrArg (B · z) (g.bracket_skew (a + i) j _ y (g.bracket_mem a i w x hw hx) hy)
  have h3 := congrArg (fun v => B (g.bracket x v) z) (g.bracket_skew j a y w hy hw)
  have h4 := congrArg (B · z) (g.bracket_skew a (i + j) w _ hw (g.bracket_mem i j x y hx hy))
  have h5 := h.invariant (g.bracket x y) w z
  simp only [map_add, map_neg, map_smul, map_zero, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h1 h2 h3 h4
  have e1 : (-1 : R) ^ (j.val * a.val) * (-1) ^ (j.val * a.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have e2 : (-1 : R) ^ ((a + i).val * j.val) = (-1) ^ (j.val * a.val) * (-1) ^ (i.val * j.val) := by
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases i with rfl | rfl <;>
      rcases zmod_two_cases j with rfl | rfl <;>
      simp [ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from rfl]
  simp only [structureForm_apply, ← h5]
  linear_combination (-1) ^ (j.val * a.val) * h1 - h2 -
    (-1) ^ (j.val * a.val) * (-1) ^ (a.val * i.val) * h3 - h4 -
    (B (g.bracket w (g.bracket x y)) z - (-1) ^ (a.val * i.val) * B (g.bracket x (g.bracket w y)) z) *
      e1 + B (g.bracket y (g.bracket w x)) z * e2

/-- For the rotation algebra with the dot product the structure form is minus the determinant of
three vectors. -/
theorem structureForm_rotation (x y z : Fin 3 → ℚ) :
    structureForm rotation dotForm x y z = -(Matrix.of ![x, y, z]).det := by
  rw [structureForm_apply, rotation_bracket, dotForm_apply, dotProduct_comm,
    triple_product_permutation, triple_product_eq_det]
  rfl

/-- For `gl(1|1)` with the supertrace form the two odd matrix units and an even one give `-1`, in
both orders of the odd ones. -/
theorem structureForm_gl11 :
    structureForm gl11 strForm !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0] = -1 ∧
      structureForm gl11 strForm !![0, 0; 1, 0] !![0, 1; 0, 0] !![1, 0; 0, 0] = -1 := by
  constructor <;> simp [structureForm_apply, gl11_bracket_apply, strForm_apply]

end Published2.LieSuper.StructureFormSanity
