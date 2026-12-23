import Canon.StatementNotions.WebsterWilliamson.BraidSpace
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The space of the diagram of a closed braid

The closure of a braid word has a general linear group of rank two for each letter, an invertible
number for each strand of the closure, and a group that consists of an invertible number for each
edge of the diagram. An edge acts on the matrices of the letters at its two ends. The homotopy
quotient is formed with the nonzero vectors of a Hilbert space, one for each strand on each level.
The Frobenius map of characteristic two lifts to the complex numbers, and acts on this quotient.

## Main definitions

* `WebsterWilliamson.frobeniusLift R`: a map from `GL₂(R)` to itself, which is the Frobenius map if
  `R` has characteristic two.
* `WebsterWilliamson.edgeGroup w`: the invertible numbers on the edges.
* `WebsterWilliamson.DiagramSpace w`: the homotopy quotient.
* `WebsterWilliamson.DiagramSpace.wall a`: the closed subset where the matrix of the letter `a` is
  triangular.
-/

open scoped lp
open Soergel

noncomputable section

namespace WebsterWilliamson

section Lift

variable {R : Type*} [CommRing R] (x : GL (Fin 2) R)

/-- A matrix whose entries are integral polynomials in the entries of an invertible matrix and the
inverse of its determinant. -/
def liftMatrix : Matrix (Fin 2) (Fin 2) R :=
  !![x 0 0 ^ 2 * (x 0 0 * x 1 1 - 3 * x 0 1 * x 1 0) * ↑x.det⁻¹,
    x 0 1 ^ 2 * (x 0 1 * x 1 0 - 3 * x 0 0 * x 1 1) * ↑x.det⁻¹; x 1 0 ^ 2, x 1 1 ^ 2]

theorem det_mul_inv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (↑x.det⁻¹ : R) = 1 :=
  (congrArg (· * _) (Matrix.det_fin_two x.1).symm).trans x.det.mul_inv

theorem isUnit_det_liftMatrix : IsUnit (liftMatrix x).det := by
  have h : (x.det : R) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := Matrix.det_fin_two x.1
  convert (x.det ^ 2).isUnit
  rw [liftMatrix, Matrix.det_fin_two_of, Units.val_pow_eq_pow_val, h]
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) ^ 2 * det_mul_inv x

/-- In characteristic two the entries of the matrix are squares. -/
theorem liftMatrix_apply [CharP R 2] (i j : Fin 2) : liftMatrix x i j = frobenius R 2 (x i j) := by
  have h : (2 : R) = 0 := CharP.ofNat_eq_zero R 2
  fin_cases i <;> fin_cases j
  · change x 0 0 ^ 2 * (x 0 0 * x 1 1 - 3 * x 0 1 * x 1 0) * ↑x.det⁻¹ = x 0 0 ^ 2
    linear_combination x 0 0 ^ 2 * det_mul_inv x - x 0 0 ^ 2 * x 0 1 * x 1 0 * ↑x.det⁻¹ * h
  · change x 0 1 ^ 2 * (x 0 1 * x 1 0 - 3 * x 0 0 * x 1 1) * ↑x.det⁻¹ = x 0 1 ^ 2
    linear_combination x 0 1 ^ 2 * det_mul_inv x +
      x 0 1 ^ 2 * (x 0 1 * x 1 0 - 2 * x 0 0 * x 1 1) * ↑x.det⁻¹ * h
  · rfl
  · rfl

variable (R) in
/-- A map from `GL₂(R)` to itself that is the Frobenius map if `R` has characteristic two. -/
def frobeniusLift : {f : GL (Fin 2) R → GL (Fin 2) R //
    ∀ [CharP R 2] (x : GL (Fin 2) R) (i j : Fin 2), f x i j = frobenius R 2 (x i j)} :=
  ⟨fun x ↦ .mk'' (liftMatrix x) (isUnit_det_liftMatrix x), fun x ↦ liftMatrix_apply x⟩

end Lift

/-- A map to `GL₂(ℂ)` is continuous if its entries are. -/
theorem continuous_gl {X : Type*} [TopologicalSpace X] {f : X → GL (Fin 2) ℂ}
    (h : ∀ i j, Continuous fun x ↦ f x i j) : Continuous f := by
  have h' : Continuous fun x ↦ (f x).1 := continuous_matrix h
  refine Units.continuous_iff.2 ⟨h', ?_⟩
  simp_rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  exact (h'.matrix_det.inv₀ fun x ↦ (f x).det.ne_zero).smul h'.matrix_adjugate

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The invertible numbers on the edges of the diagram: one for each strand before, between and
after the letters, equal on both sides of a letter that does not involve the strand. -/
def edgeGroup : Subgroup (Fin (w.length + 1) → Fin n → ℂˣ) where
  carrier := {t | ∀ (a : Fin w.length) (q : Fin n), q ≠ lo n (w.get a).1 → q ≠ hi n (w.get a).1 →
    t a.castSucc q = t a.succ q}
  mul_mem' ht hs a q h h' := congrArg₂ (· * ·) (ht a q h h') (hs a q h h')
  one_mem' _ _ _ _ := rfl
  inv_mem' ht a q h h' := congrArg (·⁻¹) (ht a q h h')

/-- The diagonal matrix of the numbers of the two strands of a letter. -/
def block (i : Fin (n - 1)) : (Fin n → ℂˣ) →* GL (Fin 2) ℂ where
  toFun t := ⟨.diagonal ![t (lo n i), t (hi n i)], .diagonal ![↑(t (lo n i))⁻¹, ↑(t (hi n i))⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' t s := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem block_mul_apply (i : Fin (n - 1)) (t s : Fin n → ℂˣ) (x : GL (Fin 2) ℂ) (j k : Fin 2) :
    (block i t * x * (block i s)⁻¹) j k = ![(t (lo n i) : ℂ), t (hi n i)] j * x j k *
      ![(↑(s (lo n i))⁻¹ : ℂ), ↑(s (hi n i))⁻¹] k :=
  (Matrix.mul_diagonal ..).trans (congrArg (· * _) (Matrix.diagonal_mul ..))

/-- The lift of the Frobenius map takes products with diagonal matrices to products with their
squares. -/
theorem frobeniusLift_block_mul (i : Fin (n - 1)) (t s : Fin n → ℂˣ) (x : GL (Fin 2) ℂ) :
    (frobeniusLift ℂ).1 (block i t * x * (block i s)⁻¹) =
      block i (t ^ 2) * (frobeniusLift ℂ).1 x * (block i (s ^ 2))⁻¹ := by
  have h (t : Fin n → ℂˣ) : (block i t).1.det = t (lo n i) * t (hi n i) :=
    Matrix.det_diagonal.trans (by simp)
  have h' := block_mul_apply i t s x
  ext j k
  rw [block_mul_apply]
  fin_cases j <;> fin_cases k
  all_goals
    simp [frobeniusLift, liftMatrix, h, h']
    try field_simp

/-- A matrix for each letter, an invertible number for each strand of the closure, and a nonzero
vector of Hilbert space for each strand before, between and after the letters. -/
def DiagramPoint : Type :=
  ((Fin w.length → GL (Fin 2) ℂ) × (Fin n → ℂˣ)) ×
    (Fin (w.length + 1) → Fin n → {z : ℓ²(ℕ, ℂ) // z ≠ 0})

instance : TopologicalSpace (DiagramPoint w) := instTopologicalSpaceProd

variable {w}

/-- The matrix of a letter is multiplied by the numbers before it from the left and by the inverses
of those after it from the right. The number of a strand of the closure is multiplied by the last
number of the strand and divided by the first one. -/
instance : MulAction (edgeGroup w) (DiagramPoint w) where
  smul t x :=
    ((fun a ↦ block (w.get a).1 (t.1 a.castSucc) * x.1.1 a * (block (w.get a).1 (t.1 a.succ))⁻¹,
        fun q ↦ t.1 (Fin.last _) q * x.1.2 q / t.1 0 q),
      fun a q ↦ ⟨(t.1 a q : ℂ) • (x.2 a q).1, smul_ne_zero (Units.ne_zero _) (x.2 a q).2⟩)
  one_smul x := by
    refine Prod.ext (Prod.ext (funext fun a ↦ ?_) (funext fun q ↦ ?_))
      (funext fun a ↦ funext fun q ↦ Subtype.ext ?_)
    · change block _ 1 * _ * (block _ 1)⁻¹ = _
      rw [map_one, inv_one, one_mul, mul_one]
    · exact (div_one _).trans (one_mul _)
    · exact one_smul ℂ _
  mul_smul t s x := by
    refine Prod.ext (Prod.ext (funext fun a ↦ ?_) (funext fun q ↦ ?_))
      (funext fun a ↦ funext fun q ↦ Subtype.ext ?_)
    · change block _ (t.1 _ * s.1 _) * x.1.1 a * (block _ (t.1 _ * s.1 _))⁻¹ =
        block _ _ * (block _ _ * x.1.1 a * (block _ _)⁻¹) * (block _ _)⁻¹
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      simp only [mul_assoc]
    · change (t.1 (Fin.last _) q * s.1 (Fin.last _) q) * x.1.2 q / (t.1 0 q * s.1 0 q) =
        t.1 (Fin.last _) q * (s.1 (Fin.last _) q * x.1.2 q / s.1 0 q) / t.1 0 q
      rw [mul_assoc, mul_div_assoc', div_div, mul_comm (t.1 0 q)]
    · exact mul_smul _ _ _

namespace DiagramPoint

theorem continuous_matrix (a : Fin w.length) : Continuous fun x : DiagramPoint w ↦ x.1.1 a :=
  (continuous_apply a).comp (continuous_fst.comp continuous_fst)

theorem continuous_entry (a : Fin w.length) (i j : Fin 2) :
    Continuous fun x : DiagramPoint w ↦ x.1.1 a i j :=
  (continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply _ (continuous_matrix a) i)

theorem continuous_vector (a : Fin (w.length + 1)) (q : Fin n) :
    Continuous fun x : DiagramPoint w ↦ (x.2 a q).1 :=
  continuous_subtype_val.comp ((continuous_apply q).comp
    ((continuous_apply a).comp continuous_snd))

/-- The Frobenius map on the matrices, and the squares of all other coordinates. -/
def frobenius (x : DiagramPoint w) : DiagramPoint w :=
  ((fun a ↦ (frobeniusLift ℂ).1 (x.1.1 a), x.1.2 ^ 2),
    fun a q ↦ ⟨square (x.2 a q).1, square_ne_zero (x.2 a q).2⟩)

theorem continuous_frobenius : Continuous (frobenius : DiagramPoint w → DiagramPoint w) := by
  refine .prodMk (.prodMk (continuous_pi fun a ↦ continuous_gl fun i j ↦ ?_)
    ((continuous_snd.comp continuous_fst).pow 2))
    (continuous_pi fun a ↦ continuous_pi fun q ↦
      .subtype_mk (continuous_square.comp (continuous_vector a q)) _)
  have h (i j : Fin 2) := continuous_entry a i j
  have h' : Continuous fun x : DiagramPoint w ↦ ((x.1.1 a).det⁻¹ : ℂˣ).1 :=
    Units.continuous_val.comp
      (Matrix.GeneralLinearGroup.continuous_det.comp (continuous_matrix a)).inv
  fin_cases i <;> fin_cases j
  · exact (((h 0 0).pow 2).mul (((h 0 0).mul (h 1 1)).sub
      ((continuous_const.mul (h 0 1)).mul (h 1 0)))).mul h'
  · exact (((h 0 1).pow 2).mul (((h 0 1).mul (h 1 0)).sub
      ((continuous_const.mul (h 0 0)).mul (h 1 1)))).mul h'
  · exact (h 1 0).pow 2
  · exact (h 1 1).pow 2

theorem frobenius_smul (t : edgeGroup w) (x : DiagramPoint w) :
    (t • x).frobenius = t ^ 2 • x.frobenius :=
  Prod.ext (Prod.ext (funext fun _ ↦ frobeniusLift_block_mul _ _ _ _) (funext fun _ ↦
    (div_pow _ _ 2).trans (congrArg₂ (· / ·) (mul_pow _ _ 2) rfl)))
      (funext fun _ ↦ funext fun _ ↦ Subtype.ext (square_smul _ _))

theorem smul_entry_eq_zero_iff (t : edgeGroup w) (x : DiagramPoint w) (a : Fin w.length) :
    (t • x).1.1 a 1 0 = 0 ↔ x.1.1 a 1 0 = 0 := by
  rw [show (t • x).1.1 a 1 0 = _ from block_mul_apply ..]
  simp

end DiagramPoint

variable (w) in
/-- The homotopy quotient of the matrices and numbers of the diagram by the group of the edges. -/
def DiagramSpace : Type := MulAction.orbitRel.Quotient (edgeGroup w) (DiagramPoint w)

namespace DiagramSpace

instance : TopologicalSpace (DiagramSpace w) := instTopologicalSpaceQuotient

/-- The Frobenius map. -/
def frobenius : C(DiagramSpace w, DiagramSpace w) where
  toFun := Quotient.map DiagramPoint.frobenius fun _ x ⟨t, ht⟩ ↦
    ⟨t ^ 2, (x.frobenius_smul t).symm.trans (congrArg _ ht)⟩
  continuous_toFun := DiagramPoint.continuous_frobenius.quotient_map' _

/-- The closed subset where the matrix of the letter `a` is triangular. -/
def wall (a : Fin w.length) : TopologicalSpace.Closeds (DiagramSpace w) where
  carrier := {y | Quotient.lift (fun x : DiagramPoint w ↦ x.1.1 a 1 0 = 0) (by
    rintro _ x ⟨t, rfl⟩
    exact propext (x.smul_entry_eq_zero_iff t a)) y}
  isClosed' := isQuotientMap_quot_mk.isClosed_preimage.1
    (isClosed_eq (DiagramPoint.continuous_entry a 1 0) continuous_const)

theorem preimage_wall (a : Fin w.length) :
    frobenius ⁻¹' (wall a : Set (DiagramSpace w)) = wall a := by
  ext ⟨x⟩
  exact pow_eq_zero_iff two_ne_zero

end DiagramSpace

end WebsterWilliamson
