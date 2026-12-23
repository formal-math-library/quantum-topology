/-
The orientation of four vectors of the light cone.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Shape
import Mathlib.LinearAlgebra.Determinant

/-!
# Positive quadruples of null vectors

In the coordinates height and Klein coordinates, four null vectors of the cone have positive
determinant exactly when their ideal points are the vertices of a positive tetrahedron.  Congruences
have positive determinant, so Möbius transformations preserve positive tetrahedra.

## Main results

* `SpineCalculus.isPositiveTetrahedron_iff_coneDet_pos`
* `SpineCalculus.isPositiveTetrahedron_moebius_iff`
* `SpineCalculus.exists_coneDet_pos`: independent vectors have a positive order.
-/

noncomputable section

open Complex Hyperbolic Hyperbolic.SiteCells Function SpineCalculus.EpsteinPenner
open scoped OnePoint MatrixGroups Matrix

namespace SpineCalculus

/-- Height and the three Klein coordinates. -/
def frameEquiv : Space ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.vecCons (height x) (kleinMap x)
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  invFun f := ((f 0 + f 3) / 2, (f 0 - f 3) / 2, ⟨f 1 / 2, f 2 / 2⟩)
  left_inv x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [height, kleinMap]
  right_inv f := by
    ext i
    fin_cases i <;> simp [height, kleinMap] <;> ring

/-- The basis of the coordinates height and Klein coordinates. -/
def frameBasis : Module.Basis (Fin 4) ℝ Space := Module.Basis.ofEquivFun frameEquiv

/-- The determinant of four vectors in the coordinates height and Klein coordinates. -/
def coneDet (v : Fin 4 → Space) : ℝ := frameBasis.det v

/-- The determinant as that of the matrix of coordinates. -/
theorem coneDet_eq_det (v : Fin 4 → Space) :
    coneDet v = (Matrix.of fun i => frameEquiv (v i)).det := by
  rw [coneDet, Module.Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- A linear map multiplies the determinant by its determinant. -/
theorem coneDet_map (L : Space →ₗ[ℝ] Space) (v : Fin 4 → Space) :
    coneDet (L ∘ v) = LinearMap.det L * coneDet v :=
  Module.Basis.det_comp frameBasis L v

/-- Permuting the vectors multiplies the determinant by the sign. -/
theorem coneDet_comp (v : Fin 4 → Space) (π : Equiv.Perm (Fin 4)) :
    coneDet (v ∘ π) = (Equiv.Perm.sign π : ℤ) * coneDet v := by
  rw [coneDet_eq_det, coneDet_eq_det, ← Matrix.det_permute]
  rfl

/-- Four vectors of positive determinant are linearly independent. -/
theorem linearIndependent_of_coneDet_ne_zero {v : Fin 4 → Space} (h : coneDet v ≠ 0) :
    LinearIndependent ℝ v :=
  ((frameBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 h)).1

/-- Linearly independent vectors have, in one of two orders, positive determinant. -/
theorem exists_coneDet_pos {v : Fin 4 → Space} (h : LinearIndependent ℝ v) :
    ∃ π : Equiv.Perm (Fin 4), 0 < coneDet (v ∘ π) := by
  have hne : coneDet v ≠ 0 := isUnit_iff_ne_zero.1 ((frameBasis.is_basis_iff_det).1
    ⟨h, h.span_eq_top_of_card_eq_finrank (by rw [finrank_space]; rfl)⟩)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨Equiv.swap 0 1, ?_⟩
    rw [coneDet_comp, Equiv.Perm.sign_swap (by decide)]
    simpa using hneg
  · exact ⟨Equiv.refl _, hpos⟩

/-- The coordinates of a null vector are a positive multiple of the null row of its point. -/
theorem frameEquiv_eq_smul_nullRow {v : Space} (hv : v ∈ causal) (hv0 : v ≠ 0)
    (hq : quad v = 0) :
    frameEquiv v = (height v / nullRow (homogeneousCoord (nullPoint v)).1
      (homogeneousCoord (nullPoint v)).2 0) •
        nullRow (homogeneousCoord (nullPoint v)).1 (homogeneousCoord (nullPoint v)).2 := by
  have hh := height_pos hv hv0
  have hN := normSq_homogeneousCoord_pos (nullPoint v)
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show height v = _ / _ * _
    rw [div_mul_cancel₀]
    exact hN.ne'
  · show kleinMap v j = _ / _ * _
    rw [div_mul_eq_mul_div, mul_div_assoc, ← kleinPoint_eq_nullRow,
      ← klein_eq_kleinPoint hv hv0 hq, klein, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hh.ne']

/-- **Null vectors have positive determinant exactly over positive tetrahedra.** -/
theorem isPositiveTetrahedron_iff_coneDet_pos {v : Fin 4 → Space} (hv : ∀ i, v i ∈ causal)
    (hv0 : ∀ i, v i ≠ 0) (hq : ∀ i, quad (v i) = 0) :
    IsPositiveTetrahedron (fun i => nullPoint (v i)) ↔ 0 < coneDet v := by
  set p := fun i => nullPoint (v i)
  set N := fun i => nullRow (homogeneousCoord (p i)).1 (homogeneousCoord (p i)).2 0
  have hN : ∀ i, 0 < N i := fun i => normSq_homogeneousCoord_pos _
  have hdet : coneDet v = (∏ i, height (v i) / N i) * pointsDet p := by
    rw [coneDet_eq_det, pointsDet, ← Matrix.det_mul_column]
    congr 1
    ext i j
    rw [Matrix.of_apply, frameEquiv_eq_smul_nullRow (hv i) (hv0 i) (hq i)]
    rfl
  rw [hdet, mul_pos_iff_of_pos_left
    (Finset.prod_pos fun i _ => div_pos (height_pos (hv i) (hv0 i)) (hN i)),
    pointsDet_eq_prod_mul_det, mul_pos_iff_of_pos_left (Finset.prod_pos fun i _ => hN i)]
  rfl

/-- The Möbius transformation of a matrix moves the point of a horoball vector. -/
theorem nullPoint_congruence_horoballVector (A G : SL(2, ℂ)) :
    nullPoint (congruence A (horoballVector G)) =
      moebiusAtInfinity A (nullPoint (horoballVector G)) := by
  rw [nullPoint_horoballVector, ← moebiusAtInfinity_mul, ← nullPoint_horoballVector,
    horoballVector, horoballVector, map_mul, Module.End.mul_apply]

/-- **Möbius transformations preserve positive tetrahedra.** -/
theorem isPositiveTetrahedron_moebius_iff (A : SL(2, ℂ)) (v : Fin 4 → OnePoint ℂ) :
    IsPositiveTetrahedron (moebiusAtInfinity A ∘ v) ↔ IsPositiveTetrahedron v := by
  choose G hG using fun i => exists_moebiusAtInfinity_infty_eq (v i)
  set w := fun i => horoballVector (G i)
  have hw : ∀ i, nullPoint (w i) = v i := fun i => (nullPoint_horoballVector _).trans (hG i)
  have hw' : ∀ i, congruence A (w i) = horoballVector (A * G i) := fun i => by
    simp only [w, horoballVector, map_mul, Module.End.mul_apply]
  have h1 : IsPositiveTetrahedron v ↔ 0 < coneDet w := by
    rw [← isPositiveTetrahedron_iff_coneDet_pos (fun i => (horoballVector_mem (G i)).1)
      (fun i => (horoballVector_mem (G i)).2.1) fun i => (horoballVector_mem (G i)).2.2]
    exact iff_of_eq (congrArg _ (funext hw).symm)
  have h2 : IsPositiveTetrahedron (moebiusAtInfinity A ∘ v) ↔
      0 < coneDet (congruence A ∘ w) := by
    rw [← isPositiveTetrahedron_iff_coneDet_pos
      (fun i => by rw [comp_apply, hw']; exact (horoballVector_mem _).1)
      (fun i => by rw [comp_apply, hw']; exact (horoballVector_mem _).2.1)
      fun i => by rw [comp_apply, hw']; exact (horoballVector_mem _).2.2]
    simp only [comp_apply, w, nullPoint_congruence_horoballVector, nullPoint_horoballVector, hG]
    rfl
  rw [h1, h2, coneDet_map, mul_pos_iff_of_pos_left (det_congruence_pos A)]

end SpineCalculus
