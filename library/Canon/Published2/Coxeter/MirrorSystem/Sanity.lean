import Canon.Published2.Coxeter.MirrorSystem
import Canon.Lemmas.Links2.Coxeter.ReflectionRepresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for mirrors that meet at submultiples of `π`

The basis vectors of the geometric representation of a Coxeter group are the normals of such mirrors
and give back this representation.  Two lines of the plane at the angle `π/m`, and two disjoint
lines of the hyperbolic plane, are examples.
-/

namespace Published2.Coxeter.MirrorSystemSanity

open LinearMap (BilinForm)
open CoxeterMatrix Module Real

variable {V S W : Type*} [AddCommGroup V] [Module ℝ V] [Group W] {B : BilinForm ℝ V}
  {M : CoxeterMatrix S} {e : S → V} (cs : CoxeterSystem M W)

/-- A generator acts as the reflection in its mirror. -/
theorem reflectionRepresentation_simple (h : IsMirrorSystem B M e) (s : S) (v : V) :
    h.reflectionRepresentation cs (cs.simple s) v = v - (2 * B (e s) v) • e s :=
  h.reflectionRepresentation_simple cs s v

/-- A generator reverses its normal and fixes exactly its mirror. -/
theorem reflectionRepresentation_simple_eq_iff (h : IsMirrorSystem B M e) (s : S) :
    h.reflectionRepresentation cs (cs.simple s) (e s) = -e s ∧
      ∀ v, h.reflectionRepresentation cs (cs.simple s) v = v ↔ B (e s) v = 0 := by
  have h3 : e s ≠ 0 := fun h0 => by simpa [h0] using h.apply_self s
  refine ⟨?_, fun v => ?_⟩
  · rw [h.reflectionRepresentation_simple, h.apply_self]
    module
  · rw [h.reflectionRepresentation_simple, sub_eq_self, smul_eq_zero_iff_left h3,
      mul_eq_zero_iff_left two_ne_zero]

/-- The Coxeter group acts by isometries of the form. -/
theorem apply_reflectionRepresentation (h : IsMirrorSystem B M e) (w : W) (u v : V) :
    B (h.reflectionRepresentation cs w u) (h.reflectionRepresentation cs w v) = B u v :=
  h.apply_reflectionRepresentation cs w u v

/-- A generator moves the open chamber to the other side of its mirror. -/
theorem reflectionRepresentation_simple_notMem (h : IsMirrorSystem B M e) (s : S) {v : V}
    (hv : v ∈ openChamber B e) :
    h.reflectionRepresentation cs (cs.simple s) v ∉ openChamber B e := fun hs => by
  have h1 := hs s
  rw [h.reflectionRepresentation_simple] at h1
  have h2 := hv s
  simp only [map_sub, map_smul, smul_eq_mul, h.apply_self] at h1
  linarith

/-- The bilinear form of the geometric representation of a Coxeter group. -/
noncomputable def geometricForm (M : CoxeterMatrix S) : BilinForm ℝ (S →₀ ℝ) :=
  (1 / 2 : ℝ) • Finsupp.linearCombination ℝ M.geometricRoot

/-- **The geometric representation.**  The basis vectors of the geometric representation satisfy the
condition for its bilinear form. -/
theorem isMirrorSystem_single (M : CoxeterMatrix S) :
    IsMirrorSystem (geometricForm M) M fun s => Finsupp.single s 1 := by
  have h (s t : S) : geometricForm M (Finsupp.single s 1) (Finsupp.single t 1) =
      -cos (π / M s t) := by
    have h : geometricForm M (Finsupp.single s 1) (Finsupp.single t 1) =
        1 / 2 * M.geometricCartanMatrix t s := by simp [geometricForm, geometricRoot]
    rw [h, geometricCartanMatrix, Matrix.of_apply, M.symmetric t s]
    split_ifs with h0
    · simp [h0]
    · ring
  have hs : geometricForm M = (geometricForm M).flip :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring <| Finsupp.lhom_ext' fun t =>
      LinearMap.ext_ring <| (h s t).trans (M.symmetric t s ▸ (h t s).symm)
  exact ⟨⟨fun x y => congr($hs x y)⟩, fun s t _ => h s t, fun s t h0 => by simp [h, h0]⟩

/-- The reflection representation of these basis vectors is the geometric representation. -/
theorem reflectionRepresentation_single :
    (isMirrorSystem_single M).reflectionRepresentation cs =
      M.geometricRepresentation cs M.isLiftable_geometricReflection := by
  have h (s : S) : (2 : ℝ) • geometricForm M (Finsupp.single s 1) = M.geometricRoot s := by
    simp [geometricForm]
  refine cs.ext_simple fun s => ?_
  rw [IsMirrorSystem.reflectionRepresentation, geometricRepresentation, cs.lift_apply_simple,
    cs.lift_apply_simple, h, geometricReflection]

/-- The normals point inwards: if two mirrors are not perpendicular, reversing one of the normals
breaks the condition. -/
theorem not_isMirrorSystem_update [DecidableEq S] (h : IsMirrorSystem B M e) {s t : S} (hst : s ≠ t)
    (h2 : M s t ≠ 2) : ¬ IsMirrorSystem B M (Function.update e t (-e t)) := fun h' => by
  rcases eq_or_ne (M s t) 0 with h0 | h0
  · have h3 := h'.apply_of_infinite s t h0
    have h4 := h.apply_of_infinite s t h0
    simp only [Function.update_self, Function.update_of_ne hst, map_neg] at h3
    linarith
  · have h3 := h'.apply_of_finite s t h0
    simp only [Function.update_self, Function.update_of_ne hst, map_neg,
      h.apply_of_finite s t h0] at h3
    have h5 : (2 : ℝ) < M s t := by
      have := M.off_diagonal s t hst
      exact_mod_cast (by lia : 2 < M s t)
    have h6 : 0 < cos (π / M s t) := cos_pos_of_mem_Ioo
      ⟨by have := pi_pos; have : 0 < π / M s t := by positivity
          linarith, div_lt_div_of_pos_left pi_pos two_pos h5⟩
    linarith

/-- **Two lines of the plane** at the angle `π/(m + 2)`. -/
theorem isMirrorSystem_plane (m : ℕ) :
    IsMirrorSystem (Matrix.toBilin' 1) (CoxeterMatrix.I m)
      ![![1, 0], ![-cos (π / (m + 2)), sin (π / (m + 2))]] := by
  refine ⟨⟨fun x y => by simp [Matrix.toBilin'_apply]; ring⟩, fun s t _ => ?_, fun s t h => ?_⟩
  · fin_cases s <;> fin_cases t <;> simp [Matrix.toBilin'_apply', CoxeterMatrix.I]
    rw [← sq, ← sq, cos_sq_add_sin_sq]
  · fin_cases s <;> fin_cases t <;> simp [CoxeterMatrix.I] at h

/-- The open chamber of these two lines is a sector of angle `π/(m + 2)`. -/
theorem mem_openChamber_plane_iff (m : ℕ) {φ r : ℝ} (hφ : φ ∈ Set.Icc (-π) π) (hr : 0 < r) :
    ![r * cos φ, r * sin φ] ∈ openChamber (Matrix.toBilin' 1)
        ![![1, 0], ![-cos (π / (m + 2)), sin (π / (m + 2))]] ↔
      φ ∈ Set.Ioo (π / 2 - π / (m + 2)) (π / 2) := by
  have hθ : 0 < π / (m + 2) := by positivity
  have hθ' : π / (m + 2) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le two_pos (le_add_of_nonneg_left m.cast_nonneg)
  have h1 : cos (π / (m + 2)) * (r * cos φ) < sin (π / (m + 2)) * (r * sin φ) ↔
      cos (π / (m + 2) + φ) < 0 := by
    rw [cos_add, sub_neg, mul_left_comm, mul_left_comm _ r, mul_lt_mul_iff_right₀ hr]
  have h : ![r * cos φ, r * sin φ] ∈ openChamber (Matrix.toBilin' 1)
        ![![1, 0], ![-cos (π / (m + 2)), sin (π / (m + 2))]] ↔
      0 < cos φ ∧ cos (π / (m + 2) + φ) < 0 := by
    simp [openChamber, Matrix.toBilin'_apply', h1, hr]
  rw [h]
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : φ < π / 2 := by
      by_contra! h
      linarith [cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hφ.2, pi_pos])]
    have h5 : -(π / 2) < φ := by
      by_contra! h
      have := cos_nonpos_of_pi_div_two_le_of_le (x := -φ) (by linarith) (by linarith [hφ.1, pi_pos])
      rw [cos_neg] at this
      linarith
    refine ⟨?_, h4⟩
    by_contra! h
    linarith [cos_nonneg_of_mem_Icc (x := π / (m + 2) + φ) ⟨by linarith, by linarith⟩]
  · rintro ⟨h2, h3⟩
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith, h3⟩,
      cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)⟩

/-- **Two disjoint lines of the hyperbolic plane**, at the distance `d`, in a plane with a form of
signature `(1, 1)`. -/
theorem isMirrorSystem_ultraparallel (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 0) (d : ℝ) :
    IsMirrorSystem (Matrix.toBilin' (Matrix.diagonal ![1, -1])) M
      ![![1, 0], ![-cosh d, sinh d]] := by
  have h' : M 1 0 = 0 := M.symmetric 1 0 ▸ h
  have hB (x y : Fin 2 → ℝ) :
      Matrix.toBilin' (Matrix.diagonal ![1, -1]) x y = x 0 * y 0 - x 1 * y 1 := by
    simp [Matrix.toBilin'_apply, Matrix.diagonal, sub_eq_add_neg]
  refine ⟨⟨fun x y => by simp [hB]; ring⟩, fun s t h0 => ?_, fun s t h0 => ?_⟩
  · fin_cases s <;> fin_cases t <;> simp_all [← sq]
  · fin_cases s <;> fin_cases t <;> simp_all [one_le_cosh]

end Published2.Coxeter.MirrorSystemSanity
