import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.Published2.NeumannForm
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Tests for the symplectic form of Neumann and Zagier
-/

namespace Published2.NeumannForm.Sanity

open Submodule.Quotient Matrix

/-- The values of the form for one tetrahedron. -/
theorem tetrahedronForm_mk (x y : Fin 3 → ℤ) : tetrahedronForm (mk x) (mk y) =
    x 0 * y 1 - x 1 * y 0 + (x 1 * y 2 - x 2 * y 1) + (x 2 * y 0 - x 0 * y 2) := by
  simp [tetrahedronForm, Fin.sum_univ_three]
  ring

/-- The class of an edge in the pair `j` of opposite edges. -/
def edge (j : Fin 3) : EdgeModule :=
  mk (Pi.single j 1)

/-- The sum of the three edges at a vertex is zero. -/
theorem edge_add_edge_add_edge : edge 0 + edge 1 + edge 2 = 0 := by
  refine (mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
  decide

/-- The form takes the value `1` for two edges that follow each other. -/
theorem tetrahedronForm_edge (j : Fin 3) : tetrahedronForm (edge j) (edge (j + 1)) = 1 := by
  fin_cases j <;> simp [edge, tetrahedronForm_mk]

/-- The values for several tetrahedra are added. -/
theorem form_edge : form ![edge 0, edge 0] ![edge 1, edge 1] = 2 := by
  simpa [form] using congrArg₂ (· + ·) (tetrahedronForm_edge 0) (tetrahedronForm_edge 0)

/-- The form is alternating. -/
theorem form_self {τ : Type*} [Fintype τ] (x : τ → EdgeModule) : form x x = 0 := by
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  obtain ⟨a, h⟩ := mk_surjective _ (x t)
  rw [← h, tetrahedronForm_mk]
  ring

/-- The form for one tetrahedron is unimodular. -/
theorem bijective_tetrahedronForm :
    Function.Bijective (tetrahedronForm : EdgeModule → Module.Dual ℤ EdgeModule) := by
  constructor
  · refine (injective_iff_map_eq_zero tetrahedronForm).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := mk_surjective _ x
    have h (j : Fin 3) : tetrahedronForm (mk x) (edge j) = 0 := by rw [hx]; rfl
    have h₀ := h 0
    have h₁ := h 1
    simp [edge, tetrahedronForm_mk] at h₀ h₁
    refine (mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨x 0, ?_⟩)
    ext j
    fin_cases j <;> simp <;> linarith
  · intro φ
    refine ⟨mk ![0, φ (edge 2), -φ (edge 1)], LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := mk_surjective _ y
    have h₀ : φ (edge 0) + φ (edge 1) + φ (edge 2) = 0 := by
      rw [← map_add, ← map_add, edge_add_edge_add_edge, map_zero]
    have hy : (mk y : EdgeModule) = y 0 • edge 0 + y 1 • edge 1 + y 2 • edge 2 := by
      simp only [edge, ← mk_smul, ← mk_add]
      congr 1
      ext j
      fin_cases j <;> simp
    rw [tetrahedronForm_mk, hy]
    simp only [map_add, map_smul, smul_eq_mul, cons_val]
    linear_combination -y 0 * h₀

/-- The form is not degenerate: a combination is known by its values with all others. -/
theorem form_injective : Function.Injective (form : (Unit → EdgeModule) → (Unit → EdgeModule) → ℤ) := by
  intro x y h
  refine funext fun t ↦ bijective_tetrahedronForm.1 (LinearMap.ext fun z ↦ ?_)
  simpa [form] using congrFun h fun _ ↦ z

/-- If the third parameter is eliminated, the form becomes minus the standard symplectic form. -/
theorem form_mk {τ : Type*} [Fintype τ] (x y : τ → Fin 3 → ℤ) :
    form (fun t ↦ mk (x t)) (fun t ↦ mk (y t)) = -∑ t,
      ((x t 0 - x t 1) * (y t 2 - y t 1) - (x t 2 - x t 1) * (y t 0 - y t 1)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tetrahedronForm_mk]
  ring

open TuraevViro SpineCalculus in
/-- The gluing equations at the edges of an oriented ideal triangulation and the completeness equation of a
loop on a cusp are orthogonal. -/
theorem form_gluingMatrix {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsOrientedIdeal) (e : T.Tet ≃ T.Edge) (r : Unit ↪ T.Tet) (L : T.CuspLoop) (i k : T.Tet) :
    form (fun t ↦ mk fun j ↦ T.gluingMatrix e r (fun _ ↦ L) j i t)
      (fun t ↦ mk fun j ↦ T.gluingMatrix e r (fun _ ↦ L) j k t) = 0 := by
  have h := (NeumannZagier.isSymm_neumannZagier hT 0 e (r ()) L).apply k i
  simp only [mul_apply, transpose_apply, neumannZagierA, neumannZagierB, shapeIncidence, of_apply,
    Matrix.sub_apply, Pi.zero_apply, zero_add] at h
  rw [form_mk, neg_eq_zero, Finset.sum_sub_distrib, sub_eq_zero]
  refine h.trans (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)

end Published2.NeumannForm.Sanity
