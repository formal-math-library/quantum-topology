/-
Tests for the equivariant bundles of representations and the tautological quotient bundle.
-/
import Canon.Topology.VectorBundle.TautologicalQuotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for `Topology.GVectorBundle.tautologicalQuotient` and `ofRepresentation`

* The group acts on a product bundle through the representation, and on the quotient bundle by
  carrying the class of `v` over a line to the class of `g v` over the image line.
* The quotient bundle of `ℂP^m` has rank `m`; in it a vector vanishes exactly on its own line.
* An example: over `[1 : 0]` the class of `(0, 1)` is not zero, and the swap of coordinates carries
  it to the class of `(1, 0)` over `[0 : 1]`; the determinant representation sends the swap to
  `-1`.
-/

namespace Topology.GVectorBundle

open Bundle
open scoped LinearAlgebra.Projectivization

/-- A product bundle is acted on through its representation. -/
theorem smul_ofRepresentation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {n : ℕ}
    (ρ : Representation ℂ G (Fin n → ℂ))
    (hρ : Continuous fun p : G × (Fin n → ℂ) => ρ p.1 p.2) (g : G) (x : X) (v : Fin n → ℂ) :
    g • (⟨x, v⟩ : TotalSpace ℂ (ofRepresentation X ρ hρ).Fiber) = ⟨g • x, ρ g v⟩ :=
  rfl

/-- The defining representation multiplies by the matrix. -/
theorem unitaryRep_apply {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    unitaryRep n g v = g.1.mulVec v :=
  rfl

/-- The determinant representation multiplies by the determinant. -/
theorem unitaryDetRep_apply {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin 1 → ℂ) :
    unitaryDetRep n g v = g.1.det • v :=
  rfl

variable {m : ℕ}

/-- The quotient bundle has rank `m` on `ℂP^m`. -/
theorem finrank_tautologicalQuotient (x : ℙ ℂ (Fin (m + 1) → ℂ)) :
    Module.finrank ℂ ((tautologicalQuotient m).Fiber x) = m := by
  have h := x.submodule.finrank_quotient_add_finrank
  rw [x.finrank_submodule, Module.finrank_fin_fun] at h
  show Module.finrank ℂ ((Fin (m + 1) → ℂ) ⧸ x.submodule) = m
  omega

/-- The group carries the class of `v` over a line to the class of `g v` over the image line. -/
theorem smul_tautologicalQuotient (g : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (x : ℙ ℂ (Fin (m + 1) → ℂ)) (v : Fin (m + 1) → ℂ) :
    g • (⟨x, Submodule.Quotient.mk v⟩ : TotalSpace ℂ (tautologicalQuotient m).Fiber) =
      ⟨g • x, Submodule.Quotient.mk (g.1.mulVec v)⟩ :=
  rfl

/-- A vector vanishes in the fibre over a line exactly when it is a multiple of its
generator. -/
theorem mk_eq_zero_tautologicalQuotient_iff {v : Fin (m + 1) → ℂ} (hv : v ≠ 0)
    (w : Fin (m + 1) → ℂ) :
    (Submodule.Quotient.mk w : (tautologicalQuotient m).Fiber (Projectivization.mk ℂ v hv)) = 0 ↔
      ∃ c : ℂ, c • v = w := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]

/-- Example: over `[1 : 0]` the class of `(0, 1)` is not zero. -/
theorem mk_basisVector_ne_zero :
    (Submodule.Quotient.mk ![0, 1] : (tautologicalQuotient 1).Fiber
      (Projectivization.mk ℂ ![1, 0] fun h => one_ne_zero (congrFun h 0))) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := (mk_eq_zero_tautologicalQuotient_iff _ _).1 h
  simpa using congrFun hc 1

/-- The swap of the two coordinates. -/
def swapUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Example: the swap has determinant `-1` and carries `[1 : 0]` to `[0 : 1]`. -/
theorem swapUnitary_values :
    unitaryDetRep 2 swapUnitary (fun _ => 1) = (fun _ => -1) ∧
      swapUnitary • Projectivization.mk ℂ (![1, 0] : Fin 2 → ℂ)
          (fun h => one_ne_zero (congrFun h 0)) =
        Projectivization.mk ℂ ![0, 1] fun h => one_ne_zero (congrFun h 1) := by
  constructor
  · rw [unitaryDetRep_apply]
    funext i
    simp [swapUnitary, Matrix.det_fin_two]
  · rw [Projectivization.smul_mk]
    congr 1
    funext i
    fin_cases i <;> simp [swapUnitary, Submonoid.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

end Topology.GVectorBundle
