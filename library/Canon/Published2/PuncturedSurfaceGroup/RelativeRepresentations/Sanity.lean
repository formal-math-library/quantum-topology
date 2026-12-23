/-
Tests for the relative representation varieties of the group of a punctured surface.
-/
import Canon.Published2.PuncturedSurfaceGroup.RelativeRepresentations
import Canon.Published2.PuncturedSurfaceGroup.Sanity
import Mathlib.Data.Complex.Basic

/-!
# Tests for relative representation varieties

A relative representation is a tuple of matrices that satisfies the relation and has the given
traces.  The once-punctured torus has representations of trace `-2` at the puncture, the sphere with
one puncture has none.
-/

namespace Published2.PuncturedSurfaceGroupSanity

open PuncturedSurfaceGroup
open scoped MatrixGroups

variable {g n : ℕ} {K : Type*} [CommRing K]

/-- Property. Matrices are the images of the generators under a member of the relative
representation variety exactly when they satisfy the relation and have the given traces at the
punctures. -/
theorem exists_mem_relativeRepresentations_iff (t : Fin n → K) (x : Generator g n → SL(2, K)) :
    (∃ ρ ∈ relativeRepresentations t, ∀ s, ρ (.of s) = x s) ↔
      relator x = 1 ∧ ∀ j, (x (.p j)).1.trace = t j := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    refine ⟨?_, fun j => by rw [← h]; exact hρ j⟩
    rw [← map_one ρ, ← relator_of, map_relator]
    exact congrArg _ (funext fun s => (h s).symm)
  · rintro ⟨h, ht⟩
    obtain ⟨ρ, hρ⟩ := exists_hom x h
    exact ⟨ρ, fun j => by rw [hρ]; exact ht j, hρ⟩

/-- Property. With a puncture, the last loop may be left out: matrices are the images of the other
generators exactly when they have the given traces at the other punctures and their relator has the
last trace. -/
theorem exists_mem_relativeRepresentations_succ_iff (t : Fin (n + 1) → K)
    (x : Generator g n → SL(2, K)) :
    (∃ ρ ∈ relativeRepresentations t, (∀ i, ρ (.of (.a i)) = x (.a i)) ∧
        (∀ i, ρ (.of (.b i)) = x (.b i)) ∧ ∀ j, ρ (.of (.p (Fin.castSucc j))) = x (.p j)) ↔
      (∀ j, (x (.p j)).1.trace = t (Fin.castSucc j)) ∧
        (relator x).1.trace = t (Fin.last n) := by
  have htr : ∀ A : SL(2, K), (A⁻¹).1.trace = A.1.trace := fun A => by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.trace_fin_two]
    simp [add_comm]
  constructor
  · rintro ⟨ρ, hρ, ha, hb, hp⟩
    refine ⟨fun j => by rw [← hp]; exact hρ _, ?_⟩
    have h := relator_succ (fun s => ρ (.of s)) x (fun i => (ha i).symm) (fun i => (hb i).symm)
      fun i => (hp i).symm
    rw [← map_relator, relator_of, map_one] at h
    rw [eq_inv_of_mul_eq_one_left h.symm, htr]
    exact hρ _
  · rintro ⟨ht, hl⟩
    obtain ⟨e, ea, eb, ep, el⟩ := exists_mulEquiv_freeGroup g n
    refine ⟨(FreeGroup.lift x).comp e.toMonoidHom, fun j => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_⟩
    · cases j using Fin.lastCases
      · change ((FreeGroup.lift x) (e (.of (.p (Fin.last n))))).1.trace = _
        rw [el, map_inv, htr, map_relator]
        simpa using hl
      · simp [ep, ht]
    · simp [ea]
    · simp [eb]
    · simp [ep]

/-- Example. The group of the once-punctured torus has a representation in `SL(2, ℤ)` of trace `-2`
at the puncture, with the traces `3` at both loops of the handle. -/
theorem exists_torus : ∃ ρ ∈ relativeRepresentations (g := 1) (n := 1) fun _ => (-2 : ℤ),
    (ρ (.of (.a 0))).1 = !![1, 1; 1, 2] ∧ (ρ (.of (.b 0))).1 = !![1, -1; -1, 2] := by
  let x : Generator 1 0 → SL(2, ℤ)
    | .a _ => ⟨!![1, 1; 1, 2], by decide⟩
    | .b _ => ⟨!![1, -1; -1, 2], by decide⟩
    | .p _ => 1
  obtain ⟨ρ, hρ, ha, hb, -⟩ := (exists_mem_relativeRepresentations_succ_iff (fun _ => (-2 : ℤ)) x).2
    ⟨fun j => j.elim0, by decide⟩
  exact ⟨ρ, hρ, congrArg _ (ha 0), congrArg _ (hb 0)⟩

/-- Non-example. The group of the sphere with one puncture is trivial, so it has no representation
of trace `-2` at the puncture. -/
theorem relativeRepresentations_sphere :
    relativeRepresentations (g := 0) (n := 1) (fun _ => (-2 : ℂ)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ρ hρ => ?_
  have h : (PresentedGroup.of (.p 0) : PuncturedSurfaceGroup 0 1) = 1 := by
    rw [← relator_of (g := 0) (n := 1)]
    exact ((one_mul _).trans (mul_one _)).symm
  have h₀ := hρ 0
  rw [h, map_one] at h₀
  norm_num at h₀

end Published2.PuncturedSurfaceGroupSanity
