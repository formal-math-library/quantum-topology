import Canon.Lemmas.Links2.SmoothSimplex
import Canon.Published2.SmoothSimplex
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for smooth singular simplices
-/

namespace Published2.SmoothSimplex.Sanity

open scoped Manifold ContDiff Topology

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth singular simplices are the generators of the smooth singular chain complex. -/
theorem simplex_eq (k : ℕ) : Simplex I M k = Manifold.SmoothSimplex I M k := rfl

/-- The smooth singular simplices of a vector space are the restrictions of the smooth maps of the
whole space around the standard simplex. -/
theorem exists_simplex_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (σ : stdSimplex ℝ (Fin (k + 1)) → V) :
    (∃ s : Simplex 𝓘(ℝ, V) V k, s.1 = σ) ↔
      ∃ g : (Fin (k + 1) → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ x : stdSimplex ℝ (Fin (k + 1)), g x = σ x := by
  rw [← isSmoothOnSimplex_iff_exists_contDiff]
  exact ⟨fun ⟨s, h⟩ => h ▸ s.2, fun h => ⟨⟨σ, h⟩, rfl⟩⟩

/-- The inclusion of the standard simplex is one. -/
theorem exists_inclusion (k : ℕ) :
    ∃ s : Simplex 𝓘(ℝ, Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ) k, ∀ x, s.1 x = x.1 :=
  ⟨⟨_, isSmoothOnSimplex_iff_exists_contDiff.2 ⟨id, contDiff_id, fun _ => rfl⟩⟩, fun _ => rfl⟩

/-- A path with a kink is continuous but no smooth singular simplex. -/
theorem not_exists_abs :
    ¬∃ s : Simplex 𝓘(ℝ, ℝ) ℝ 1, s.1 = fun x => |x.1 0 - 1 / 2| := by
  rw [exists_simplex_iff]
  rintro ⟨g, hg, h⟩
  refine not_differentiableAt_abs_zero ?_
  have hd : DifferentiableAt ℝ (fun t : ℝ => g ![1 / 2 + t, 1 / 2 - t]) 0 := by
    refine (hg.differentiable (by simp)).differentiableAt.comp _ ?_
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with t ht
  have hx : ![1 / 2 + t, 1 / 2 - t] ∈ stdSimplex ℝ (Fin 2) := by
    refine ⟨fun i => ?_, by norm_num [Fin.sum_univ_two]⟩
    fin_cases i
    · simpa using by linarith [ht.1]
    · simpa using by linarith [ht.2]
  refine Eq.trans ?_ (h ⟨_, hx⟩).symm
  simp

/-- The constant simplex has one value. -/
theorem const_apply (k : ℕ) (x : M) (y : stdSimplex ℝ (Fin (k + 1))) :
    (Simplex.const I k x).1 y = x := rfl

/-- The faces of a constant simplex are constant. -/
theorem comap_const {k m : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (x : M) :
    Manifold.SmoothSimplex.comap f (Simplex.const I k x) = Simplex.const I m x := rfl

end Published2.SmoothSimplex.Sanity
