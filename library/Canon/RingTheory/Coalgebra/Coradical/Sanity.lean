import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.RingTheory.MatrixCoalgebraSimple
import Canon.RingTheory.Coalgebra.Coradical
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for simple subcoalgebras

* The line of a group-like element is simple, the zero subspace is not.
* In Sweedler's algebra the line of `x` and the span of `1` and `x` are not subcoalgebras, the span
  of `1` and `g` is one that is not simple, and every nonzero subcoalgebra contains `1` or `g`.
* The matrix coalgebra of size two is simple of dimension four, the line of no element.
-/

noncomputable section

open Coalgebra TensorProduct

namespace Coalgebra.CoradicalSanity

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Contracting the left leg of `Δ x` with a functional stays in every subcoalgebra through `x`. -/
theorem contract_mem {E : Submodule k C} (hE : E.IsSubcoalgebra) {x : C} (hx : x ∈ E)
    (φ : Module.Dual k C) : TensorProduct.lid k C (φ.rTensor C (comul x)) ∈ E := by
  have hle : Submodule.map₂ (TensorProduct.mk k C C) E E ≤
      E.comap ((TensorProduct.lid k C).toLinearMap ∘ₗ φ.rTensor C) :=
    Submodule.map₂_le.mpr fun y _ z hz => by simpa using E.smul_mem (φ y) hz
  exact hle (hE x hx)

/-- The line of a group-like element is a simple subcoalgebra. -/
theorem isSimpleSubcoalgebra_span {g : C} (hg : IsGroupLikeElem k g) :
    (Submodule.span k {g}).IsSimpleSubcoalgebra := by
  refine ⟨fun x hx => ?_, by simpa [Submodule.span_singleton_eq_bot] using hg.ne_zero,
    fun E hE _ => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self g) (Submodule.mem_span_singleton_self g))
  · by_cases hbot : E = ⊥
    · exact .inl hbot
    · obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hE hxE)
      have hc : c ≠ 0 := by rintro rfl; simp at hx0
      exact .inr (le_antisymm hE ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((Submodule.smul_mem_iff E hc).mp hxE)))

section Sweedler

open Hopf Hopf.Sweedler

/-- `1` and `g` are group-like in Sweedler's algebra. -/
theorem isGroupLikeElem_one_and_g :
    IsGroupLikeElem ℚ (1 : Sweedler ℚ) ∧ IsGroupLikeElem ℚ (g : Sweedler ℚ) :=
  ⟨⟨by simp, by simp [Algebra.TensorProduct.one_def]⟩, isGroupLikeElem_g⟩

/-- The line of `1` is a simple subcoalgebra of Sweedler's algebra. -/
theorem isSimpleSubcoalgebra_span_one :
    (Submodule.span ℚ {(1 : Sweedler ℚ)}).IsSimpleSubcoalgebra :=
  isSimpleSubcoalgebra_span isGroupLikeElem_one_and_g.1

/-- The zero subspace is not simple. -/
theorem not_isSimpleSubcoalgebra_bot :
    ¬ (⊥ : Submodule ℚ (Sweedler ℚ)).IsSimpleSubcoalgebra :=
  fun h => h.ne_bot rfl

/-- Every nonzero subcoalgebra of Sweedler's algebra contains `1` or `g`. -/
theorem one_mem_or_g_mem {D : Submodule ℚ (Sweedler ℚ)} (hD : D.IsSubcoalgebra) (h0 : D ≠ ⊥) :
    (1 : Sweedler ℚ) ∈ D ∨ g ∈ D := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hc : p.coeffX • g ∈ D := by
    convert contract_mem hD hp coeffXLin using 1
    simp [comul_apply]
  have hd : p.coeffGX • (1 : Sweedler ℚ) ∈ D := by
    convert contract_mem hD hp coeffGXLin using 1
    simp [comul_apply]
  by_cases hc0 : p.coeffX = 0
  · by_cases hd0 : p.coeffGX = 0
    · have ha : p.coeffOne • (1 : Sweedler ℚ) ∈ D := by
        convert contract_mem hD hp coeffOneLin using 1
        simp [comul_apply, hc0, hd0]
      have hb : p.coeffG • g ∈ D := by
        convert contract_mem hD hp coeffGLin using 1
        simp [comul_apply, hc0, hd0]
      by_cases ha0 : p.coeffOne = 0
      · refine .inr ((Submodule.smul_mem_iff D ?_).mp hb)
        exact fun hb0 => hp0 (by ext <;> simp [ha0, hb0, hc0, hd0])
      · exact .inl ((Submodule.smul_mem_iff D ha0).mp ha)
    · exact .inl ((Submodule.smul_mem_iff D hd0).mp hd)
  · exact .inr ((Submodule.smul_mem_iff D hc0).mp hc)

/-- The line of `x` is not a subcoalgebra. -/
theorem not_isSubcoalgebra_span_x :
    ¬ (Submodule.span ℚ {(x : Sweedler ℚ)}).IsSubcoalgebra := fun h => by
  have hx : Submodule.span ℚ {(x : Sweedler ℚ)} ≠ ⊥ := by
    exact fun h0 => by simpa using congrArg coeffX (Submodule.span_singleton_eq_bot.1 h0)
  rcases one_mem_or_g_mem h hx with h1 | h1 <;>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1 <;>
    simp [Sweedler.ext_iff] at hc

/-- The line of `x`, though one-dimensional, is not a simple subcoalgebra. -/
theorem not_isSimpleSubcoalgebra_span_x :
    ¬ (Submodule.span ℚ {(x : Sweedler ℚ)}).IsSimpleSubcoalgebra :=
  fun h => not_isSubcoalgebra_span_x h.isSubcoalgebra

/-- The span of `1` and `x` is not a subcoalgebra, though `Δ` sends it into its tensor product with
the whole algebra: `Δ x = x ⊗ g + 1 ⊗ x`. -/
theorem not_isSubcoalgebra_span_one_x :
    (∀ y ∈ Submodule.span ℚ {(1 : Sweedler ℚ), x}, comul (R := ℚ) y ∈
      Submodule.map₂ (TensorProduct.mk ℚ _ _) (Submodule.span ℚ {(1 : Sweedler ℚ), x}) ⊤) ∧
      ¬ (Submodule.span ℚ {(1 : Sweedler ℚ), x}).IsSubcoalgebra := by
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [map_add, map_smul, map_smul, isGroupLikeElem_one_and_g.1.comul_eq_tmul_self, comul_x]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _ (Submodule.subset_span (by simp))
        Submodule.mem_top))
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.apply_mem_map₂ _ (Submodule.subset_span (by simp)) Submodule.mem_top)
        (Submodule.apply_mem_map₂ _ (Submodule.subset_span (by simp)) Submodule.mem_top)))
  · have hg : g ∈ Submodule.span ℚ {(1 : Sweedler ℚ), x} := by
      convert contract_mem h (Submodule.subset_span (by simp) : (x : Sweedler ℚ) ∈ _) coeffXLin
        using 1
      simp [comul_apply]
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hg
    simp [Sweedler.ext_iff] at hab

/-- The span of `1` and `g` is a subcoalgebra that is not simple. -/
theorem span_one_g_not_simple :
    (Submodule.span ℚ {(1 : Sweedler ℚ), g}).IsSubcoalgebra ∧
      ¬ (Submodule.span ℚ {(1 : Sweedler ℚ), g}).IsSimpleSubcoalgebra := by
  refine ⟨?_, fun h => ?_⟩
  · intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [map_add, map_smul, map_smul, isGroupLikeElem_one_and_g.1.comul_eq_tmul_self,
      isGroupLikeElem_one_and_g.2.comul_eq_tmul_self]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
  · rcases h.eq_bot_or_eq (Submodule.span ℚ {(1 : Sweedler ℚ)}) (Submodule.span_mono (by simp))
      isSimpleSubcoalgebra_span_one.isSubcoalgebra with h1 | h1
    · exact isSimpleSubcoalgebra_span_one.ne_bot h1
    · have hg : g ∈ Submodule.span ℚ {(1 : Sweedler ℚ)} := h1 ▸ Submodule.subset_span (by simp)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg
      simp [Sweedler.ext_iff] at hc

end Sweedler

/-- The matrix coalgebra is simple, of dimension four for two rows, so it is spanned by no element:
a simple subcoalgebra need not be the line of a group-like element. -/
theorem isSimpleSubcoalgebra_top_matrix_two :
    (letI := Frobenius.matrixCoalgebra k (Fin 2)
     (⊤ : Submodule k (Matrix (Fin 2) (Fin 2) k)).IsSimpleSubcoalgebra) ∧
      Module.finrank k (⊤ : Submodule k (Matrix (Fin 2) (Fin 2) k)) = 4 ∧
      ∀ g : Matrix (Fin 2) (Fin 2) k,
        (⊤ : Submodule k (Matrix (Fin 2) (Fin 2) k)) ≠ Submodule.span k {g} :=
  ⟨Frobenius.isSimpleSubcoalgebra_top_matrix, by
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self]; simp,
    Frobenius.top_matrix_ne_span⟩

end Coalgebra.CoradicalSanity

end
