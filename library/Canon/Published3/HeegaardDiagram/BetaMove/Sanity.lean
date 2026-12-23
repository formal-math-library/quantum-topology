/-
Tests for the moves of the β-curves of a pointed Heegaard diagram.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Published3.HeegaardDiagram.BetaMove

/-!
# Tests for the moves of the β-curves

On the Riemann sphere a `β`-circle grows off the basepoints `0` and `∞`, and with three basepoints
the `β`-circle about `1` slides over the one about `0`.  It is no `β`-move when an `α`-circle slides
instead, or when a circle crosses a basepoint.

A `β`-move of pointed diagrams is a pointed Heegaard move, and every handleslide of pointed diagrams
is a `β`-move, up to an exchange of the two colours.
-/

noncomputable section

namespace Published3.HeegaardDiagram.BetaMoveSanity

open Set FloerAnalysis
open scoped Manifold ContDiff

section Diagrams

variable {D D' : PointedDiagram}

/-- A `β`-move between pointed diagrams is a pointed Heegaard move. -/
theorem isMove_of_isBetaMove (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hw : e '' range D.w = range D'.w)
    (h : IsBetaMove D'.w (fun i => e ∘ D.lower i) (fun i => e ∘ D.upper i) D'.lower D'.upper) :
    D.IsMove ∅ D' ∅ := by
  obtain ⟨ha, hb | hb⟩ := h
  · have hd : D.d = D'.d := by
      have h1 := ncard_range_range (δ := fun i => e ∘ D.lower i) fun i j hij => by
        change Disjoint (range (e ∘ D.lower i)) (range (e ∘ D.lower j))
        rw [range_comp, range_comp]
        exact disjoint_image_of_injective e.injective (D.lower_disjoint hij)
      exact h1.symm.trans ((congrArg ncard ha.symm).trans (ncard_range_range D'.lower_disjoint))
    refine Or.inr (Or.inl ⟨e, hw, image_empty _, ?_, by rwa [union_empty]⟩)
    refine isSmoothCircleIsotopy_congr hd ha.symm rfl (isSmoothCircleIsotopy_refl
      D'.lower_isSmoothEmbedding D'.lower_disjoint fun i => disjoint_left.2 ?_)
    rintro x hx (⟨m, rfl⟩ | hm)
    · exact D'.w_notMem m (Or.inl (mem_iUnion_of_mem i hx))
    · exact hm
  · exact Or.inr (Or.inr (Or.inl ⟨e, hw, image_empty _, Or.inl ⟨ha.symm, by rwa [union_empty]⟩⟩))

/-- Every handleslide of pointed diagrams is a `β`-move, or one when the colours are exchanged. -/
theorem exists_isBetaMove_of_isHandleslide (h : D.IsHandleslide ∅ D' ∅) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, e '' range D.w = range D'.w ∧
      (IsBetaMove D'.w (fun i => e ∘ D.lower i) (fun i => e ∘ D.upper i) D'.lower D'.upper ∨
        IsBetaMove D'.w (fun i => e ∘ D.upper i) (fun i => e ∘ D.lower i) D'.upper D'.lower) := by
  obtain ⟨e, hw, -, h⟩ := h
  rw [union_empty] at h
  exact ⟨e, hw, h.imp (fun h => ⟨h.1.symm, Or.inr h.2⟩) fun h => ⟨h.1.symm, Or.inr h.2⟩⟩

end Diagrams

section Sphere

open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A `β`-circle about `0` grows off the basepoints `0` and `∞`, past the `α`-circle. -/
theorem isBetaMove_grow : IsBetaMove ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
    (fun _ : Fin 1 => planeCircle 0 (5 / 4)) (fun _ => planeCircle 0 1)
    (fun _ : Fin 1 => planeCircle 0 (5 / 4)) fun _ => planeCircle 0 (3 / 2) := by
  refine ⟨rfl, Or.inl ?_⟩
  simpa only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union] using
    isSmoothCircleIsotopy_grow

/-- With the basepoints `0`, `1` and `∞` the `β`-circle about `1` slides over the one about `0`. -/
theorem isBetaMove_slide :
    IsBetaMove ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
      slideUpper slideLower slideUpper slideLower' := by
  refine ⟨rfl, Or.inr ?_⟩
  simpa only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union] using
    isSmoothHandleslide_sphere

/-- The `α`-curves must stay: the same slide is no `β`-move when it is one of the `α`-curves. -/
theorem not_isBetaMove_alpha {k : ℕ} (w : Fin k → OnePoint ℂ) :
    ¬ IsBetaMove w slideLower slideUpper slideLower' slideUpper := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := h.subset ⟨1, rfl⟩
  have h3 : ((3 : ℂ) : OnePoint ℂ) ∈ range (slideLower i) := by
    rw [show range (slideLower i) = range (slideLower' 1) from hi]
    exact (coe_mem_range_planeCircle three_pos).2 (by norm_num)
  fin_cases i
  · exact absurd ((coe_mem_range_planeCircle (by norm_num)).1 h3) (by norm_num)
  · exact absurd ((coe_mem_range_planeCircle (by norm_num)).1 h3) (by norm_num)

/-- The `β`-curves must not cross the basepoints: a circle that does not go round `0` does not
become one that does. -/
theorem not_isBetaMove_shift (a : Fin 1 → Circle → OnePoint ℂ) :
    ¬ IsBetaMove ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty] a (fun _ => planeCircle 4 1) a
      fun _ : Fin 1 => planeCircle 0 1 := by
  rintro ⟨-, h | h⟩
  · refine not_isSmoothCircleIsotopy_shift ?_
    simpa only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union] using h
  · exact absurd h.two_le (by norm_num)

end Sphere

end Published3.HeegaardDiagram.BetaMoveSanity

end
