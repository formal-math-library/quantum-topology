/-
Tests for the projection of a surface-knot, its multiple points and its branch points.
-/
import Canon.Published2.SurfaceDiagram.Singularities
import Canon.SurfaceKnot.Projection.Sanity
import Canon.SurfaceKnot.StateSum

/-!
# Tests for the singularities of the projection of a surface-knot

* The projection keeps the first three coordinates, and the points of a multiple point have
  different heights.
* An injective map has no double points; the triple points of a diagram are the triple points of the
  projection; a generic projection has no quadruple points.
* The twisted sphere has branch points, and they are nondegenerate.  Those of the cubed sphere are
  degenerate.
* An injective projection is generic exactly when its branch points are nondegenerate.
-/

namespace Published2.SurfaceDiagram.SingularitiesSanity

open scoped Manifold ContDiff
open SurfaceKnot SurfaceKnot.ProjectionSanity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The projection keeps the first three coordinates. -/
theorem projection_apply (K : SurfaceKnot M) (a : M) (i : Fin 3) :
    projection K a i = K.toFun a i.castSucc := rfl

/-- An injective map has no double points. -/
theorem not_isMultiplePoint_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : Fin 2 → α) : ¬ IsMultiplePoint f p := fun h =>
  absurd (h.injective (hf (h.apply_eq 0 1))) (by decide)

/-- The points of a multiple point of the projection have different heights. -/
theorem height_ne (K : SurfaceKnot M) {n : ℕ} {p : Fin n → M} (h : IsMultiplePoint (projection K) p)
    {i j : Fin n} (hij : i ≠ j) : K.height (p i) ≠ K.height (p j) := fun h' => by
  refine hij (h.injective (K.injective ?_))
  ext k
  refine Fin.lastCases h' (fun k => ?_) k
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) (h.apply_eq i j)

/-- A triple point of the diagram is a multiple point of the projection. -/
theorem isMultiplePoint_triplePoint (K : SurfaceKnot M) (τ : K.TriplePoint) :
    IsMultiplePoint (projection K) ![τ.bottom, τ.middle, τ.top] := by
  have h : StrictMono (K.height ∘ ![τ.bottom, τ.middle, τ.top]) :=
    Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [τ.middle_mem.2, τ.top_mem.2]
  have h' (i : Fin 3) : K.shadow (![τ.bottom, τ.middle, τ.top] i) = K.shadow τ.bottom := by
    fin_cases i
    exacts [rfl, τ.middle_mem.1, τ.top_mem.1.trans τ.middle_mem.1]
  exact ⟨h.injective.of_comp, fun i j => (h' i).trans (h' j).symm⟩

/-- A generic projection has no quadruple points. -/
theorem not_isMultiplePoint_four {K : SurfaceKnot M} (hK : K.HasGenericProjection) (p : Fin 4 → M) :
    ¬ IsMultiplePoint (projection K) p := fun h =>
  (hK (K.shadow (p 0))).no_quadruple p h.injective fun i => h.apply_eq i 0

/-- The branch points of a generic projection are nondegenerate. -/
theorem hasNondegenerateBranchPoints_of_generic {K : SurfaceKnot M} (hK : K.HasGenericProjection) :
    HasNondegenerateBranchPoints K := fun a ha =>
  ((hK (K.shadow a)).immersed_or_umbrella a rfl).resolve_left ha

/-- A projection that is an immersion has no branch points, and so no degenerate ones. -/
theorem hasNondegenerateBranchPoints_of_immersion {K : SurfaceKnot M}
    (hK : ∀ a, Function.Injective (K.shadowDeriv a)) : HasNondegenerateBranchPoints K :=
  fun a ha => absurd (hK a) ha

/-- An injective projection is generic exactly when its branch points are nondegenerate. -/
theorem hasNondegenerateBranchPoints_iff {K : SurfaceKnot M}
    (h : Function.Injective (projection K)) :
    HasNondegenerateBranchPoints K ↔ K.HasGenericProjection :=
  ⟨fun hK x =>
    { immersed_or_umbrella := fun a _ => or_iff_not_imp_left.2 (hK a)
      branch_alone := fun a b ha hb _ => h (hb.trans ha.symm)
      double := fun a b hab ha hb => absurd (h (ha.trans hb.symm)) hab
      triple := fun a b _ hab _ _ ha hb _ => absurd (h (ha.trans hb.symm)) hab
      no_quadruple := fun p hp h' => absurd (hp (h ((h' 0).trans (h' 1).symm))) (by decide) },
    hasNondegenerateBranchPoints_of_generic⟩

/-- The branch points of the cubed sphere are degenerate. -/
theorem not_hasNondegenerateBranchPoints_cubedSphere
    (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hK : K.toFun = fun a => !₂[a.1 0, a.1 1, a.1 2 ^ 3, a.1 2]) :
    ¬ HasNondegenerateBranchPoints K := by
  rw [hasNondegenerateBranchPoints_iff]
  · exact not_hasGenericProjection_cubedSphere K hK
  · intro a b h
    have h' (i : Fin 3) : K.toFun a i.castSucc = K.toFun b i.castSucc :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h
    rw [hK] at h'
    ext i
    fin_cases i
    exacts [h' 0, h' 1, (Odd.strictMono_pow (by decide : Odd 3)).injective (h' 2)]

/-- The twisted sphere has branch points, and all of them are nondegenerate. -/
theorem exists_branchPoint :
    ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      HasNondegenerateBranchPoints K ∧ ∃ a, ¬ Function.Injective (K.shadowDeriv a) := by
  refine ⟨twistedSphere,
    hasNondegenerateBranchPoints_of_generic hasGenericProjection_twistedSphere,
    ⟨EuclideanSpace.single 1 1, by simp⟩, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_dIncl_eq ⟨EuclideanSpace.single 1 1, by simp⟩
    (EuclideanSpace.single 2 1) (by simp [EuclideanSpace.inner_single_right])
  have h0 : v = 0 := h (by
    rw [map_zero, shadowDeriv_twistedSphere, hv]
    ext i
    fin_cases i <;> simp)
  rw [h0, map_zero] at hv
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv

end Published2.SurfaceDiagram.SingularitiesSanity
