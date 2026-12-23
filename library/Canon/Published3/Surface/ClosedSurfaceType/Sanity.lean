import Canon.Published3.Surface.ClosedSurfaceType
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Surface.EulerPositive
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Tests for the types of closed surfaces

* The labels are the homeomorphism classes of closed connected surfaces: every such surface has
  exactly one type, every type occurs, and two surfaces are homeomorphic exactly if their types
  agree.
* The sphere is orientable of genus `0`, the torus orientable of genus `1`, the projective plane
  nonorientable with one crosscap; the plane has no type.
* The Euler characteristic of a surface of type `t` is `2` minus the Euler genus of `t`.
-/

namespace Published3

namespace ClosedSurfaceType

open AlgebraicTopology

/-- **The classification of closed surfaces**: every closed connected surface has exactly one
type. -/
theorem existsUnique_isTypeOf (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :
    ∃! t : ClosedSurfaceType, t.IsTypeOf S := by
  obtain ⟨⟨b, g⟩, h, hu⟩ := Checks.ClosedSurfaces.existsUnique_type S
  cases b with
  | true =>
    refine ⟨orientable g, h, fun t ht => ?_⟩
    cases t with
    | orientable g' => exact congrArg orientable (Prod.ext_iff.1 (hu (true, g') ht)).2
    | nonorientable k => exact absurd (Prod.ext_iff.1 (hu (false, k) ht)).1 (by simp)
  | false =>
    have hg : 0 < g := h.1
    refine ⟨nonorientable ⟨g, hg⟩, h, fun t ht => ?_⟩
    cases t with
    | orientable g' => exact absurd (Prod.ext_iff.1 (hu (true, g') ht)).1 (by simp)
    | nonorientable k =>
      exact congrArg nonorientable (PNat.eq (Prod.ext_iff.1 (hu (false, k) ht)).2)

section Homeomorph

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {s t : ClosedSurfaceType}

/-- A space homeomorphic to a surface of type `t` is a surface of type `t`. -/
theorem isTypeOf_of_homeomorph (h : t.IsTypeOf S) (e : S ≃ₜ T) : t.IsTypeOf T := by
  cases t with
  | orientable g => exact Surface.IsOfType.of_homeomorph h e
  | nonorientable k => exact Surface.IsNonorientableOfGenus.of_homeomorph h e

/-- A space has at most one type. -/
theorem eq_of_isTypeOf (h : s.IsTypeOf S) (h' : t.IsTypeOf S) : s = t := by
  cases s with
  | orientable g =>
    cases t with
    | orientable g' => exact congrArg orientable (Surface.IsOfType.genus_unique h h')
    | nonorientable k => exact absurd h (Surface.IsNonorientableOfGenus.not_isOfType h' g)
  | nonorientable j =>
    cases t with
    | orientable g => exact absurd h' (Surface.IsNonorientableOfGenus.not_isOfType h g)
    | nonorientable k =>
      exact congrArg nonorientable (PNat.eq (Surface.IsNonorientableOfGenus.genus_unique h h'))

/-- Two closed connected surfaces are homeomorphic exactly if they have the same type. -/
theorem nonempty_homeomorph_iff (h : s.IsTypeOf S) (h' : t.IsTypeOf T) :
    Nonempty (S ≃ₜ T) ↔ s = t := by
  refine ⟨fun ⟨e⟩ => eq_of_isTypeOf (isTypeOf_of_homeomorph h e) h', ?_⟩
  rintro rfl
  cases s with
  | orientable g => exact Surface.nonempty_homeomorph_of_isOfType h h'
  | nonorientable k => exact Surface.IsNonorientableOfGenus.nonempty_homeomorph h h'

end Homeomorph

/-- Every type is the type of some surface. -/
theorem exists_isTypeOf (t : ClosedSurfaceType) :
    ∃ (S : Type) (_ : TopologicalSpace S), t.IsTypeOf S := by
  cases t with
  | orientable g =>
    exact ⟨Surface.standard g, inferInstance, Surface.isOfType_of_homeomorph_standard (.refl _)⟩
  | nonorientable k =>
    exact ⟨Quotient (Relation.EqvGen.setoid (Surface.CrosscapRel k)), inferInstance, k.pos,
      Quotient.mk _, isQuotientMap_quotient_mk', fun _ _ => Quotient.eq⟩

/-- The unit sphere of `ℝ³` is orientable of genus `0` and has no other type. -/
theorem isTypeOf_sphere_iff (t : ClosedSurfaceType) :
    t.IsTypeOf (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ t = orientable 0 := by
  have h : (orientable 0).IsTypeOf (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  exact ⟨fun h' => eq_of_isTypeOf h' h, fun h' => h' ▸ h⟩

/-- The torus is orientable of genus `1` and has no other type. -/
theorem isTypeOf_torus_iff (t : ClosedSurfaceType) :
    t.IsTypeOf (Circle × Circle) ↔ t = orientable 1 :=
  ⟨fun h => eq_of_isTypeOf h Surface.isOfType_torus, fun h => h ▸ Surface.isOfType_torus⟩

/-- The surfaces with one crosscap are the projective planes: the quotients of the sphere that
identify antipodal points. -/
theorem isTypeOf_nonorientable_one_iff (S : Type*) [TopologicalSpace S] :
    (nonorientable 1).IsTypeOf S ↔ Surface.IsProjectivePlane S :=
  Checks.ClosedSurfaces.isProjectivePlane_iff_isNonorientableOfGenus_one.symm

/-- A surface of any type is compact, so the plane is no closed surface. -/
theorem compactSpace_of_isTypeOf {S : Type*} [TopologicalSpace S] {t : ClosedSurfaceType}
    (h : t.IsTypeOf S) : CompactSpace S := by
  cases t with
  | orientable g => exact Surface.IsOfType.compactSpace h
  | nonorientable k =>
    obtain ⟨-, f, hf, -⟩ := h
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ⟨hf.surjective.range_eq ▸ isCompact_range hf.continuous⟩

/-- The plane is no closed surface: it has no type. -/
theorem not_isTypeOf_plane (t : ClosedSurfaceType) : ¬ t.IsTypeOf (EuclideanSpace ℝ (Fin 2)) :=
  fun h => not_compactSpace_iff.2 inferInstance (compactSpace_of_isTypeOf h)

/-- **The Euler genus is two minus the Euler characteristic.** -/
theorem eulerCharacteristic_eq (S : Type) [TopologicalSpace S] [T2Space S]
    (t : ClosedSurfaceType) (h : t.IsTypeOf S) : eulerCharacteristic S = 2 - t.eulerGenus := by
  cases t with
  | orientable g =>
    have := Surface.IsOfType.eulerCharacteristic_eq_of_punctured h
    simpa [eulerGenus] using this
  | nonorientable k => exact Surface.IsNonorientableOfGenus.eulerCharacteristic_eq h

/-- The Euler genus of the sphere is `0`, that of the torus and of the Klein bottle is `2`, and
that of the projective plane is `1`. -/
theorem eulerGenus_values :
    (orientable 0).eulerGenus = 0 ∧ (orientable 1).eulerGenus = 2 ∧
      (nonorientable 2).eulerGenus = 2 ∧ (nonorientable 1).eulerGenus = 1 := by
  decide

end ClosedSurfaceType

end Published3
