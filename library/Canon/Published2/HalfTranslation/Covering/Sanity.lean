/-
Tests for flat structures on universal coverings.
-/
import Canon.Published2.HalfTranslation.Covering
import Canon.Published2.HalfTranslation.Basic.Sanity
import Canon.Published2.HalfTranslation.Trajectory.Sanity
import Canon.Lemmas.Links2.HalfTranslation.Covering
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Tests for flat structures on universal coverings

Every flat structure on a universal covering is the lift of a transverse pair of measured
foliations, and every lift of a stretch by more than one belongs to a pseudo-Anosov map.  The
plane over the torus has one, with the matrix of rows `(2, 1)` and `(1, 1)` as a stretch.
-/

namespace Published2.HalfTranslation.CoveringSanity

open Filter Set Complex
open Links.HalfTranslation (ofFoliations)
open scoped Topology

variable {X S Sbar : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Sbar]
  {ι : S → Sbar} {π : X → S}

/-- Every flat structure on the universal covering is the lift of a transverse pair of measured
foliations, up to the choice of natural charts. -/
theorem exists_foliations (F : FlatCovering ι π) :
    ∃ G : Surface.TransverseMeasuredFoliations ι, G.singular = π '' F.singular ∧ G.charts =
      {d | ∃ e ∈ F.charts, ∃ s : OpenPartialHomeomorph X S, ⇑s = π ∧ d = s.symm.trans e} :=
  Links.HalfTranslation.exists_foliations F

/-- The plane is no closed surface, so its flat structure does not count. -/
theorem isEmpty_plane : IsEmpty (FlatCovering (id : ℂ → ℂ) (id : ℂ → ℂ)) :=
  ⟨fun F => by
    obtain ⟨g, n, hS, -⟩ := F.isPuncturedSurface
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℂ) hS.compactSpace⟩

/-- The horizontal segments of the lift are the lifts of the horizontal segments. -/
theorem isHorizontal_lift_iff (F : Surface.TransverseMeasuredFoliations ι)
    (hι : ∃ g n, Surface.IsPuncturedSurface ι g n) (hπ : IsCoveringMap π)
    (hX : SimplyConnectedSpace X) {I : Set ℝ} {γ : ℝ → X} :
    (FlatCovering.lift F hι hπ hX).IsHorizontal I γ ↔
      ContinuousOn γ I ∧ (ofFoliations F).IsHorizontal I (π ∘ γ) := by
  constructor
  · refine fun h => ⟨TrajectorySanity.continuousOn_of_isHorizontal h, fun t ht => ?_⟩
    obtain ⟨_, ⟨e, he, s, rfl, rfl⟩, σ, c, h⟩ := h t ht
    exact ⟨e, he, σ, c, h.mono fun u hu => ⟨hu.1.2, hu.2⟩⟩
  · rintro ⟨hc, h⟩ t ht
    obtain ⟨e, he, σ, c, h⟩ := h t ht
    obtain ⟨s, hs, rfl⟩ := hπ.isLocalHomeomorph (γ t)
    refine ⟨_, ⟨e, he, s, rfl, rfl⟩, σ, c, ?_⟩
    filter_upwards [h, (hc t ht).eventually (s.open_source.mem_nhds hs)] with u hu hus
    exact ⟨⟨hus, hu.1⟩, hu.2⟩

/-! ### Lifts of stretches -/

/-- A lift of a stretch by more than one belongs to a pseudo-Anosov map of the surface. -/
theorem exists_isPseudoAnosovMap (F : FlatCovering ι π) {θ : MulAut (deckTransformations π)}
    {Φ : X ≃ₜ X} {c : ℝ} (h : F.IsStretchLift θ Φ c) (hc : 1 < c) :
    ∃ φ : S ≃ₜ S, (∀ x, φ (π x) = π (Φ x)) ∧ Surface.IsPseudoAnosovMap ι φ :=
  Links.HalfTranslation.exists_isPseudoAnosovMap F h hc

/-! ### The torus -/

open Manifold Surface.MeasuredFoliationSanity

/-- The plane with the flat structure that the eigendirections of the matrix with rows `(2, 1)` and
`(1, 1)` give the torus. -/
def torus : FlatCovering (id : FlatTorus 2 → FlatTorus 2) FlatTorus.proj :=
  .lift (torusPair id Topology.IsOpenEmbedding.id (by simp)) ⟨1, 0, isPuncturedSurface_torus⟩
    FlatTorus.isCoveringMap_proj inferInstance

/-- The natural charts of the plane over the torus are the eigencoordinates up to a constant. -/
theorem exists_eventually_eigen {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) ℂ}
    (he : e ∈ torus.charts) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e.source) :
    ∃ b, ∀ᶠ w in 𝓝 x, e w = eigen w + b := by
  obtain ⟨e, he, s, hs, rfl⟩ := he
  have hc : ContinuousAt (fun w => eigen.symm (e (s w))) x :=
    eigen.symm.continuous.continuousAt.comp
      ((e.continuousAt hx.2).comp (s.continuousAt hx.1))
  refine ⟨eigen (eigen.symm (e (s x)) - x), ?_⟩
  filter_upwards [eventually_eq_add id _ continuousAt_id hc <| by
    filter_upwards [(s.trans e).open_source.mem_nhds hx] with w hw
    exact (congrFun hs w).symm.trans (he (s w) hw.2).symm] with w hw
  show e (s w) = _
  rw [← eigen_add, ← id_eq w, ← eigen.symm_apply_eq]
  exact hw

/-- The matrix with rows `(2, 1)` and `(1, 1)` lifts a pseudo-Anosov map of the torus. -/
theorem exists_isStretchLift_torus : ∃ θ, torus.IsStretchLift θ
    (FlatTorus.latticeEquiv catMatrix).toHomeomorph factor := by
  obtain ⟨θ, hθ⟩ := Links.HalfTranslation.exists_mulAut (π := FlatTorus.proj) (φ := catHomeo)
    (Φ := (FlatTorus.latticeEquiv catMatrix).toHomeomorph) (FlatTorus.matrixDiffeo_proj catMatrix)
  refine ⟨θ, ⟨image_empty _, fun e he e' he' x hx hx' => ?_⟩, hθ⟩
  obtain ⟨b, hb⟩ := exists_eventually_eigen he hx
  obtain ⟨b', hb'⟩ := exists_eventually_eigen he' hx'
  refine ⟨1, b' - ⟨factor * b.re, factor⁻¹ * b.im⟩, ?_⟩
  filter_upwards [hb, (FlatTorus.latticeEquiv catMatrix).continuous.continuousAt.eventually hb']
    with w h1 h2
  refine h2.trans ?_
  rw [h1, show eigen (FlatTorus.latticeEquiv catMatrix w) = _ from eigen_latticeMap w]
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- Some flat structure on the plane over the torus is stretched by the matrix. -/
theorem exists_isStretchLift_catMatrix :
    ∃ (F : FlatCovering (id : FlatTorus 2 → FlatTorus 2) FlatTorus.proj)
      (θ : MulAut (deckTransformations (FlatTorus.proj (d := 2)))) (c : ℝ), 1 < c ∧
        F.IsStretchLift θ (FlatTorus.latticeEquiv Torus.catMatrix).toHomeomorph c :=
  have ⟨θ, h⟩ := exists_isStretchLift_torus
  ⟨torus, θ, factor, one_lt_factor, h⟩

/-- Some line of the plane is horizontal there and goes to a horizontal line of the torus. -/
theorem exists_isHorizontal_lift :
    ∃ (F : Surface.TransverseMeasuredFoliations (id : FlatTorus 2 → FlatTorus 2))
      (hι : ∃ g n, Surface.IsPuncturedSurface (id : FlatTorus 2 → FlatTorus 2) g n)
      (hπ : IsCoveringMap (FlatTorus.proj (d := 2)))
      (hX : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (ofFoliations F).IsHorizontal univ (FlatTorus.proj ∘ γ) ∧
        (FlatCovering.lift F hι hπ hX).IsHorizontal univ γ := by
  have h : torus.IsHorizontal univ fun t => eigen.symm t := fun t _ => by
    obtain ⟨e, he, ht⟩ := torus.exists_chart (eigen.symm t) (notMem_empty _)
    obtain ⟨b, hb⟩ := exists_eventually_eigen he ht
    have hc : ContinuousAt (fun u : ℝ => eigen.symm u) t := by fun_prop
    refine ⟨e, he, 1, b, ?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [hc.eventually hb, hc.eventually (e.open_source.mem_nhds ht)] with u hu hus
    exact ⟨hus, by simpa using hu⟩
  exact ⟨_, _, _, _, _, ((isHorizontal_lift_iff _ _ _ _).1 h).2, h⟩

/-- The identity lifts no stretch of the torus by more than one. -/
theorem not_isStretchLift_refl (θ : MulAut (deckTransformations (FlatTorus.proj (d := 2)))) {c : ℝ}
    (hc : 1 < c) : ¬ torus.IsStretchLift θ (Homeomorph.refl _) c := fun h => by
  obtain ⟨φ, hφ, hA⟩ := exists_isPseudoAnosovMap torus h hc
  obtain rfl : φ = Homeomorph.refl _ :=
    Homeomorph.ext ((Links.HalfTranslation.surjective torus).forall.2 hφ)
  exact not_isPseudoAnosovMap_refl_torus hA

end Published2.HalfTranslation.CoveringSanity
