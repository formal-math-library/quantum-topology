/-
Tests for diffeomorphisms of decorated surfaces.
-/
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.MarkedSphere
import Canon.Lemmas.CGP.TorusCylinder
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Published2.DecoratedSurface.Diffeo
import Canon.Published2.DecoratedSurface.DiffeoOperations
import Canon.Published2.ExtendedSurface.Basic.Sanity

/-!
# Tests of `Canon.Published2.DecoratedSurface.Diffeo`

A diffeomorphism that carries the decorations carries base points to base points and keeps the
number of components.  Spheres with marked points test the orientation and the marked points; tori
with Lagrangian lines test the Lagrangian subspaces.
-/

namespace Published2.DecoratedSurfaceDiffeoSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Manifold DecoratedSurface

variable {r : ℕ} {S T : CGP.DecoratedSurface r}

/-- Property.  A diffeomorphism that carries the decorations carries the base points of the first
surface onto those of the second, so the surfaces have the same number of components. -/
theorem image_range_base {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) :
    f '' Set.range S.base = Set.range T.base ∧ S.numComponentsB = T.numComponentsB := by
  have h : f '' Set.range S.base = Set.range T.base := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hf.base_mem i
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, hf.symm.base_mem i, f.apply_symm_apply _⟩
  refine ⟨h, ?_⟩
  have hS : Function.Injective S.base := fun i j hij => by
    obtain ⟨k, -, hk⟩ := S.existsUnique_base (S.base i)
    exact (hk i mem_connectedComponent).trans (hk j (hij ▸ mem_connectedComponent)).symm
  have hT : Function.Injective T.base := fun i j hij => by
    obtain ⟨k, -, hk⟩ := T.existsUnique_base (T.base i)
    exact (hk i mem_connectedComponent).trans (hk j (hij ▸ mem_connectedComponent)).symm
  have h1 := Set.ncard_image_of_injective (Set.range S.base) (EquivLike.injective f)
  rw [h, ← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hT,
    Set.ncard_image_of_injective _ hS] at h1
  simpa using h1.symm

/-- Property.  Surfaces with a diffeomorphism that carries the decorations have equally many marked
points. -/
theorem ncard_marks {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) : S.marks.ncard = T.marks.ncard := by
  rw [← hf.image_marks]
  exact (Set.InjOn.ncard_image fun p hp q hq h =>
    S.injOn_pt hp hq (EquivLike.injective f (congrArg MarkedPoint.pt h))).symm

/-- Property.  The class of the first surface takes on a loop the value of the class of the second
surface on the image of the loop. -/
theorem evalLoop_eq {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} (γ : Path y y)
    {y' : ↥(MarkedPoint.pt '' T.marks)ᶜ} (γ' : Path y' y')
    (h : ∀ t, (γ' t : T.surface.carrier) = f (γ t)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ'
        T.cohomologyClass := by
  obtain ⟨ι, hι, hf, hc⟩ := hf.isPullbackOn
  rw [← hc, relativeCohomology.evalLoop_map]
  exact relativeCohomology.evalLoop_congr _ _ _ (fun t => Subtype.ext ((hf _).trans (h t).symm)) _

/-- Link.  A diffeomorphism that carries the decorations has a mapping cylinder. -/
theorem exists_isMappingCylinder [NeZero r]
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hf : CarriesDecorations S T f) :
    ∃ M : CGP.DecoratedCobordism S T, M.IsMappingCylinder f :=
  CGP.DecoratedCobordism.exists_isMappingCylinder f hf.preserves hf.base_mem hf.image_marks
    hf.isPullbackOn

/-- Value.  Between surfaces without marked points, with the zero classes, the diffeomorphisms that
carry the decorations are those that preserve orientation and carry base points to base points and
the one Lagrangian subspace to the other. -/
theorem carriesDecorations_iff_of_unmarked (hS : S.marks = ∅) (hT : T.marks = ∅)
    (hS' : S.cohomologyClass = 0) (hT' : T.cohomologyClass = 0)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    CarriesDecorations S T f ↔ S.surface.orientation.Preserves T.surface.orientation f ∧
      (∀ i, f (S.base i) ∈ Set.range T.base) ∧
        S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian := by
  refine ⟨fun h => ⟨h.preserves, h.base_mem, h.comap_lagrangian⟩, fun ⟨h, hb, hL⟩ => ?_⟩
  have hm : MarkedPoint.map f '' S.marks = T.marks := by rw [hS, hT, Set.image_empty]
  refine ⟨h, hm, ⟨CGP.DecoratedSurface.complMap f hm, ?_, fun _ => rfl, ?_⟩, hL⟩
  · rintro z ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hb i
    exact ⟨j, hj.trans (congrArg f hi)⟩
  · rw [hS', hT', map_zero]

/-- Example and non-example.  Between the tori with Lagrangian lines, the diffeomorphisms that carry
the decorations are those that preserve orientation, fix the neutral element and carry the one line
to the other. -/
theorem carriesDecorations_lineTorus_iff :
    ∀ (r : ℕ) (u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1) (hu : u ≠ 0) (hv : v ≠ 0)
      (f : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2),
      CarriesDecorations (lineTorus r u hu) (lineTorus r v hv) f ↔
        flatTorus.orientation.Preserves flatTorus.orientation f ∧ f 0 = 0 ∧
          (Submodule.span ℝ {u}).comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
            Submodule.span ℝ {v} := by
  intro r u v hu hv f
  refine (carriesDecorations_iff_of_unmarked (S := lineTorus r u hu) (T := lineTorus r v hv)
    rfl rfl rfl rfl f).trans (and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => ?_, fun h _ => ?_⟩)
  · obtain ⟨i, hi⟩ := h (0 : Fin 1)
    exact hi.symm
  · exact ⟨(0 : Fin 1), h.symm⟩

/-- Example and non-example.  The identity of the sphere carries a finite set of marked points, with
the zero class, to another one exactly when the two sets are equal. -/
theorem carriesDecorations_markedSphere_iff :
    ∀ (r : ℕ) (P Q : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) (hP : P.Finite)
      (hQ : Q.Finite) (hP' : Set.InjOn MarkedPoint.pt P) (hQ' : Set.InjOn MarkedPoint.pt Q)
      (hbP : bottomPole ∉ MarkedPoint.pt '' P) (hbQ : bottomPole ∉ MarkedPoint.pt '' Q) hcP hcQ,
      CarriesDecorations (markedSphere P hP hP' hbP 0 hcP) (markedSphere Q hQ hQ' hbQ 0 hcQ)
        (Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞) ↔ P = Q := by
  intro r P Q hP hQ hP' hQ' hbP hbQ hcP hcQ
  constructor
  · intro h
    have h : MarkedPoint.map (Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞) ''
      P = Q := h.image_marks
    rwa [Set.image_congr fun p _ => MarkedPoint.map_refl _ p, Set.image_id'] at h
  · rintro rfl
    exact .refl _

/-- Value.  A diffeomorphism of tori with Lagrangian lines that preserves orientation and the
neutral element is a diffeomorphism of decorated surfaces exactly when it carries the one line to
the other. -/
theorem exists_diffeo_lineTorus_iff {u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hv : v ≠ 0) (f : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2)
    (hf : flatTorus.orientation.Preserves flatTorus.orientation f) (hf0 : f 0 = 0) :
    (∃ e : Diffeo (lineTorus r u hu) (lineTorus r v hv), e.toDiffeomorph = f) ↔
      (Submodule.span ℝ {u}).comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
        Submodule.span ℝ {v} := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.carriesDecorations.comap_lagrangian
  · intro h
    exact ⟨⟨f, (carriesDecorations_lineTorus_iff r u v hu hv f).2 ⟨hf, hf0, h⟩⟩, rfl⟩

/-- Example and non-example.  The identity of the torus is a diffeomorphism of decorated surfaces
between the tori with two Lagrangian lines exactly when the lines are equal. -/
theorem exists_diffeo_refl_iff :
    ∀ (r : ℕ) (u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1) (hu : u ≠ 0) (hv : v ≠ 0),
      (∃ e : Diffeo (lineTorus r u hu) (lineTorus r v hv),
        e.toDiffeomorph = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) ↔
          Submodule.span ℝ {u} = Submodule.span ℝ {v} := by
  intro r u v hu hv
  rw [exists_diffeo_lineTorus_iff hu hv _ (Orientation.Preserves.id _) rfl]
  exact iff_of_eq (congrArg (· = _) (ExtendedSurface.isIsomorphism_refl
    (lineTorus r u hu).toExtendedSurface).comap_lagrangian)

/-- Example and non-example.  The Dehn twist `(x, y) ↦ (x + y, y)` of the torus is a diffeomorphism
of decorated surfaces from the torus with the line of `dx + dy` to that with the line of `dx`, but
not to that with the line of `dx + dy`. -/
theorem exists_diffeo_dehnTwist :
    (∃ e : Diffeo (lineTorus r _ windingClassSum_ne_zero)
      (lineTorus r _ (FlatTorus.windingClassOne_ne_zero ℝ)),
        e.toDiffeomorph = FlatTorus.dehnTwist) ∧
    ¬ ∃ e : Diffeo (lineTorus r _ windingClassSum_ne_zero)
      (lineTorus r _ windingClassSum_ne_zero),
        e.toDiffeomorph = FlatTorus.dehnTwist := by
  have h0 : FlatTorus.dehnTwist 0 = 0 := by
    simpa only [FlatTorus.proj_zero] using FlatTorus.dehnTwist_proj_zero
  rw [exists_diffeo_lineTorus_iff _ _ _ FlatTorus.preserves_dehnTwist h0,
    exists_diffeo_lineTorus_iff _ _ _ FlatTorus.preserves_dehnTwist h0]
  exact ⟨ExtendedSurface.BasicSanity.isIsomorphism_dehnTwist.comap_lagrangian, fun h =>
    ExtendedSurface.BasicSanity.not_isIsomorphism_dehnTwist
      (ExtendedSurface.isIsomorphism_toHomeomorph FlatTorus.preserves_dehnTwist h)⟩

end Published2.DecoratedSurfaceDiffeoSanity
