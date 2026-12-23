/-
Tests for decorated cobordisms with a reparametrised incoming end.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Published2.Bordism.Reparametrise
import Canon.Published2.DecoratedCobordism.ReparamIn

/-!
# Tests of `Canon.Published2.DecoratedCobordism.ReparamIn`

The points of the incoming end are read through the diffeomorphism, and nothing else changes.  The
identity changes nothing, composites act one after the other, and a mapping cylinder stays one.
-/

namespace Published2.DecoratedCobordismReparamInSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Manifold DecoratedSurface DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' T : CGP.DecoratedSurface r}

/-- Value.  The points of the incoming end are read through the diffeomorphism, those of the
outgoing end stay. -/
theorem ends_reparamIn (M : CGP.DecoratedCobordism S T)
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (hf : CarriesDecorations S' S f)
    (x : S'.surface.carrier) (y : T.surface.carrier) :
    (reparamIn M f hf).toBordismB.inEnd x = M.toBordismB.inEnd (f x) ∧
      (reparamIn M f hf).toBordismB.outEnd y = M.toBordismB.outEnd y :=
  ⟨rfl, rfl⟩

/-- Value.  The integer stays. -/
theorem weight_reparamIn :
    ∀ (r : ℕ) [NeZero r] (S S' T : CGP.DecoratedSurface r) (M : CGP.DecoratedCobordism S T)
      (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (hf : CarriesDecorations S' S f),
      (reparamIn M f hf).weight = M.weight := by
  intros
  rfl

/-- Link.  Without the decorations this is the bordism with its incoming end reparametrised. -/
theorem toBordismB_reparamIn (M : CGP.DecoratedCobordism S T)
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (hf : CarriesDecorations S' S f) :
    (reparamIn M f hf).toBordismB = Bordism.reparamIn M.toBordismB f hf.preserves :=
  rfl

/-- Link.  A mapping cylinder of `g` whose incoming end is read through `f` is a mapping cylinder of
`f` followed by `g`; so the mapping cylinder of `f` is the cylinder read through `f`. -/
theorem isMappingCylinder_reparamIn {M : CGP.DecoratedCobordism S T}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hM : M.IsMappingCylinder g)
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (hf : CarriesDecorations S' S f) :
    (reparamIn M f hf).IsMappingCylinder (f.trans g) :=
  hM.relabelIn f hf.preserves hf.image_marks hf.base_mem hf.isPullbackOn

/-- The class stays. -/
theorem isPullbackOn_reparamIn (M : CGP.DecoratedCobordism S T)
    {f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (hf : CarriesDecorations S' S f) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        (reparamIn M f hf).cohomologyClass M.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        M.cohomologyClass (reparamIn M f hf).cohomologyClass :=
  ⟨⟨M.relabelInCompl f hf.preserves hf.image_marks, M.mapsTo_relabelInCompl f hf.preserves
    hf.image_marks hf.base_mem, fun _ => rfl, rfl⟩,
    CGP.DecoratedCobordism.isPullbackOn_id_relabelIn _ hf.preserves hf.image_marks hf.base_mem
      hf.isPullbackOn M⟩

/-- Property.  The identity changes nothing. -/
theorem isDiffeomorphic_reparamIn_refl (M : CGP.DecoratedCobordism S T) :
    (reparamIn M _ (.refl S)).IsDiffeomorphic M :=
  ⟨Diffeomorph.refl _ _ _, ⟨fun x => M.toBordismB.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩,
    ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id _), (isPullbackOn_reparamIn M _).1, rfl⟩

/-- Property.  Composites act one after the other. -/
theorem isDiffeomorphic_reparamIn_trans (M : CGP.DecoratedCobordism S T)
    {f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (hf : CarriesDecorations S' S f)
    {g : S''.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hg : CarriesDecorations S'' S' g) :
    (reparamIn M _ (hg.trans hf)).IsDiffeomorphic (reparamIn (reparamIn M f hf) g hg) := by
  have hc := ((isPullbackOn_reparamIn M (hg.trans hf)).1.trans
    (isPullbackOn_reparamIn M hf).2).trans (isPullbackOn_reparamIn (reparamIn M f hf) hg).2
  refine ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞,
    ⟨fun x => M.toBordismB.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, hc, rfl⟩
  exact ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id M.graph.figure)

end Published2.DecoratedCobordismReparamInSanity
