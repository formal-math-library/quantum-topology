/-
Diffeomorphisms between disjoint unions of decorated surfaces.
-/
import Canon.Lemmas.CGP.CylinderSumIdentity
import Canon.Lemmas.Links2.ExtendedSurface.Monoidal
import Canon.Published2.DecoratedSurface.DiffeoOperations

/-!
# Disjoint unions and diffeomorphisms of decorated surfaces

Diffeomorphisms of decorated surfaces have disjoint unions, and the disjoint union of decorated
surfaces is associative, commutative and unital up to diffeomorphisms of decorated surfaces.

## Main definitions

* `Published2.DecoratedSurface.Diffeo.sum f g`: the disjoint union of `f` and `g`.
* `Published2.DecoratedSurface.sumAssoc S T U`, `Published2.DecoratedSurface.sumComm S T`,
  `Published2.DecoratedSurface.sumEmpty S`: the associativity of disjoint unions, the exchange of
  the two sides and the right unit.
-/

open scoped Manifold ContDiff
open BordismB CGP

noncomputable section

namespace Published2.DecoratedSurface

variable {r : ℕ} {S S' T T' : CGP.DecoratedSurface r}

/-- The exchange of the two sides of a disjoint union carries the decorations. -/
theorem carriesDecorations_sumComm (S T : CGP.DecoratedSurface r) :
    CarriesDecorations (S.sum T) (T.sum S)
      (ClosedOrientedManifold.sumComm S.surface T.surface) :=
  ⟨ClosedOrientedManifold.preserves_sumComm _ _, CGP.DecoratedSurface.map_sumComm_image_marks S T,
    CGP.DecoratedSurface.isPullbackOn_sumComm S T,
    (ExtendedSurface.isIsomorphism_sumComm S.toExtendedSurface
      T.toExtendedSurface).comap_lagrangian⟩

/-- The disjoint union with an identity carries the decorations. -/
private theorem CarriesDecorations.sum_refl
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hf : CarriesDecorations S T f)
    (U : CGP.DecoratedSurface r) : CarriesDecorations (S.sum U) (T.sum U)
      (ClosedOrientedManifold.sumCongr f (Diffeomorph.refl (𝓡 2) U.surface.carrier ∞)) :=
  ⟨ClosedOrientedManifold.preserves_sumCongr hf.preserves (Manifold.Orientation.Preserves.id _),
    CGP.DecoratedSurface.map_sumCongr_refl_image_marks U hf.image_marks,
    CGP.DecoratedSurface.isPullbackOn_sumCongr_refl U hf.base_mem hf.image_marks hf.isPullbackOn,
    (ExtendedSurface.isIsomorphism_sumCongr hf.isIsomorphism
      (ExtendedSurface.isIsomorphism_refl U.toExtendedSurface)).comap_lagrangian⟩

/-- The disjoint union of two diffeomorphisms that carry the decorations carries them. -/
theorem CarriesDecorations.sum {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier} (hf : CarriesDecorations S T f)
    (hg : CarriesDecorations S' T' g) :
    CarriesDecorations (S.sum S') (T.sum T') (ClosedOrientedManifold.sumCongr f g) := by
  have h := (((hf.sum_refl S').trans (carriesDecorations_sumComm T S')).trans
    (hg.sum_refl T)).trans (carriesDecorations_sumComm T' T)
  refine Eq.mp (congrArg (CarriesDecorations _ _) (Diffeomorph.ext fun x => ?_)) h
  rcases x with x | y <;> rfl

/-- The **disjoint union of two diffeomorphisms** of decorated surfaces.

See more: standard textbooks -/
def Diffeo.sum (f : Diffeo S T) (g : Diffeo S' T') : Diffeo (S.sum S') (T.sum T') where
  toDiffeomorph := ClosedOrientedManifold.sumCongr f.toDiffeomorph g.toDiffeomorph
  carriesDecorations := f.carriesDecorations.sum g.carriesDecorations

/-- The **exchange of the two sides** of a disjoint union of decorated surfaces, a diffeomorphism
of decorated surfaces from `S ⊔ T` to `T ⊔ S`.

See more: bcgp-non-semisimple-tqft p.13 -/
def sumComm (S T : CGP.DecoratedSurface r) : Diffeo (S.sum T) (T.sum S) where
  toDiffeomorph := ClosedOrientedManifold.sumComm S.surface T.surface
  carriesDecorations := carriesDecorations_sumComm S T

/-- The **associativity of disjoint unions** of decorated surfaces, a diffeomorphism of decorated
surfaces from `(S ⊔ T) ⊔ U` to `S ⊔ (T ⊔ U)`.

See more: standard textbooks -/
def sumAssoc (S T U : CGP.DecoratedSurface r) : Diffeo ((S.sum T).sum U) (S.sum (T.sum U)) where
  toDiffeomorph := ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface
  carriesDecorations := ⟨ClosedOrientedManifold.preserves_sumAssoc _ _ _,
    CGP.DecoratedSurface.map_sumAssoc_image_marks S T U,
    CGP.DecoratedSurface.isPullbackOn_sumAssoc S T U,
    (ExtendedSurface.isIsomorphism_sumAssoc S.toExtendedSurface T.toExtendedSurface
      U.toExtendedSurface).comap_lagrangian⟩

/-- The **right unit of disjoint unions** of decorated surfaces, a diffeomorphism of decorated
surfaces from `S ⊔ ∅` to `S`.

See more: standard textbooks -/
def sumEmpty (S : CGP.DecoratedSurface r) : Diffeo (S.sum (.empty r)) S where
  toDiffeomorph := ClosedOrientedManifold.sumEmpty S.surface
  carriesDecorations := ⟨ClosedOrientedManifold.preserves_sumEmpty _,
    CGP.DecoratedSurface.map_sumEmpty_image_marks S,
    CGP.DecoratedSurface.isPullbackOn_sumEmpty S,
    (ExtendedSurface.isIsomorphism_sumEmpty S.toExtendedSurface).comap_lagrangian⟩

end Published2.DecoratedSurface

end
