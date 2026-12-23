/-
Identities, inverses and composites of diffeomorphisms of decorated surfaces.
-/
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Lemmas.Links2.ExtendedSurface.MappingCylinder
import Canon.Published2.DecoratedSurface.Diffeo

/-!
# Composition of diffeomorphisms of decorated surfaces

Diffeomorphisms of decorated surfaces can be composed and inverted.

## Main definitions

* `Published2.DecoratedSurface.Diffeo.refl S`, `Published2.DecoratedSurface.Diffeo.symm f`,
  `Published2.DecoratedSurface.Diffeo.trans f g`: the identity, inverses and composites.
-/

open scoped Manifold ContDiff
open BordismB CGP

noncomputable section

namespace Published2.DecoratedSurface

variable {r : ℕ} {S T U : CGP.DecoratedSurface r}

namespace CarriesDecorations

/-- A diffeomorphism that carries the decorations carries base points to base points. -/
theorem base_mem {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) (i : Fin S.numComponentsB) :
    f (S.base i) ∈ Set.range T.base := by
  obtain ⟨ι, hι, h, -⟩ := hf.isPullbackOn
  have := hι (x := ⟨S.base i, S.base_notMem i⟩) ⟨i, rfl⟩
  rwa [Set.mem_preimage, h] at this

/-- A diffeomorphism that carries the decorations is an isomorphism of extended surfaces. -/
theorem isIsomorphism {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) :
    ExtendedSurface.IsIsomorphism S.toExtendedSurface T.toExtendedSurface f.toHomeomorph :=
  ExtendedSurface.isIsomorphism_toHomeomorph hf.preserves hf.comap_lagrangian

/-- The identity carries the decorations. -/
theorem refl (S : CGP.DecoratedSurface r) :
    CarriesDecorations S S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  ⟨Manifold.Orientation.Preserves.id _, MarkDiscs.map_refl_image_marks S, S.isPullbackOn_refl,
    (ExtendedSurface.isIsomorphism_refl S.toExtendedSurface).comap_lagrangian⟩

/-- The inverse of a diffeomorphism that carries the decorations carries them back. -/
theorem symm {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : CarriesDecorations S T f) : CarriesDecorations T S f.symm :=
  ⟨hf.preserves.diffeomorph_symm, MarkedPoint.map_symm_image f hf.image_marks,
    CGP.DecoratedSurface.isPullbackOn_symm hf.base_mem hf.image_marks hf.isPullbackOn,
    hf.isIsomorphism.symm.comap_lagrangian⟩

/-- A composite of diffeomorphisms that carry the decorations carries them. -/
theorem trans {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    (hf : CarriesDecorations S T f) (hg : CarriesDecorations T U g) :
    CarriesDecorations S U (f.trans g) :=
  ⟨hf.preserves.diffeomorph_trans hg.preserves,
    MarkedPoint.map_trans_image hf.image_marks hg.image_marks,
    CGP.DecoratedSurface.isPullbackOn_trans hf.isPullbackOn hg.isPullbackOn,
    (hf.isIsomorphism.trans hg.isIsomorphism).comap_lagrangian⟩

end CarriesDecorations

namespace Diffeo

/-- The **identity** of a decorated surface, as a diffeomorphism of decorated surfaces.

See more: standard textbooks -/
def refl (S : CGP.DecoratedSurface r) : Diffeo S S where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  carriesDecorations := .refl S

/-- The **inverse** of a diffeomorphism of decorated surfaces.

See more: standard textbooks -/
def symm (f : Diffeo S T) : Diffeo T S where
  toDiffeomorph := f.toDiffeomorph.symm
  carriesDecorations := f.carriesDecorations.symm

/-- The **composite** of a diffeomorphism of decorated surfaces `f` from `S` to `T` with one `g`
from `T` to `U`: first `f`, then `g`.

See more: bcgp-non-semisimple-tqft p.13 -/
def trans (f : Diffeo S T) (g : Diffeo T U) : Diffeo S U where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  carriesDecorations := f.carriesDecorations.trans g.carriesDecorations

end Diffeo

end Published2.DecoratedSurface

end
