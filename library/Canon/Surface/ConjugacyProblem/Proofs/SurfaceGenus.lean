/-
The genus is an invariant of the surface group.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization

/-!
# The genus of a surface group

The abelianisation of the surface group of genus `g` is free of rank `2 * g`.

## Main results

* `NormalSurfaces.Conjugacy.genus_eq_of_surfaceGroup_mulEquiv`: isomorphic surface groups have the
  same genus.
-/

open Canon
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- **Isomorphic surface groups have the same genus.** -/
theorem genus_eq_of_surfaceGroup_mulEquiv {n G : ℕ} (f : SurfaceGroup n ≃* SurfaceGroup G) :
    n = G := by
  obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord n
  obtain ⟨b⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord G
  have hrank := (a.symm.trans ((MulEquiv.toAdditive f.abelianizationCongr).trans b))
  have := hrank.toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at this
  omega

end NormalSurfaces.Conjugacy
