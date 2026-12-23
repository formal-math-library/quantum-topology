/-
Rotating a tetrahedron in a pivotal 2-category.
-/
import Canon.Lemmas.Links2.PivotalTwoCategory.Rotation

/-!
# The rotation of a tetrahedron in a pivotal 2-category

The labels of an ordered tetrahedron in a pivotal 2-category have a positive and a negative space of
2-morphisms, between the two composites `[(012)3]` and `[0(123)]` of the labels of its faces. If the
last vertex is counted first, the two spaces are exchanged.

## Main definitions

* `Published2.PivotalTwoCategory.tetrahedronRotation`: the isomorphism from the negative space of
  the tetrahedron to the positive one of the rotated tetrahedron.
-/

noncomputable section

namespace Published2.PivotalTwoCategory

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} {V : Pivotal P} {A X C D E F : B} {t₀₂₃ : M.tensorObj D C ⟶ F}
  {t₁₂₃ : M.tensorObj X C ⟶ E} {t₀₁₃ : M.tensorObj A E ⟶ F}

/-- The rotation of a tetrahedron in a pivotal 2-category, which counts the last vertex first. The
tetrahedron has the labels `[012]`, `[023]`, `[013]` and `[123]` on its faces, where `[ijk]` is a
1-morphism from `[ij] ⊠ [jk]` to `[ik]`; the rotated one has the label `[012]` and rotations of the
three others. The isomorphism is from the negative space of the tetrahedron, the 2-morphisms from
`[0(123)]` to `[(012)3]`, to the positive space of the rotated tetrahedron, the 2-morphisms from
`[(301)2]` to `[3(012)]`. It bends all 1-morphisms into the unit object.

See more: standard textbooks -/
def tetrahedronRotation (t₀₁₂ : M.tensorObj A X ⟶ D) (r₀₂₃ : Rotation V t₀₂₃) (r₀₁₃ : Rotation V t₀₁₃)
    (r₁₂₃ : Rotation V t₁₂₃) :
    (assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) ≃
      (assocLeft M r₀₁₃.hom r₁₂₃.hom ⟶ assocRight M t₀₁₂ r₀₂₃.hom) :=
  (precompFullyFaithful (M.tensorObj_assoc A X C) F).homEquiv.trans
    ((r₀₁₃.assocRight r₁₂₃).homEquiv (r₀₂₃.assocLeft t₀₁₂))

end Published2.PivotalTwoCategory

end
