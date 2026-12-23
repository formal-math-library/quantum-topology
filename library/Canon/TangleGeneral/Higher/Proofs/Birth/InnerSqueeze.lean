import Canon.TangleGeneral.Higher.Proofs.Birth.StarData

/-!
# The squeeze after a first map

The fold profile of a family need only be smooth on smaller intervals, reached by a first natural
map of a part of the labelled tangles.  When the families there have smooth star profiles and
their squeezes are in the part, squeezing the images deforms any data of the part, from the first
map to the families whose axis is spanned by the fold.

## Main definitions

* `TangleGeneral.Higher.foldSqueezeStage`: the deformation.

## Main results

* `TangleGeneral.Higher.toSimplex_foldSqueezeStage`: its values are the squeezed images.
* `TangleGeneral.Higher.toSimplex_foldSqueezeStage_zero`: it starts at the first map.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) a).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) a).obj d)
  (hfold : ∀ {L} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))),
      squeezeFold (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _) C.toProfile
        C.isFold C.isSmooth hn w ∈ Z.obj L)

/-- Profiles of equal families squeeze them to one family. -/
theorem squeezeFold_eq_of_eq {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l} (hσ : σ = σ')
    (C : FoldStar σ.toPBordSimplex) (C' : FoldStar σ'.toPBordSimplex) (w : Fin (l + 1) → ℝ) :
    squeezeFold σ' C'.toProfile C'.isFold C'.isSmooth hn w =
      squeezeFold σ C.toProfile C.isFold C.isSmooth hn w := by
  subst hσ
  exact squeezeFold_congr_of_eq rfl C.isFold C'.isFold C.isSmooth C'.isSmooth hn w (C.fold_eq C')

/-- The squeezed image of a family, by some profile. -/
def squeezedImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    (Z : SSet).obj L :=
  ⟨_, hmem w z (hfold z).some⟩

/-- **The squeeze after the first map**, as a deformation of any data of the part. -/
def foldSqueezeStage : S.Stage where
  deform w D := S.choose (squeezedImage r hfold hn hmem w (S.toSimplex D))
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact Subtype.ext (squeezeFold_eq_of_eq hn (congrArg (fun z ↦ r.app L z) h.symm) _ _ w)
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    refine Subtype.ext (Eq.trans ?_ (squeezeFold_starSpatial _ _ hn w f.unop.toOrderHom).symm)
    refine squeezeFold_eq_of_eq hn ?_ _ _ _
    rw [S.toSimplex_comap]
    exact (ConcreteCategory.congr_hom (r.naturality f) (S.toSimplex D)).symm

/-- **Its values are the squeezed images.** -/
theorem toSimplex_foldSqueezeStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D)))) :
    (S.toSimplex ((foldSqueezeStage S r hfold hn hmem).deform w D)).1 =
      squeezeFold (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _)
        C.toProfile C.isFold C.isSmooth hn w :=
  (congrArg Subtype.val (S.toSimplex_choose _)).trans (squeezeFold_eq_of_eq hn rfl C _ w)

/-- **It starts at the first map.** -/
theorem toSimplex_foldSqueezeStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (S.toSimplex ((foldSqueezeStage S r hfold hn hmem).deform (fun _ ↦ 0) D)).1 =
      r.app L (S.toSimplex D) :=
  (congrArg Subtype.val (S.toSimplex_choose _)).trans
    (squeezeFold_zero _ _ (hfold (S.toSimplex D)).some.isFold (hfold _).some.isSmooth hn)

end TangleGeneral.Higher
