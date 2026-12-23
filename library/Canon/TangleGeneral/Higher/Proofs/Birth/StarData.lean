import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Stage

/-!
# Smooth profiles of families of stars at the births

A marked tangle about a star fold has a smooth profile of the fold, which pulls back along maps of
vertices to such a profile of the pulled back tangle.  The folds and their values pull back, which
is all that the squeeze reads.

## Main definitions

* `TangleGeneral.Higher.FoldStar σ`: a smooth profile of a family about a fold.
* `TangleGeneral.Higher.FoldStar.spatial`: its pullback.

## Main results

* `TangleGeneral.Higher.FoldStar.fold_eq`: the fold and its values are those of the family.
* `TangleGeneral.Higher.squeezeFold_starSpatial`: the squeeze commutes with the pullback.
-/

open Set HigherBord HigherTangle CobordismLow
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- A smooth star profile of the two last directions of a family about it. -/
structure FoldStar (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) where
  /-- The profile. -/
  toProfile : StarProfile (lastTwoIntervals σ.I)
  /-- It is smooth in the time and the parameter. -/
  isSmooth : IsSmoothProfile toProfile.profile
  /-- The family is about its fold. -/
  isFold : IsFoldFamily σ toProfile
  /-- Every time of the fold is that of a fold point of the family. -/
  onFold : ∀ t, ∀ X ∈ toProfile.foldSet t,
    ∃ x ∈ σ.M, x.2.2 = t ∧ x.2.1 (axisDir k n) = X ∧ IsFoldTangent σ.M x

/-- **The fold and its values are those of the family.** -/
theorem FoldStar.fold_eq {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C C' : FoldStar σ)
    (t : ExtSimplex l) : C'.toProfile.foldSet t = C.toProfile.foldSet t ∧
      ∀ X ∈ C.toProfile.foldSet t, C'.toProfile.profile (X, t) = C.toProfile.profile (X, t) := by
  refine ⟨Subset.antisymm (fun X hX ↦ ?_) (fun X hX ↦ ?_), fun X hX ↦ ?_⟩
  · obtain ⟨x, hx, rfl, rfl, hfold⟩ := C'.onFold t X hX
    exact (C.isFold x hx hfold).1
  · obtain ⟨x, hx, rfl, rfl, hfold⟩ := C.onFold t X hX
    exact (C'.isFold x hx hfold).1
  · obtain ⟨x, hx, rfl, rfl, hfold⟩ := C.onFold t X hX
    rw [← (C'.isFold x hx hfold).2, (C.isFold x hx hfold).2]

/-- Fold points pull back to fold points. -/
theorem isFoldTangent_spatial_iff (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (f : Fin (m + 1) → Fin (l + 1)) {x : Total 0 (k + (n + 1)) m} (hx : x ∈ (σ.spatial f).M) :
    IsFoldTangent (σ.spatial f).M x ↔ IsFoldTangent σ.M (Total.map f x) := by
  rw [IsFoldTangent, IsFoldTangent, show (σ.spatial f).M = Total.map f ⁻¹' σ.M from rfl,
    σ.verticalSpace_spatial f x hx]

/-- A star profile pulled back along a map of vertices. -/
def FoldStar.spatial {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C : FoldStar σ)
    (f : Fin (m + 1) → Fin (l + 1)) : FoldStar (σ.spatial f) where
  toProfile :=
    { profile := fun z ↦ C.toProfile.profile (z.1, ExtSimplex.map f z.2)
      foldSet := fun t ↦ C.toProfile.foldSet (ExtSimplex.map f t)
      smooth := C.toProfile.smooth.pullback (ExtSimplex.continuous_map f)
      third := fun t ↦ C.toProfile.third (ExtSimplex.map f t)
      star :=
        { isOpen := C.toProfile.star.isOpen.preimage
            (continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd))
          subset := fun t ↦ C.toProfile.star.subset (ExtSimplex.map f t)
          closed := fun t ↦ C.toProfile.star.closed (ExtSimplex.map f t)
          avoid := fun t ↦ C.toProfile.star.avoid (ExtSimplex.map f t)
          exists_level := fun t ↦ C.toProfile.star.exists_level (ExtSimplex.map f t)
          unique := fun t ↦ C.toProfile.star.unique (ExtSimplex.map f t)
          rise := fun t ↦ C.toProfile.star.rise (ExtSimplex.map f t) } }
  isSmooth := by
    obtain ⟨G, hG, hGμ⟩ := C.isSmooth
    exact ⟨fun z ↦ G (z.1, ExtSimplex.pushforward f z.2),
      hG.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)),
      fun X t ↦ hGμ X (ExtSimplex.map f t)⟩
  isFold x hx hfold := C.isFold (Total.map f x) hx ((isFoldTangent_spatial_iff σ f hx).1 hfold)
  onFold t X hX := by
    obtain ⟨x, hx, he, hX', hfold⟩ := C.onFold (ExtSimplex.map f t) X hX
    have hx' : Total.map f (x.1, x.2.1, t) = x := Prod.ext rfl (Prod.ext rfl he.symm)
    have hy : (x.1, x.2.1, t) ∈ (σ.spatial f).M := by
      show Total.map f (x.1, x.2.1, t) ∈ σ.M
      rwa [hx']
    refine ⟨(x.1, x.2.1, t), hy, rfl, hX', (isFoldTangent_spatial_iff σ f hy).2 ?_⟩
    rwa [hx']

section Labelled

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}

/-- **The squeeze commutes with the pullback of the profile.** -/
theorem squeezeFold_starSpatial (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
    (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (w : Fin (l + 1) → ℝ)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).spatial f =
      squeezeFold (σ.spatial f) (C.spatial f).toProfile (C.spatial f).isFold
        (C.spatial f).isSmooth hn (w ∘ f) :=
  squeezeFold_spatial σ C.toProfile C.isFold C.isSmooth hn w f _ (C.spatial f).isFold _
    (fun _ ↦ rfl) fun _ _ _ ↦ rfl

end Labelled

end TangleGeneral.Higher
