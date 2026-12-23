import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallStates

/-!
# Relabellings compose, invert and add

Relabellings of decorated surfaces can be inverted and composed, and a relabelling of one summand
relabels a disjoint union of cobordisms. So two unions of a surface with empty ones are
relabelled into each other, and their identity cylinders into mapping cylinders. Composites keep
their decorations when the weights are shifted.

## Main results

* `Canon.DecoratedSurface.Relabelling.symm`, `Canon.DecoratedSurface.Relabelling.trans`;
* `Canon.DecoratedCobordism.IsDisjointUnion.relabel`;
* `Canon.DecoratedCobordism.IsComposite.addWeight`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface.Relabelling

variable {S T U : DecoratedSurface r}

lemma differential_symm_apply (L : Relabelling S T) (x : S.surface.carrier)
    (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 2) L.toDiffeomorph.symm (L.toDiffeomorph x)
      (differential (𝓡 2) (𝓡 2) L.toDiffeomorph x v) = v := by
  have h := mfderiv_comp x ((L.toDiffeomorph.symm.mdifferentiable (by simp)) _)
    ((L.toDiffeomorph.mdifferentiable (by simp)) x)
  rw [show L.toDiffeomorph.symm ∘ L.toDiffeomorph = id from
    funext L.toDiffeomorph.symm_apply_apply, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The inverse of a relabelling. -/
def symm (L : Relabelling S T) : Relabelling T S where
  toDiffeomorph := L.toDiffeomorph.symm
  preserves := L.preserves.symm_diffeomorph
  pointEquiv := L.pointEquiv.symm
  range_basePoint := by
    rw [← L.range_basePoint, image_image]
    exact (image_congr fun x _ ↦ L.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  point_eq q := by
    obtain ⟨p, rfl⟩ := L.pointEquiv.surjective q
    rw [Equiv.symm_apply_apply, L.point_eq]
    exact Bundle.TotalSpace.ext (L.toDiffeomorph.symm_apply_apply _).symm
      (heq_of_eq (L.differential_symm_apply _ _).symm)
  sign_eq q := by rw [← L.sign_eq, Equiv.apply_symm_apply]
  colour_eq q := by rw [← L.colour_eq, Equiv.apply_symm_apply]
  omega_eq g h hg := by
    rw [← L.omega_eq L.punctured L.mapsTo_punctured fun _ ↦ rfl, RelativeCohomologyOne.map_map,
      RelativeCohomologyOne.map_congr (g := ContinuousMap.id S.Punctured)
        (ContinuousMap.ext fun x ↦ Subtype.ext ((congrArg L.toDiffeomorph.symm (hg x)).trans
          (L.toDiffeomorph.symm_apply_apply _))) _ (mapsTo_id _),
      RelativeCohomologyOne.map_id]
  lagrangian_eq := by
    rw [L.lagrangian_eq, ← Submodule.comap_comp]
    refine Eq.trans (Submodule.comap_id _).symm (congrArg (Submodule.comap · _) ?_)
    refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_
    show u a = u (singularHomologyMap 1 _ (singularHomologyMap 1 _ a))
    rw [← singularHomologyMap_comp]
    exact congrArg u ((singularHomologyMap_id a).symm.trans
      (congrArg (singularHomologyMap 1 · a) (ContinuousMap.ext fun x ↦
        (L.toDiffeomorph.symm_apply_apply x).symm)))

/-- The composite of two relabellings. -/
def trans (L : Relabelling S T) (L' : Relabelling T U) : Relabelling S U where
  toDiffeomorph := L.toDiffeomorph.trans L'.toDiffeomorph
  preserves := L'.preserves.comp L.preserves (L'.toDiffeomorph.mdifferentiable (by simp))
    (L.toDiffeomorph.mdifferentiable (by simp))
  pointEquiv := L.pointEquiv.trans L'.pointEquiv
  range_basePoint := by
    rw [← L'.range_basePoint, ← L.range_basePoint, image_image]
    rfl
  point_eq p := by
    refine (L'.point_eq _).trans ?_
    rw [L.point_eq]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_comp (S.point p).proj
      ((L'.toDiffeomorph.mdifferentiable (by simp)) _)
      ((L.toDiffeomorph.mdifferentiable (by simp)) _)) _).symm)
  sign_eq p := (L'.sign_eq _).trans (L.sign_eq p)
  colour_eq p := (L'.colour_eq _).trans (L.colour_eq p)
  omega_eq g h hg := by
    rw [← L'.omega_eq L'.punctured L'.mapsTo_punctured fun _ ↦ rfl,
      ← L.omega_eq L.punctured L.mapsTo_punctured fun _ ↦ rfl, RelativeCohomologyOne.map_map]
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y ↦ Subtype.ext (hg y)) _ _ _
  lagrangian_eq := by
    rw [L'.lagrangian_eq, L.lagrangian_eq, ← Submodule.comap_comp]
    refine congrArg (Submodule.comap · _) (LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_)
    show u (singularHomologyMap 1 _ (singularHomologyMap 1 _ a)) = u (singularHomologyMap 1 _ a)
    rw [← singularHomologyMap_comp]
    rfl

end DecoratedSurface.Relabelling

namespace DecoratedCobordism

open DecoratedSurface

variable {R R' S S' T : DecoratedSurface r}

/-- A disjoint union with the first summand of its outgoing surface reparametrised. -/
theorem IsDisjointUnion.relabel {M : DecoratedCobordism R S} {N : DecoratedCobordism R' S'}
    {K : DecoratedCobordism (R.disjointUnion R') (S.disjointUnion S')}
    (h : IsDisjointUnion M N K) (L : Relabelling S T)
    (L' : Relabelling (S.disjointUnion S') (T.disjointUnion S'))
    (hl : ∀ y, L'.toDiffeomorph.symm (Sum.inl y) = Sum.inl (L.toDiffeomorph.symm y))
    (hr : ∀ y, L'.toDiffeomorph.symm (Sum.inr y) = Sum.inr y) :
    IsDisjointUnion (M.relabel L) N (K.relabel L') := by
  obtain ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, k, e, c⟩, j', k', e', c'⟩ := h
  refine ⟨hw, φ, hφ, hin, ?_, himg, hcp, hst, ⟨j, fun p hp ↦
      (postcomp_basePoints K.bordism L').superset
        (k ((postcomp_basePoints M.bordism L).subset hp)), e, ?_⟩,
    j', fun p hp ↦ (postcomp_basePoints K.bordism L').superset (k' hp), e', ?_⟩
  · rintro (y | y)
    · exact (congrArg (fun z ↦ φ (K.bordism.outFace z)) (hl y)).trans (hout _)
    · exact (congrArg (fun z ↦ φ (K.bordism.outFace z)) (hr y)).trans (hout _)
  · exact RelativeCohomologyOne.map_map_id c _ _ _
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans c'

/-- Shifting the weight of the second factor shifts that of the composite. -/
theorem IsComposite.addWeight {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T}
    {M : DecoratedCobordism R T} (h : IsComposite M₁ M₂ M) (k : ℤ) :
    IsComposite M₁ { M₂ with weight := M₂.weight + k } { M with weight := M.weight + k } := by
  obtain ⟨N₁, N₂, N, h₁, h₂, hN, hw, hg⟩ := h
  refine ⟨N₁, { N₂ with weight := N₂.weight + k }, { N with weight := N.weight + k }, h₁,
    ⟨congrArg (· + k) h₂.1, h₂.2⟩, ⟨congrArg (· + k) hN.1, hN.2⟩, ?_, hg⟩
  show N.weight + k = _
  rw [hw]
  show _ = N₁.weight + (N₂.weight + k) - _
  ring

end DecoratedCobordism

end Canon

end
