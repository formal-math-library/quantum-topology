import Canon.Bordism.CircleReduction
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Published3.Bordism.CircleProduct

/-!
# Tests of the product of a bordism with the circle

* Every bordism has a product with the circle, for all orientation-preserving identifications of its
  ends, and only one up to equivalence; equivalent bordisms have the same products.
* The product of a cylinder with the circle is a cylinder, and reversing a bordism reverses its
  product with the circle.
* For extended bordisms of dimension three this is the product of
  `BordismB.ExtendedBordismB.IsCircleProduct`.
* A simply connected bordism, such as a sphere, is no product with the circle.
-/

namespace Published3

namespace CircleProductSanity

open BordismB
open scoped Manifold ContDiff

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' : ClosedOrientedManifold (m + 1)}
  {W W' : BordismB S S'} {Y Y' : BordismB M N}
  {e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle}
  {e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle}

/-- Example. Every bordism has a product with the circle between given copies of `M × S¹` and
`N × S¹`. -/
theorem exists_isCircleProduct (Y : BordismB M N)
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    ∃ W : BordismB S S', IsCircleProduct W Y e e' :=
  ⟨prodCircleBordism Y e he e' he', CircleBordism.toProd Y, CircleBordism.preserves_toProd Y,
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y e he e' he' t p⟩,
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y e he e' he' t q⟩⟩

/-- Property. Two products of a bordism with the circle are equivalent. -/
theorem equiv_of_isCircleProduct (h : IsCircleProduct W Y e e') (h' : IsCircleProduct W' Y e e') :
    W.Equiv W' := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, δ, hδ, hout⟩ := h
  obtain ⟨ψ', hψ', ⟨ε', hε', hin'⟩, δ', hδ', hout'⟩ := h'
  refine ⟨ψ.trans ψ'.symm, hψ.diffeomorph_trans hψ'.diffeomorph_symm,
    ⟨min ε ε', lt_min hε hε', fun p hp => ψ'.injective ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ψ'.injective ?_⟩⟩
  · exact (ψ'.apply_symm_apply _).trans ((hin _ _ (hp.trans_le (min_le_left ..))).trans
      (hin' _ _ (hp.trans_le (min_le_right ..))).symm)
  · exact (ψ'.apply_symm_apply _).trans ((hout _ _ (hp.trans_le (min_le_left ..))).trans
      (hout' _ _ (hp.trans_le (min_le_right ..))).symm)

/-- Value. The product of the cylinder over `M` with the circle is the cylinder over `M × S¹`. -/
theorem isCircleProduct_cylinder
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e) :
    IsCircleProduct (cylinder S) (cylinder M) e e := by
  let a := Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞) e
  let b : (Set.Icc (0 : ℝ) 1 × (M.carrier × Circle))
      ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡 m).prod (𝓡 1)), ((𝓡∂ 1).prod (𝓡 m)).prod (𝓡 1)⟯
        (Set.Icc (0 : ℝ) 1 × M.carrier) × Circle :=
    { toEquiv := (Equiv.prodAssoc _ _ _).symm
      contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) }
  let c := Manifold.prodCongrDiffeomorph (cylinderDiffeomorph M).symm
    (Diffeomorph.refl (𝓡 1) Circle ∞)
  refine ⟨(cylinderDiffeomorph S).trans (a.trans (b.trans c)), ?_,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩⟩
  have h1 : ((Manifold.Orientation.icc 0 1).prod S.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod (M.orientation.prod Surface.circleOrientation)) a :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.icc 0 1).preservesAt_id he
      mdifferentiable_id (e.mdifferentiable (by simp))
  have h2 : ((Manifold.Orientation.icc 0 1).prod
      (M.orientation.prod Surface.circleOrientation)).Preserves
        (((Manifold.Orientation.icc 0 1).prod M.orientation).prod Surface.circleOrientation) b :=
    Manifold.Orientation.Preserves.diffeomorph_symm (f := b.symm)
      (Manifold.Orientation.preserves_prodAssoc _ _ _)
  have h3 : (((Manifold.Orientation.icc 0 1).prod M.orientation).prod
      Surface.circleOrientation).Preserves
        ((cylinder M).orientation.prod Surface.circleOrientation) c :=
    Manifold.Orientation.Preserves.prodMap (preserves_cylinderDiffeomorph_symm M)
      Surface.circleOrientation.preservesAt_id
      ((cylinderDiffeomorph M).symm.mdifferentiable (by simp)) mdifferentiable_id
  exact (preserves_cylinderDiffeomorph S).diffeomorph_trans
    (h1.diffeomorph_trans (h2.diffeomorph_trans h3))

/-- Property. Reversing a bordism reverses its product with the circle. -/
theorem IsCircleProduct.reverse (h : IsCircleProduct W Y e e') :
    IsCircleProduct W.reverse Y.reverse e' e := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  refine ⟨ψ, ?_, hout, hin⟩
  change (-W.orientation).Preserves ((-Y.orientation).prod Surface.circleOrientation) ψ
  rw [Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.preserves_neg_neg_iff.2 hψ

/-- Property. For an extended bordism of dimension three and a surface this is the library's product
with the circle. -/
theorem extendedBordism_isCircleProduct_iff {M N : ClosedOrientedManifold 1}
    {T T' : ExtendedSurface} (W : ExtendedBordismB T T') (Y : BordismB M N)
    (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle) :
    W.IsCircleProduct Y e e' ↔ W.weight = 0 ∧ IsCircleProduct W.toBordismB Y e e' :=
  Iff.rfl

/-- Non-example. A simply connected bordism is not a product with the circle. -/
theorem not_isCircleProduct [SimplyConnectedSpace W.carrier] : ¬ IsCircleProduct W Y e e' := by
  rintro ⟨ψ, -⟩
  have : SimplyConnectedSpace (Y.carrier × Circle) :=
    ψ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨y, -⟩ := ψ (Classical.arbitrary W.carrier)
  have h := (SimplyConnectedSpace.paths_homotopic
    ((Path.refl y).prod (Circle.loop 0 1)) (.refl (y, Circle.exp 0))).map ContinuousMap.snd
  have h1 := Circle.fundamentalGroupEquiv_loop 0 1
  have h2 : Path.Homotopic.Quotient.mk (Circle.loop 0 1) = .mk (.refl _) := Quotient.sound h
  rw [h2] at h1
  exact absurd ((map_one (Circle.fundamentalGroupEquiv (Circle.exp 0))).symm.trans h1) (by decide)

end CircleProductSanity

end Published3
