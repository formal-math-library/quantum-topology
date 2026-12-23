import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.ArchMeridian

/-!
# Classes on a tube with arches are determined

Two classes on the complement of the vertical arcs and the arches, relative to the base points at
the bottom and at the top, are equal if they agree at the top, on the meridians of the arches and
on the vertical paths at the base points.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.eq_of_top_of_meridians_of_paths`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

namespace IsFingerPlanes

variable (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)

omit hκ in
/-- Base points of the tube in one component lie over one base point. -/
private lemma fst_eq_of_mem_connectedComponent {x y : S.surface.carrier}
    (hx : x ∈ range S.basePoint) (hy : y ∈ range S.basePoint)
    (h : y ∈ connectedComponent x) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [S.bijective_component.1 (show (fun k ↦ (ConnectedComponents.mk (S.basePoint k) :
    ConnectedComponents S.surface.carrier)) i = (fun k ↦ ConnectedComponents.mk (S.basePoint k)) j
    from (ConnectedComponents.coe_eq_coe'.2 h).symm)]

/-- A class is known from the top, from the meridians of the arches and from the vertical paths at
the base points. -/
theorem eq_of_top_of_meridians_of_paths
    {c c' : RelativeCohomologyOne ↥(hκ.fingerGraph V).imageᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' tubeBasePoints S)}
    (top : C(S.Punctured, ↥(hκ.fingerGraph V).imageᶜ))
    (hval : ∀ x, (top x : S.Tube) = (x.1, 1))
    (htop : ∀ z, RelativeCohomologyOne.toHomologyHom c (singularHomologyMap 1 top z) =
      RelativeCohomologyOne.toHomologyHom c' (singularHomologyMap 1 top z))
    (hmer : ∀ (i : Fin n) (γ : C(Circle, ↥(hκ.fingerGraph V).imageᶜ)),
      IsMeridianLoop S.surface.cylinderOrientation (hκ.fingerGraph V).image
        ((hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inr i)))) (Icc 0 1) γ →
      RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ) =
        RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ))
    (hpath : ∀ {p q : ↥(hκ.fingerGraph V).imageᶜ} (γ : Path p q)
      (hp : p ∈ Subtype.val ⁻¹' tubeBasePoints S) (hq : q ∈ Subtype.val ⁻¹' tubeBasePoints S),
      (∀ t, (γ t : S.Tube).1 ∈ range S.basePoint) →
      RelativeCohomologyOne.pathValue γ hp hq c = RelativeCohomologyOne.pathValue γ hp hq c') :
    c = c' := by
  rw [← sub_eq_zero]
  have hK := hκ.image_fingerGraph V
  refine RelativeCohomologyOne.eq_zero_of_joined _ ?_ fun p hp q hq hpq ↦ ?_
  · -- the two homomorphisms, read on the complement of the lines and arches
    let into : C(↥(Arch.obstacle S.points κ)ᶜ, ↥(hκ.fingerGraph V).imageᶜ) :=
      ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (hK.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
    let back : C(↥(hκ.fingerGraph V).imageᶜ, ↥(Arch.obstacle S.points κ)ᶜ) :=
      ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (hK.symm.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
    have hw : (RelativeCohomologyOne.toHomologyHom c).comp (singularHomologyMap 1 into) =
        (RelativeCohomologyOne.toHomologyHom c').comp (singularHomologyMap 1 into) := by
      refine Arch.hom_ext hκ.isOpenEmbedding hκ.disjoint_points hκ.pairwise_disjoint
        (back.comp top) hval (fun z ↦ ?_) fun i ↦ ?_
      · show RelativeCohomologyOne.toHomologyHom c (singularHomologyMap 1 into _) =
          RelativeCohomologyOne.toHomologyHom c' (singularHomologyMap 1 into _)
        rw [singularHomologyMap_comp, ← singularHomologyMap_comp, show into.comp back =
          ContinuousMap.id _ from rfl, singularHomologyMap_id]
        exact htop z
      · obtain ⟨γ, hγ, hγv⟩ := hκ.exists_meridianLoop_circle V i
        show RelativeCohomologyOne.toHomologyHom c (singularHomologyMap 1 into _) =
          RelativeCohomologyOne.toHomologyHom c' (singularHomologyMap 1 into _)
        rw [singularHomologyMap_loopHomologyClass, show into.comp
          (Arch.circle hκ.isOpenEmbedding hκ.disjoint_points hκ.pairwise_disjoint i) = γ from
          ContinuousMap.ext fun w ↦ Subtype.ext (hγv w).symm]
        exact hmer i γ hγ
    refine AddMonoidHom.ext fun z ↦ ?_
    have h := DFunLike.congr_fun hw (singularHomologyMap 1 back z)
    simp only [AddMonoidHom.comp_apply] at h
    rw [← singularHomologyMap_comp, show into.comp back = ContinuousMap.id _ from rfl,
      singularHomologyMap_id] at h
    rw [map_sub, AddMonoidHom.sub_apply, h, sub_self, AddMonoidHom.zero_apply]
  · -- the vertical path
    obtain ⟨γ⟩ := hpq
    have hfst : (p.1 : S.Tube).1 = (q.1 : S.Tube).1 := by
      refine fst_eq_of_mem_connectedComponent (fst_mem_of_mem_tubeBasePoints hp)
        (fst_mem_of_mem_tubeBasePoints hq) ?_
      exact (isPreconnected_range (f := fun t ↦ ((γ t).1 : S.Tube).1)
        ((continuous_fst.comp continuous_subtype_val).comp γ.continuous)).subset_connectedComponent
        ⟨0, by simp⟩ ⟨1, by simp⟩
    have hbase := fst_mem_of_mem_tubeBasePoints hp
    have hoff : ∀ s : Icc (0 : ℝ) 1, ((p.1 : S.Tube).1, s) ∉ (hκ.fingerGraph V).image := by
      intro s h
      obtain ⟨k, hk⟩ := hbase
      rcases hK.subset h with ⟨⟨i, hi⟩, -⟩ | h
      · exact S.point_ne_basePoint i k (hi.trans hk.symm)
      · obtain ⟨j, ⟨y, u⟩, -, e⟩ := mem_iUnion.1 h
        exact (hκ.disjoint_basePoints j).notMem_of_mem_left ⟨y, congrArg Prod.fst e⟩ ⟨k, hk⟩
    let δ : Path p q :=
      { toFun := fun t ↦ ⟨((p.1 : S.Tube).1, projIcc 0 1 zero_le_one
          ((1 - (t : ℝ)) * (p.1 : S.Tube).2 + t * (q.1 : S.Tube).2)), hoff _⟩
        continuous_toFun := (continuous_const.prodMk (continuous_projIcc.comp
          (by fun_prop))).subtype_mk _
        source' := Subtype.ext (Prod.ext rfl (by simp [projIcc_val]))
        target' := Subtype.ext (Prod.ext hfst (by simp [projIcc_val])) }
    exact ⟨δ, by rw [map_sub, hpath δ hp hq fun _ ↦ hbase, sub_self]⟩

end IsFingerPlanes

end Canon.DecoratedSurface

end
