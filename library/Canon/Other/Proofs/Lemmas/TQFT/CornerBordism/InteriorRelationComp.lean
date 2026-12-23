import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorPart
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Boundary relations of identities, composites and components

The relation of an identity cylinder is the diagonal, that of a vertical composite is the
composite of the two relations, and a relation commutes with taking parts over unions of
components.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Canon

instance Bordism.finiteDimensional_interiorCohomology {X Y : ClosedOrientedManifold 1}
    (W : Bordism X Y) : FiniteDimensional ℝ W.interiorCohomology :=
  have := addGroup_fg_singularHomology_one (X := W.carrier)
    (hasConvexNhds_of_modelWithCorners (collarModel 1))
  have := RealFirstCohomology.finiteDimensional W.carrier
  FiniteDimensional.finiteDimensional_submodule _

/-- A class on a cylinder that vanishes on one end vanishes. -/
theorem RealFirstCohomology.eq_zero_of_map_slice {Z : Type} [TopologicalSpace Z]
    {u : RealFirstCohomology (Z × Icc (0 : ℝ) 1)}
    (h : RealFirstCohomology.map
      (⟨fun z ↦ (z, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩ :
        C(Z, Z × Icc (0 : ℝ) 1)) u = 0) : u = 0 := by
  let i : C(Z, Z × Icc (0 : ℝ) 1) :=
    ⟨fun z ↦ (z, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩
  have hh : (ContinuousMap.id (Z × Icc (0 : ℝ) 1)).Homotopic
      (i.comp ⟨Prod.fst, continuous_fst⟩) := by
    refine ⟨{ toFun := fun q ↦ (q.2.1, Set.projIcc (0 : ℝ) 1 zero_le_one
                ((1 - (q.1 : ℝ)) * (q.2.2 : ℝ)))
              continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
                (continuous_projIcc.comp ((continuous_const.sub
                  (continuous_subtype_val.comp continuous_fst)).mul
                  (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
              map_zero_left := fun q ↦ ?_
              map_one_left := fun q ↦ ?_ }⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_mul, Set.projIcc_val]; rfl
    · refine Prod.ext rfl ?_
      simp only [Set.Icc.coe_one, sub_self, zero_mul]
      exact Set.projIcc_left ..
  rw [← RealFirstCohomology.map_id_apply u, RealFirstCohomology.map_eq_of_homotopic hh,
    ← RealFirstCohomology.map_map, h, map_zero]

namespace CornerBordism

variable {X Y : ClosedOrientedManifold 1} {W W' W'' : Bordism X Y}

/-- The relation of an identity cylinder is the diagonal. -/
theorem mem_interiorRelation_refl {p : W.interiorCohomology × W.interiorCohomology} :
    p ∈ (refl W).interiorRelation ↔ p.1 = p.2 := by
  let π : C((refl W).carrier, W.carrier) := ⟨Prod.fst, continuous_fst⟩
  have eb : π.comp (refl W).botInclusion = ContinuousMap.id _ :=
    ContinuousMap.ext fun w ↦ congrArg Prod.fst (Manifold.cylinderCollarBot_zero w)
  have et : π.comp (refl W).topInclusion = ContinuousMap.id _ :=
    ContinuousMap.ext fun w ↦ congrArg Prod.fst (Manifold.cylinderCollarTop_zero w)
  rw [mem_interiorRelation]
  constructor
  · rintro ⟨z, -, h₁, h₂⟩
    refine Subtype.ext ?_
    rw [← h₁, ← h₂]
    refine RealFirstCohomology.map_eq_of_homotopic ⟨{
      toFun := fun q => (q.2, q.1)
      continuous_toFun := continuous_snd.prodMk continuous_fst
      map_zero_left := fun w => ?_
      map_one_left := fun w => ?_ }⟩ z
    · exact (Manifold.cylinderCollarBot_zero w).symm
    · exact (Manifold.cylinderCollarTop_zero w).symm
  · intro h
    refine ⟨RealFirstCohomology.map π p.1, ⟨?_, ?_⟩, ?_, ?_⟩
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show π.comp (refl W).inSideInclusion =
        W.boundaryInclusion.comp (inlMap.comp ⟨Prod.fst, continuous_fst⟩) from rfl,
        ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map W.boundaryInclusion p.1.1 = 0 from p.1.2, map_zero]
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show π.comp (refl W).outSideInclusion =
        W.boundaryInclusion.comp (inrMap.comp ⟨Prod.fst, continuous_fst⟩) from rfl,
        ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map W.boundaryInclusion p.1.1 = 0 from p.1.2, map_zero]
    · rw [RealFirstCohomology.map_map, eb, RealFirstCohomology.map_id_apply]
    · rw [RealFirstCohomology.map_map, et, RealFirstCohomology.map_id_apply, h]

theorem relationImage_refl (L : Submodule ℝ W.interiorCohomology) :
    relationImage (V := W.interiorCohomology) (W := W.interiorCohomology)
      (refl W).interiorRelation L = L := by
  ext v
  simp only [mem_relationImage, mem_interiorRelation_refl]
  exact ⟨fun ⟨_, hu, e⟩ ↦ e ▸ hu, fun h ↦ ⟨v, h, rfl⟩⟩

theorem relationPreimage_refl (L : Submodule ℝ W.interiorCohomology) :
    relationPreimage (V := W.interiorCohomology) (W := W.interiorCohomology)
      (refl W).interiorRelation L = L := by
  ext v
  simp only [mem_relationPreimage, mem_interiorRelation_refl]
  exact ⟨fun ⟨_, hu, e⟩ ↦ e ▸ hu, fun h ↦ ⟨v, h, rfl⟩⟩

/-- The relation of a bordism with corners commutes with parts over unions of its components. -/
theorem interiorPart_mem_interiorRelation (M : CornerBordism W W') {s : Set M.carrier}
    (hs : IsClopen s) {p : W.interiorCohomology × W'.interiorCohomology}
    (hp : p ∈ M.interiorRelation) :
    (W.interiorPart (hs.preimage M.botInclusion.continuous) p.1,
      W'.interiorPart (hs.preimage M.topInclusion.continuous) p.2) ∈ M.interiorRelation := by
  obtain ⟨z, ⟨hz, hz'⟩, h₁, h₂⟩ := M.mem_interiorRelation.1 hp
  refine M.mem_interiorRelation.2 ⟨clopenPart hs z, ⟨?_, ?_⟩, ?_, ?_⟩
  · show RealFirstCohomology.map _ _ = 0
    rw [map_clopenPart, show RealFirstCohomology.map M.inSideInclusion z = 0 from hz, map_zero]
  · show RealFirstCohomology.map _ _ = 0
    rw [map_clopenPart, show RealFirstCohomology.map M.outSideInclusion z = 0 from hz', map_zero]
  · rw [map_clopenPart, h₁]
    rfl
  · rw [map_clopenPart, h₂]
    rfl

/-- The relation of a vertical composite is the composite of the relations. -/
theorem interiorRelation_vcomp (M : CornerBordism W W') (N : CornerBordism W' W'') :
    (M.vcomp N).interiorRelation =
      relationComp (V := W.interiorCohomology) (W := W'.interiorCohomology)
        (U := W''.interiorCohomology) M.interiorRelation N.interiorRelation := by
  let G := M.vgluing N
  let l : C(M.carrier, (M.vcomp N).carrier) := ⟨G.inl, G.continuous_inl⟩
  let r : C(N.carrier, (M.vcomp N).carrier) := ⟨G.inr, G.continuous_inr⟩
  have eb : (M.vcomp N).botInclusion = l.comp M.botInclusion := rfl
  have et : (M.vcomp N).topInclusion = r.comp N.topInclusion := rfl
  have em : l.comp M.topInclusion = r.comp N.botInclusion :=
    ContinuousMap.ext fun w ↦ G.inl_collar_zero w
  let dX : X.doubleGluing.Space → X.carrier × Icc (0 : ℝ) 1 := X.cylinderDouble.symm
  let dY : Y.doubleGluing.Space → Y.carrier × Icc (0 : ℝ) 1 := Y.cylinderDouble.symm
  have ei : l.comp M.inSideInclusion = (M.vcomp N).inSideInclusion.comp
      ⟨dX ∘ X.doubleGluing.inl,
        X.cylinderDouble.symm.continuous.comp X.doubleGluing.continuous_inl⟩ :=
    ContinuousMap.ext fun a ↦ by
      show G.inl (M.inSide (a, 0)) =
        (inFace M N).collar (X.cylinderDouble (X.cylinderDouble.symm _), 0)
      rw [Diffeomorph.apply_symm_apply]
      exact ((inFace M N).collar_zero_inl a).symm
  have eo : l.comp M.outSideInclusion = (M.vcomp N).outSideInclusion.comp
      ⟨dY ∘ Y.doubleGluing.inl,
        Y.cylinderDouble.symm.continuous.comp Y.doubleGluing.continuous_inl⟩ :=
    ContinuousMap.ext fun a ↦ by
      show G.inl (M.outSide (a, 0)) =
        (outFace M N).collar (Y.cylinderDouble (Y.cylinderDouble.symm _), 0)
      rw [Diffeomorph.apply_symm_apply]
      exact ((outFace M N).collar_zero_inl a).symm
  have ei' : r.comp N.inSideInclusion = (M.vcomp N).inSideInclusion.comp
      ⟨dX ∘ X.doubleGluing.inr,
        X.cylinderDouble.symm.continuous.comp X.doubleGluing.continuous_inr⟩ :=
    ContinuousMap.ext fun a ↦ by
      show G.inr (N.inSide (a, 0)) =
        (inFace M N).collar (X.cylinderDouble (X.cylinderDouble.symm _), 0)
      rw [Diffeomorph.apply_symm_apply]
      exact ((inFace M N).collar_zero_inr a).symm
  have eo' : r.comp N.outSideInclusion = (M.vcomp N).outSideInclusion.comp
      ⟨dY ∘ Y.doubleGluing.inr,
        Y.cylinderDouble.symm.continuous.comp Y.doubleGluing.continuous_inr⟩ :=
    ContinuousMap.ext fun a ↦ by
      show G.inr (N.outSide (a, 0)) =
        (outFace M N).collar (Y.cylinderDouble (Y.cylinderDouble.symm _), 0)
      rw [Diffeomorph.apply_symm_apply]
      exact ((outFace M N).collar_zero_inr a).symm
  ext p
  rw [mem_relationComp, mem_interiorRelation]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, h₁, h₂⟩
    replace hz : RealFirstCohomology.map (M.vcomp N).inSideInclusion z = 0 := hz
    replace hz' : RealFirstCohomology.map (M.vcomp N).outSideInclusion z = 0 := hz'
    have hM : RealFirstCohomology.map l z ∈ M.sideNullCohomology := by
      refine ⟨?_, ?_⟩
      · show RealFirstCohomology.map _ _ = 0
        rw [RealFirstCohomology.map_map, ei, ← RealFirstCohomology.map_map, hz, map_zero]
      · show RealFirstCohomology.map _ _ = 0
        rw [RealFirstCohomology.map_map, eo, ← RealFirstCohomology.map_map, hz', map_zero]
    have hN : RealFirstCohomology.map r z ∈ N.sideNullCohomology := by
      refine ⟨?_, ?_⟩
      · show RealFirstCohomology.map _ _ = 0
        rw [RealFirstCohomology.map_map, ei', ← RealFirstCohomology.map_map, hz, map_zero]
      · show RealFirstCohomology.map _ _ = 0
        rw [RealFirstCohomology.map_map, eo', ← RealFirstCohomology.map_map, hz', map_zero]
    refine ⟨⟨_, M.map_topInclusion_mem hM⟩, M.mem_interiorRelation.2 ⟨_, hM, ?_, rfl⟩,
      N.mem_interiorRelation.2 ⟨_, hN, ?_, ?_⟩⟩
    · rw [RealFirstCohomology.map_map, ← eb, h₁]
    · show _ = RealFirstCohomology.map M.topInclusion (RealFirstCohomology.map l z)
      rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map, em]
    · rw [RealFirstCohomology.map_map, ← et, h₂]
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨x, ⟨hx, hx'⟩, e₁, e₂⟩ := M.mem_interiorRelation.1 hv
    obtain ⟨y, -, f₁, f₂⟩ := N.mem_interiorRelation.1 hv'
    obtain ⟨z, zl, zr⟩ := G.exists_hom_extension x y M.topInclusion N.botInclusion (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun a ↦ DFunLike.congr_fun (e₂.trans f₁.symm) a
    have zl' : RealFirstCohomology.map l z = x := AddMonoidHom.ext zl
    have zr' : RealFirstCohomology.map r z = y := AddMonoidHom.ext zr
    replace hx : RealFirstCohomology.map M.inSideInclusion x = 0 := hx
    replace hx' : RealFirstCohomology.map M.outSideInclusion x = 0 := hx'
    refine ⟨z, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine RealFirstCohomology.eq_zero_of_map_slice ?_
      refine (RealFirstCohomology.map_map _ _ z).trans ?_
      refine (congrArg (fun f ↦ RealFirstCohomology.map f z) (show (M.vcomp N).inSideInclusion.comp
          ⟨fun z ↦ (z, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)),
            continuous_id.prodMk continuous_const⟩ =
          l.comp (M.inSideInclusion.comp
            ⟨fun z ↦ (z, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩) from
          ContinuousMap.ext fun a ↦ ((M.vcomp N).botCollar_inCollar_zero a).symm.trans
            (congrArg G.inl (M.botCollar_inCollar_zero a)))).trans ?_
      refine (RealFirstCohomology.map_map l _ z).symm.trans ?_
      rw [zl', ← RealFirstCohomology.map_map, hx, map_zero]
    · refine RealFirstCohomology.eq_zero_of_map_slice ?_
      refine (RealFirstCohomology.map_map _ _ z).trans ?_
      refine (congrArg (fun f ↦ RealFirstCohomology.map f z) (show (M.vcomp N).outSideInclusion.comp
          ⟨fun z ↦ (z, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)),
            continuous_id.prodMk continuous_const⟩ =
          l.comp (M.outSideInclusion.comp
            ⟨fun z ↦ (z, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩) from
          ContinuousMap.ext fun a ↦ ((M.vcomp N).botCollar_outCollar_zero a).symm.trans
            (congrArg G.inl (M.botCollar_outCollar_zero a)))).trans ?_
      refine (RealFirstCohomology.map_map l _ z).symm.trans ?_
      rw [zl', ← RealFirstCohomology.map_map, hx', map_zero]
    · refine (RealFirstCohomology.map_map l M.botInclusion z).symm.trans ?_
      rw [zl', e₁]
    · refine (RealFirstCohomology.map_map r N.topInclusion z).symm.trans ?_
      rw [zr', f₂]

end CornerBordism

end Canon

end
