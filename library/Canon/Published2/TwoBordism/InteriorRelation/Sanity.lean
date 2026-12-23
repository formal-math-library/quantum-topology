/-
Tests of the interior relation of a bordism with corners.
-/
import Canon.Bordism.Circle
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Published2.Bordism.BoundaryInclusion
import Canon.Published2.TwoBordism.InteriorRelation

/-!
# Tests of the interior relation

The related classes vanish on the boundaries of the two surfaces, the relation of the cylinder
`[0, 1] × S` is the equality of the classes of `S` that vanish on the boundary, and for closed
surfaces the relation consists of all pairs of restrictions.
-/

namespace Published2.TwoBordism.InteriorRelationSanity

open Set Function AlgebraicTopology BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- **Property.** A class of `S` that is related to a class of `T` vanishes on the boundary of
`S`. -/
theorem map_boundaryInclusion_source_eq_zero {W : BordismB.TwoBordism S T}
    {p : singularCohomologyB ℝ S.carrier ℝ 1 × singularCohomologyB ℝ T.carrier ℝ 1}
    (hp : p ∈ interiorRelation W) :
    singularCohomologyB.map ℝ ℝ 1 (Bordism.boundaryInclusion S) p.1 = 0 := by
  obtain ⟨c, hc, rfl⟩ := hp
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨δ, hδ, h'⟩ := W.exists_sourceCollar_outCollar
  let s : C(M.carrier ⊕ N.carrier, (cylinder M).carrier ⊕ (cylinder N).carrier) :=
    ⟨Sum.map (cylinder M).inEnd (cylinder N).inEnd,
      (cylinder M).inEnd.continuous.sumMap (cylinder N).inEnd.continuous⟩
  have hs : ((horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩).comp
      (Bordism.boundaryInclusion S) = (verticalInclusion W).comp s := by
    ext x
    rcases x with x | y
    · exact h _ _ x (h0.trans_lt hε) (h0.trans_lt hε)
    · exact h' _ _ y (h0.trans_lt hδ) (h0.trans_lt hδ)
  change singularCohomologyB.map ℝ ℝ 1 _ (singularCohomologyB.map ℝ ℝ 1 _ c) = 0
  rw [singularCohomologyB.map_map, hs, ← singularCohomologyB.map_map, LinearMap.mem_ker.1 hc,
    map_zero]

/-- **Property.** A class of `T` that is related to a class of `S` vanishes on the boundary of
`T`. -/
theorem map_boundaryInclusion_target_eq_zero {W : BordismB.TwoBordism S T}
    {p : singularCohomologyB ℝ S.carrier ℝ 1 × singularCohomologyB ℝ T.carrier ℝ 1}
    (hp : p ∈ interiorRelation W) :
    singularCohomologyB.map ℝ ℝ 1 (Bordism.boundaryInclusion T) p.2 = 0 := by
  obtain ⟨c, hc, rfl⟩ := hp
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
  obtain ⟨δ, hδ, h'⟩ := W.exists_targetCollar_outCollar
  let s : C(M.carrier ⊕ N.carrier, (cylinder M).carrier ⊕ (cylinder N).carrier) :=
    ⟨Sum.map (cylinder M).outEnd (cylinder N).outEnd,
      (cylinder M).outEnd.continuous.sumMap (cylinder N).outEnd.continuous⟩
  have hs : ((horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩).comp
      (Bordism.boundaryInclusion T) = (verticalInclusion W).comp s := by
    ext x
    rcases x with x | y
    · exact h _ _ x (h0.trans_lt hε) (h0.trans_lt hε)
    · exact h' _ _ y (h0.trans_lt hδ) (h0.trans_lt hδ)
  change singularCohomologyB.map ℝ ℝ 1 _ (singularCohomologyB.map ℝ ℝ 1 _ c) = 0
  rw [singularCohomologyB.map_map, hs, ← singularCohomologyB.map_map, LinearMap.mem_ker.1 hc,
    map_zero]

/-- **Value.** The relation of the cylinder `[0, 1] × S` is the equality of the classes of `S` that
vanish on the boundary. -/
theorem mem_interiorRelation_cylinder_iff (S : BordismB M N)
    (p : singularCohomologyB ℝ S.carrier ℝ 1 × singularCohomologyB ℝ S.carrier ℝ 1) :
    p ∈ interiorRelation (BordismB.TwoBordism.cylinder S) ↔
      p.1 = p.2 ∧ singularCohomologyB.map ℝ ℝ 1 (Bordism.boundaryInclusion S) p.1 = 0 := by
  let i₀ := (horizontalInclusion (BordismB.TwoBordism.cylinder S)).comp ⟨Sum.inl, continuous_inl⟩
  let i₁ := (horizontalInclusion (BordismB.TwoBordism.cylinder S)).comp ⟨Sum.inr, continuous_inr⟩
  have h0 (x : S.carrier) : i₀ x = ((0 : unitInterval), x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl
  have h1 (x : S.carrier) : i₁ x = ((1 : unitInterval), x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl
  constructor
  · intro hp
    refine ⟨?_, map_boundaryInclusion_source_eq_zero hp⟩
    obtain ⟨c, -, rfl⟩ := hp
    exact singularCohomologyB.map_apply_eq_of_homotopic 1
      ⟨⟨ContinuousMap.id (unitInterval × S.carrier), fun x => (h0 x).symm, fun x => (h1 x).symm⟩⟩ c
  · obtain ⟨a, b⟩ := p
    rintro ⟨h, ha⟩
    obtain rfl : a = b := h
    let π : C((BordismB.TwoBordism.cylinder S).carrier, S.carrier) := ⟨Prod.snd, continuous_snd⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 π a, LinearMap.mem_ker.2 ?_, Prod.ext ?_ ?_⟩
    · let q : C((cylinder M).carrier ⊕ (cylinder N).carrier, M.carrier ⊕ N.carrier) :=
        ⟨Sum.map (fun z => (cylinderDiffeomorph M z).2) fun z => (cylinderDiffeomorph N z).2,
          (continuous_snd.comp (cylinderDiffeomorph M).continuous).sumMap
            (continuous_snd.comp (cylinderDiffeomorph N).continuous)⟩
      have hq : π.comp (verticalInclusion (BordismB.TwoBordism.cylinder S)) =
          (Bordism.boundaryInclusion S).comp q := by
        ext x
        rcases x with x | x <;> rfl
      refine (singularCohomologyB.map_map 1 _ _ a).trans ?_
      rw [hq, ← singularCohomologyB.map_map]
      exact (congrArg _ ha).trans (map_zero _)
    · refine (singularCohomologyB.map_map 1 _ _ a).trans ?_
      exact LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a
    · refine (singularCohomologyB.map_map 1 _ _ a).trans ?_
      exact LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a

/-- **Property.** Between closed surfaces the relation consists of all pairs of restrictions of
one class. -/
theorem interiorRelation_eq_range [IsEmpty M.carrier] [IsEmpty N.carrier]
    (W : BordismB.TwoBordism S T) :
    interiorRelation W = LinearMap.range
      ((singularCohomologyB.map ℝ ℝ 1
          ((horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩)).prod
        (singularCohomologyB.map ℝ ℝ 1
          ((horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩))) := by
  have hM : IsEmpty (cylinder M).carrier := ⟨fun z => isEmptyElim (cylinderDiffeomorph M z).2⟩
  have hN : IsEmpty (cylinder N).carrier := ⟨fun z => isEmptyElim (cylinderDiffeomorph N z).2⟩
  have := singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    (X := (cylinder M).carrier ⊕ (cylinder N).carrier)
  have h : LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (verticalInclusion W)) = ⊤ :=
    LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  rw [interiorRelation, h, Submodule.map_top]

/-- **Example.** The relation of the cylinder over the annulus `[0, 1] × S¹` is zero: a class of the
annulus that vanishes on the boundary vanishes. -/
theorem interiorRelation_annulus :
    interiorRelation (BordismB.TwoBordism.cylinder (cylinder circle)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp => ?_
  obtain ⟨h, hb⟩ := (mem_interiorRelation_cylinder_iff _ p).1 hp
  have h0 : p.1 = 0 := by
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let e := cylinderDiffeomorphSwap circle
    let u : C((cylinder circle).carrier, circle.carrier × unitInterval) := ⟨e, e.continuous⟩
    let v : C(circle.carrier × unitInterval, (cylinder circle).carrier) :=
      ⟨e.symm, e.symm.continuous⟩
    have h1 := singularCohomologyB.eq_map_fst_of_contractible (0 : unitInterval) 1
      (singularCohomologyB.map ℝ ℝ 1 v p.1)
    have h2 : v.comp (prodSection circle.carrier (0 : unitInterval)) =
        (Bordism.boundaryInclusion (cylinder circle)).comp ⟨Sum.inl, continuous_inl⟩ :=
      ContinuousMap.ext fun x =>
        (congrArg e.symm (cylinderDiffeomorphSwap_inEnd circle x).symm).trans (e.symm_apply_apply _)
    rw [singularCohomologyB.map_map 1 v, h2, ← singularCohomologyB.map_map, hb, map_zero,
      map_zero] at h1
    have h3 : v.comp u = ContinuousMap.id _ := ContinuousMap.ext fun x => e.symm_apply_apply x
    have h4 := singularCohomologyB.map_map 1 v u p.1
    rw [← h1, map_zero, h3, singularCohomologyB.map_id] at h4
    exact h4.symm
  exact Prod.ext h0 (h ▸ h0)

/-- **Example.** The relation of the cylinder over the torus is the diagonal of the first
cohomology, which is not zero. -/
theorem exists_mem_interiorRelation_torus :
    ∃ a : singularCohomologyB ℝ CircleWitness.torusBordism.carrier ℝ 1,
      (a, a) ∈ interiorRelation (BordismB.TwoBordism.cylinder CircleWitness.torusBordism) ∧
        (a, 0) ∉ interiorRelation (BordismB.TwoBordism.cylinder CircleWitness.torusBordism) := by
  let f : C(CircleWitness.torusBordism.carrier, Circle) :=
    ⟨fun z => (Manifold.TorusOverHalfSpace.ofProd.symm z).1,
      continuous_fst.comp Manifold.TorusOverHalfSpace.ofProd.symm.continuous⟩
  let g := (singularCohomologyOneCircle ℝ ℝ).symm 1
  refine ⟨singularCohomologyB.map ℝ ℝ 1 f g, ?_, fun h => ?_⟩
  · refine (mem_interiorRelation_cylinder_iff _ _).2 ⟨rfl, ?_⟩
    have := singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
      (X := (ClosedOrientedManifold.empty 1).carrier ⊕ (ClosedOrientedManifold.empty 1).carrier)
    exact Subsingleton.elim _ _
  · have h0 := ((mem_interiorRelation_cylinder_iff _ _).1 h).1
    let j : C(Circle, CircleWitness.torusBordism.carrier) :=
      ⟨fun z => Manifold.TorusOverHalfSpace.ofProd (z, 1),
        Manifold.TorusOverHalfSpace.ofProd.continuous.comp (by fun_prop)⟩
    have h1 := congrArg (singularCohomologyB.map ℝ ℝ 1 j) h0
    have h2 : f.comp j = ContinuousMap.id Circle := by
      ext z
      exact congrArg (fun q : Circle × Circle => (q.1 : ℂ))
        (Manifold.TorusOverHalfSpace.ofProd.symm_apply_apply (z, 1))
    dsimp only at h1
    rw [singularCohomologyB.map_map, h2, singularCohomologyB.map_id, map_zero] at h1
    exact one_ne_zero ((LinearEquiv.symm_apply_eq _).1 (h1 : g = 0) |>.trans (map_zero _))

end Published2.TwoBordism.InteriorRelationSanity
