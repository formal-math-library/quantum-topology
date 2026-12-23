import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumLagrangian
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation
import Canon.Other.Proofs.TQFT.CornerBordism.Sum

/-!
# The boundary relation of a disjoint union

The relation of interior classes of a disjoint union of bordisms with corners is the product of
the relations, so it carries summed classes to summed classes.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.CornerBordism

variable {X Y X' Y' : ClosedOrientedManifold 1} {W W' : Bordism X Y} {V V' : Bordism X' Y'}
  (M : CornerBordism W W') (N : CornerBordism V V')

theorem mem_interiorRelation_sum
    {p : (W.sum V).interiorCohomology × (W'.sum V').interiorCohomology} :
    p ∈ (M.sum N).interiorRelation ↔
      (W.sumFst V p.1, W'.sumFst V' p.2) ∈ M.interiorRelation ∧
        (W.sumSnd V p.1, W'.sumSnd V' p.2) ∈ N.interiorRelation := by
  let l : C(M.carrier, (M.sum N).carrier) := ⟨Sum.inl, continuous_inl⟩
  let r : C(N.carrier, (M.sum N).carrier) := ⟨Sum.inr, continuous_inr⟩
  let side {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] (f : C(Z, Z')) :
      C(Z × Icc (0 : ℝ) 1, Z' × Icc (0 : ℝ) 1) := f.prodMap (ContinuousMap.id _)
  rw [mem_interiorRelation, mem_interiorRelation, mem_interiorRelation]
  constructor
  · rintro ⟨z, ⟨hi, ho⟩, hb, ht⟩
    replace hi : RealFirstCohomology.map (M.sum N).inSideInclusion z = 0 := hi
    replace ho : RealFirstCohomology.map (M.sum N).outSideInclusion z = 0 := ho
    refine ⟨⟨RealFirstCohomology.map l z, ⟨?_, ?_⟩, ?_, ?_⟩,
      ⟨RealFirstCohomology.map r z, ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show l.comp M.inSideInclusion =
        (M.sum N).inSideInclusion.comp (side inlMap) from rfl, ← RealFirstCohomology.map_map, hi,
        map_zero]
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show l.comp M.outSideInclusion =
        (M.sum N).outSideInclusion.comp (side inlMap) from rfl, ← RealFirstCohomology.map_map, ho,
        map_zero]
    · rw [RealFirstCohomology.map_map, show l.comp M.botInclusion =
        (M.sum N).botInclusion.comp (W.sumLeft V) from rfl, ← RealFirstCohomology.map_map, hb]
      rfl
    · rw [RealFirstCohomology.map_map, show l.comp M.topInclusion =
        (M.sum N).topInclusion.comp (W'.sumLeft V') from rfl, ← RealFirstCohomology.map_map, ht]
      rfl
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show r.comp N.inSideInclusion =
        (M.sum N).inSideInclusion.comp (side inrMap) from rfl, ← RealFirstCohomology.map_map, hi,
        map_zero]
    · show RealFirstCohomology.map _ _ = 0
      rw [RealFirstCohomology.map_map, show r.comp N.outSideInclusion =
        (M.sum N).outSideInclusion.comp (side inrMap) from rfl, ← RealFirstCohomology.map_map, ho,
        map_zero]
    · rw [RealFirstCohomology.map_map, show r.comp N.botInclusion =
        (M.sum N).botInclusion.comp (W.sumRight V) from rfl, ← RealFirstCohomology.map_map, hb]
      rfl
    · rw [RealFirstCohomology.map_map, show r.comp N.topInclusion =
        (M.sum N).topInclusion.comp (W'.sumRight V') from rfl, ← RealFirstCohomology.map_map, ht]
      rfl
  · rintro ⟨⟨z, ⟨hi, ho⟩, hb, ht⟩, z', ⟨hi', ho'⟩, hb', ht'⟩
    obtain ⟨w, el, er⟩ : ∃ w : RealFirstCohomology (M.sum N).carrier,
        RealFirstCohomology.map l w = z ∧ RealFirstCohomology.map r w = z' :=
      exists_map_inlMap_eq_map_inrMap_eq z z'
    subst el er
    replace hi : RealFirstCohomology.map M.inSideInclusion (RealFirstCohomology.map l w) = 0 := hi
    replace ho : RealFirstCohomology.map M.outSideInclusion (RealFirstCohomology.map l w) = 0 := ho
    replace hi' : RealFirstCohomology.map N.inSideInclusion (RealFirstCohomology.map r w) = 0 :=
      hi'
    replace ho' : RealFirstCohomology.map N.outSideInclusion (RealFirstCohomology.map r w) = 0 :=
      ho'
    refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine RealFirstCohomology.eq_zero_of_map_slice ?_
      refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
        rw [map_zero, RealFirstCohomology.map_map, RealFirstCohomology.map_map]
      · refine ((congrArg (fun f ↦ RealFirstCohomology.map f w) (?_ : _ =
          (l.comp M.inSideInclusion).comp ⟨fun x ↦ (x, ⟨0, by norm_num⟩),
            continuous_id.prodMk continuous_const⟩))).trans ?_
        · rfl
        · rw [← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map, hi, map_zero]
      · refine ((congrArg (fun f ↦ RealFirstCohomology.map f w) (?_ : _ =
          (r.comp N.inSideInclusion).comp ⟨fun x ↦ (x, ⟨0, by norm_num⟩),
            continuous_id.prodMk continuous_const⟩))).trans ?_
        · rfl
        · rw [← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map, hi', map_zero]
    · refine RealFirstCohomology.eq_zero_of_map_slice ?_
      refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
        rw [map_zero, RealFirstCohomology.map_map, RealFirstCohomology.map_map]
      · refine ((congrArg (fun f ↦ RealFirstCohomology.map f w) (?_ : _ =
          (l.comp M.outSideInclusion).comp ⟨fun x ↦ (x, ⟨0, by norm_num⟩),
            continuous_id.prodMk continuous_const⟩))).trans ?_
        · rfl
        · rw [← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map, ho, map_zero]
      · refine ((congrArg (fun f ↦ RealFirstCohomology.map f w) (?_ : _ =
          (r.comp N.outSideInclusion).comp ⟨fun x ↦ (x, ⟨0, by norm_num⟩),
            continuous_id.prodMk continuous_const⟩))).trans ?_
        · rfl
        · rw [← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map, ho', map_zero]
    · refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_
      · exact (RealFirstCohomology.map_map _ _ w).trans
          ((RealFirstCohomology.map_map l M.botInclusion w).symm.trans hb)
      · exact (RealFirstCohomology.map_map _ _ w).trans
          ((RealFirstCohomology.map_map r N.botInclusion w).symm.trans hb')
    · refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_
      · exact (RealFirstCohomology.map_map _ _ w).trans
          ((RealFirstCohomology.map_map l M.topInclusion w).symm.trans ht)
      · exact (RealFirstCohomology.map_map _ _ w).trans
          ((RealFirstCohomology.map_map r N.topInclusion w).symm.trans ht')

/-- The image of summed classes consists of the summed images. -/
theorem relationImage_sum (L : Submodule ℝ W.interiorCohomology)
    (L' : Submodule ℝ V.interiorCohomology) :
    relationImage (V := (W.sum V).interiorCohomology) (W := (W'.sum V').interiorCohomology)
        (M.sum N).interiorRelation (W.summedClasses V L L') =
      W'.summedClasses V'
        (relationImage (V := W.interiorCohomology) (W := W'.interiorCohomology)
          M.interiorRelation L)
        (relationImage (V := V.interiorCohomology) (W := V'.interiorCohomology)
          N.interiorRelation L') := by
  ext v
  simp only [mem_relationImage, Bordism.mem_summedClasses, mem_interiorRelation_sum]
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, h, h'⟩
    exact ⟨⟨_, hu, h⟩, _, hu', h'⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    obtain ⟨u, rfl, rfl⟩ := Bordism.exists_sum_interior p q
    exact ⟨u, ⟨hp, hq⟩, h, h'⟩

/-- The preimage of summed classes consists of the summed preimages. -/
theorem relationPreimage_sum (L : Submodule ℝ W'.interiorCohomology)
    (L' : Submodule ℝ V'.interiorCohomology) :
    relationPreimage (V := (W.sum V).interiorCohomology) (W := (W'.sum V').interiorCohomology)
        (M.sum N).interiorRelation (W'.summedClasses V' L L') =
      W.summedClasses V
        (relationPreimage (V := W.interiorCohomology) (W := W'.interiorCohomology)
          M.interiorRelation L)
        (relationPreimage (V := V.interiorCohomology) (W := V'.interiorCohomology)
          N.interiorRelation L') := by
  ext v
  simp only [mem_relationPreimage, Bordism.mem_summedClasses, mem_interiorRelation_sum]
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, h, h'⟩
    exact ⟨⟨_, hu, h⟩, _, hu', h'⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    obtain ⟨u, rfl, rfl⟩ := Bordism.exists_sum_interior p q
    exact ⟨u, ⟨hp, hq⟩, h, h'⟩

end Canon.CornerBordism

end
