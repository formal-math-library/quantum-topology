import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation

/-!
# Capped surfaces

A bordism of one-manifolds `W`, composed on both sides with bordisms to the empty manifold that
have no first cohomology and do not join components of their boundary, is a closed surface. Its
first cohomology restricts isomorphically to the classes of `W` that vanish on the boundary, and
its cup product form to theirs.

## Main results

* `Canon.Bordism.map_cappedInclusion_injective`, `exists_map_cappedInclusion_eq`;
* `Canon.Bordism.interiorCupForm_eq_cupForm`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

open FiniteGauge

variable {E₀ E₁ X Y : ClosedOrientedManifold 1} (D : Bordism E₀ X) (W : Bordism X Y)
  (D' : Bordism Y E₁)

/-- The inclusion of a bordism in its composite with bordisms on both sides. -/
def cappedInclusion : C(W.carrier, ((D.comp W).comp D').carrier) :=
  (⟨((D.comp W).gluing D').inl, ((D.comp W).gluing D').continuous_inl⟩ :
      C((D.comp W).carrier, ((D.comp W).comp D').carrier)).comp
    ⟨(D.gluing W).inr, (D.gluing W).continuous_inr⟩

theorem cappedInclusion_injective : Function.Injective (cappedInclusion D W D') :=
  ((D.comp W).gluing D').inl_injective.comp (D.gluing W).inr_injective

/-- A class of the capped surface vanishes on the boundary of the surface in the middle. -/
theorem map_cappedInclusion_mem [Subsingleton (RealFirstCohomology D.carrier)]
    [Subsingleton (RealFirstCohomology D'.carrier)]
    (w : RealFirstCohomology ((D.comp W).comp D').carrier) :
    RealFirstCohomology.map (cappedInclusion D W D') w ∈ W.interiorCohomology := by
  let l : C(D.carrier, ((D.comp W).comp D').carrier) :=
    (⟨((D.comp W).gluing D').inl, ((D.comp W).gluing D').continuous_inl⟩ :
      C((D.comp W).carrier, ((D.comp W).comp D').carrier)).comp
      ⟨(D.gluing W).inl, (D.gluing W).continuous_inl⟩
  let r : C(D'.carrier, ((D.comp W).comp D').carrier) :=
    ⟨((D.comp W).gluing D').inr, ((D.comp W).gluing D').continuous_inr⟩
  have hl : (cappedInclusion D W D').comp (W.boundaryInclusion.comp inlMap) =
      l.comp (outInclusion D) := ContinuousMap.ext fun x ↦
    congrArg ((D.comp W).gluing D').inl ((D.gluing W).inl_collar_zero x).symm
  have hr : (cappedInclusion D W D').comp (W.boundaryInclusion.comp inrMap) =
      r.comp (inInclusion D') := ContinuousMap.ext fun y ↦
    ((D.comp W).gluing D').inl_collar_zero y
  rw [mem_interiorCohomology, RealFirstCohomology.map_map]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map, ContinuousMap.comp_assoc]
  · rw [hl, ← RealFirstCohomology.map_map, Subsingleton.elim (RealFirstCohomology.map l w) 0,
      map_zero]
  · rw [hr, ← RealFirstCohomology.map_map, Subsingleton.elim (RealFirstCohomology.map r w) 0,
      map_zero]

/-- A class that vanishes on the boundary extends to the capped surface. -/
theorem exists_map_cappedInclusion_eq {u : RealFirstCohomology W.carrier}
    (hu : u ∈ W.interiorCohomology) :
    ∃ w, RealFirstCohomology.map (cappedInclusion D W D') w = u := by
  rw [mem_interiorCohomology] at hu
  obtain ⟨w₁, -, hw₁⟩ := (D.gluing W).exists_hom_extension (A := ℝ) 0 u (outInclusion D)
    (inInclusion W) (fun _ ↦ rfl) (fun _ ↦ rfl) fun x ↦ by
      have e : W.boundaryInclusion.comp inlMap = inInclusion W := rfl
      rw [← e, singularHomologyMap_comp]
      exact (DFunLike.congr_fun hu _).symm
  obtain ⟨w, hw, -⟩ := ((D.comp W).gluing D').exists_hom_extension (A := ℝ) w₁ 0
    (outInclusion (D.comp W)) (inInclusion D') (fun _ ↦ rfl) (fun _ ↦ rfl) fun y ↦ by
      have e : outInclusion (D.comp W) =
          (⟨(D.gluing W).inr, (D.gluing W).continuous_inr⟩ : C(W.carrier, (D.comp W).carrier)).comp
            (W.boundaryInclusion.comp inrMap) := rfl
      rw [e, singularHomologyMap_comp]
      refine (hw₁ _).trans ?_
      rw [singularHomologyMap_comp]
      exact DFunLike.congr_fun hu _
  exact ⟨w, AddMonoidHom.ext fun x ↦ ((congrArg w
    (singularHomologyMap_comp
      (⟨((D.comp W).gluing D').inl, ((D.comp W).gluing D').continuous_inl⟩ :
        C((D.comp W).carrier, ((D.comp W).comp D').carrier))
      ⟨(D.gluing W).inr, (D.gluing W).continuous_inr⟩ x)).trans (hw _)).trans (hw₁ x)⟩

/-- A class of the capped surface is determined by the surface in the middle, when no class of
points of either boundary dies in its cap. -/
theorem map_cappedInclusion_injective [Subsingleton (RealFirstCohomology D.carrier)]
    [Subsingleton (RealFirstCohomology D'.carrier)]
    (hD : Function.Injective (reducedMap (outInclusion D) 0))
    (hD' : Function.Injective (reducedMap (inInclusion D') 0)) :
    Function.Injective (RealFirstCohomology.map (cappedInclusion D W D')) := by
  intro w w' h
  let l : C((D.comp W).carrier, ((D.comp W).comp D').carrier) :=
    ⟨((D.comp W).gluing D').inl, ((D.comp W).gluing D').continuous_inl⟩
  have h₁ : RealFirstCohomology.map l w = RealFirstCohomology.map l w' := by
    refine (D.gluing W).hom_ext (outInclusion D) (inInclusion W) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun y hy _ ↦ hD (hy.trans (map_zero _).symm)) (fun x ↦ ?_) fun x ↦ ?_
    · exact DFunLike.congr_fun (Subsingleton.elim
        (RealFirstCohomology.map (⟨(D.gluing W).inl, (D.gluing W).continuous_inl⟩ :
          C(D.carrier, (D.comp W).carrier)) (RealFirstCohomology.map l w))
        (RealFirstCohomology.map _ (RealFirstCohomology.map l w'))) x
    · exact DFunLike.congr_fun ((RealFirstCohomology.map_map _ _ w).trans
        (h.trans (RealFirstCohomology.map_map _ _ w').symm)) x
  refine ((D.comp W).gluing D').hom_ext (outInclusion (D.comp W)) (inInclusion D')
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun y _ hy ↦ hD' (hy.trans (map_zero _).symm))
    (fun x ↦ DFunLike.congr_fun h₁ x) fun x ↦ ?_
  exact DFunLike.congr_fun (Subsingleton.elim
    (RealFirstCohomology.map (⟨((D.comp W).gluing D').inr,
      ((D.comp W).gluing D').continuous_inr⟩ : C(D'.carrier, ((D.comp W).comp D').carrier)) w)
    (RealFirstCohomology.map _ w')) x

/-- The image of a point away from the collars lies away from the first seam. -/
theorem mem_away₂_of_mem_away {x : W.carrier} (hx : x ∈ W.away 1) :
    x ∈ (D.gluing W).away₂ :=
  fun ⟨y, hy⟩ ↦ hx ⟨(Sum.inl y, 0), by simp, hy⟩

/-- The image of a point away from the collars lies away from the second seam. -/
theorem inr_mem_away₁_of_mem_away {x : W.carrier} (hx : x ∈ W.away 1) :
    (D.gluing W).inr x ∈ ((D.comp W).gluing D').away₁ :=
  fun ⟨y, hy⟩ ↦ hx ⟨(Sum.inr y, 0), by simp, (D.gluing W).inr_injective hy⟩

theorem thick₁_subset_away₁ :
    (D.gluing W).thick₁ ⊆ (((D.comp W).gluing D').away₁ : Set (D.comp W).carrier) := by
  rintro q hq ⟨y, rfl⟩
  rcases hq with ⟨a, -, ha⟩ | ⟨⟨x, s⟩, -, hs⟩
  · exact (D.gluing W).inl_ne_inr a.2 ha
  · exact disjoint_left.1 W.disjoint_collars ⟨_, ((D.gluing W).seam_eq_inr hs).2⟩ ⟨_, rfl⟩

/-- The thickened first cap is open in the capped surface. -/
theorem isOpen_image_thick₁ :
    IsOpen (((D.comp W).gluing D').inl '' (D.gluing W).thick₁) := by
  have h := ((D.comp W).gluing D').isOpenEmbedding_inl.isOpenMap _
    ((D.gluing W).isOpen_thick₁.preimage
      (continuous_subtype_val : Continuous (fun q : ((D.comp W).gluing D').away₁ ↦ q.1)))
  convert h using 1
  ext p
  exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨⟨q, thick₁_subset_away₁ D W D' hq⟩, hq, hp⟩,
    fun ⟨q, hq, hp⟩ ↦ ⟨q.1, hq, hp⟩⟩

theorem disjoint_image_thick₁_thick₂ :
    Disjoint (((D.comp W).gluing D').inl '' (D.gluing W).thick₁)
      ((D.comp W).gluing D').thick₂ := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hp
  rcases hp with ⟨b, -, hb⟩ | ⟨⟨y, s⟩, -, hs⟩
  · exact ((D.comp W).gluing D').inr_ne_inl b.2 hb
  · obtain rfl := (((D.comp W).gluing D').seam_eq_inl hs).2
    rcases hq with ⟨a, -, ha⟩ | ⟨⟨x, t⟩, -, ht⟩
    · exact (D.gluing W).inl_ne_inr a.2 ha
    · exact disjoint_left.1 W.disjoint_collars ⟨_, ((D.gluing W).seam_eq_inr ht).2⟩ ⟨_, rfl⟩

/-- Outside the middle surface without its collars there are only the thickened caps. -/
theorem compl_image_away_subset :
    (cappedInclusion D W D' '' W.away 1)ᶜ ⊆
      ((D.comp W).gluing D').inl '' (D.gluing W).thick₁ ∪ ((D.comp W).gluing D').thick₂ := by
  intro p hp
  rcases ((D.comp W).gluing D').exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨b, rfl⟩
  · rcases (D.gluing W).exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl (mem_image_of_mem _ ((D.gluing W).inl_mem_thick₁ a))
    · obtain ⟨⟨x | y, t⟩, ht, rfl⟩ : w ∈ W.collars '' {q | Manifold.halfLineCoord q.2 < 1} :=
        not_not.1 fun h ↦ hp ⟨w, h, rfl⟩
      · exact Or.inl (mem_image_of_mem _ (Or.inr
          ⟨(x, Manifold.halfLineCoord t), ⟨trivial, ht⟩, ((D.gluing W).inr_collar₂ x t).symm⟩))
      · refine Or.inr (Or.inr ⟨(y, -Manifold.halfLineCoord t), ⟨trivial, by simpa using ht⟩, ?_⟩)
        exact (((D.comp W).gluing D').inl_collar₁ y t).symm
  · exact Or.inr (((D.comp W).gluing D').inr_mem_thick₂ b)

/-- A class of the capped surface vanishes on the thickened caps. -/
theorem map_subtypeInclusion_caps_eq_zero [Subsingleton (RealFirstCohomology D.carrier)]
    [Subsingleton (RealFirstCohomology D'.carrier)]
    (w : RealFirstCohomology ((D.comp W).comp D').carrier) :
    RealFirstCohomology.map (subtypeInclusion (((D.comp W).gluing D').inl '' (D.gluing W).thick₁ ∪
      ((D.comp W).gluing D').thick₂)) w = 0 := by
  let G := (D.comp W).gluing D'
  have : T2Space G.Space := inferInstanceAs (T2Space ((D.comp W).comp D').carrier)
  refine AddMonoidHom.ext fun x ↦ map_subtypeInclusion_union_eq_zero (isOpen_image_thick₁ D W D')
    G.isOpen_thick₂ (disjoint_image_thick₁_thick₂ D W D') w (fun x ↦ ?_) (fun x ↦ ?_) x
  · let e := (G.continuous_inl.isClosedEmbedding G.inl_injective).isEmbedding.toHomeomorph
    have hmem : ∀ p : ↥(G.inl '' (D.gluing W).thick₁),
        e.symm ⟨p.1, image_subset_range _ _ p.2⟩ ∈ (D.gluing W).thick₁ := fun p ↦ by
      obtain ⟨q, hq, hp⟩ := p.2
      rwa [show (e.symm ⟨p.1, image_subset_range _ _ p.2⟩) = q from
        e.symm_apply_eq.2 (Subtype.ext hp.symm)]
    let g : C(↥(G.inl '' (D.gluing W).thick₁), (D.gluing W).thick₁) :=
      ⟨fun p ↦ ⟨_, hmem p⟩,
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk hmem⟩
    let l : C((D.comp W).carrier, ((D.comp W).comp D').carrier) := ⟨G.inl, G.continuous_inl⟩
    have he : subtypeInclusion (G.inl '' (D.gluing W).thick₁) =
        l.comp ((subtypeInclusion (D.gluing W).thick₁).comp g) := ContinuousMap.ext fun p ↦
      (congrArg Subtype.val (e.apply_symm_apply ⟨p.1, image_subset_range _ _ p.2⟩)).symm
    rw [he]
    refine (congrArg w ((singularHomologyMap_comp l _ x).trans
      (congrArg _ (singularHomologyMap_comp _ g x)))).trans ?_
    exact (D.gluing W).map_thick₁_eq_zero (RealFirstCohomology.map l w)
      (fun z ↦ DFunLike.congr_fun (Subsingleton.elim
        (RealFirstCohomology.map (⟨(D.gluing W).inl, (D.gluing W).continuous_inl⟩ :
          C(D.carrier, (D.comp W).carrier)) (RealFirstCohomology.map l w)) 0) z) _
  · exact G.map_thick₂_eq_zero w
      (fun z ↦ DFunLike.congr_fun (Subsingleton.elim
        (RealFirstCohomology.map (⟨G.inr, G.continuous_inr⟩ :
          C(D'.carrier, ((D.comp W).comp D').carrier)) w) 0) z) x

theorem preservesOrientationAt_cappedInclusion {x : W.carrier} (hx : x ∈ W.away 1) :
    MDifferentiableAt (collarModel 1) (collarModel 1) (cappedInclusion D W D') x ∧
      PreservesOrientation (differential (collarModel 1) (collarModel 1)
          (cappedInclusion D W D') x).toLinearMap
        (W.orientation.orient x)
        (((D.comp W).comp D').orientation.orient (cappedInclusion D W D' x)) := by
  have h₁ := mem_away₂_of_mem_away D W hx
  have h₂ := inr_mem_away₁_of_mem_away D W D' hx
  have d₁ := ((D.gluing W).isLocalDiffeomorphAt_inr h₁).mdifferentiableAt (by simp)
  have d₂ := (((D.comp W).gluing D').isLocalDiffeomorphAt_inl h₂).mdifferentiableAt (by simp)
  exact ⟨d₂.comp x d₁, PreservesOrientationAt.comp (f := (D.gluing W).inr)
    (N := (D.comp W).carrier) (P := ((D.comp W).comp D').carrier)
    (g := ((D.comp W).gluing D').inl) (o' := (D.comp W).orientation)
    (((D.comp W).gluing D').preservesOrientationAt_inl
      (hc₁ := (D.comp W).isOrientationPreserving_gluing₁ D')
      (hc₂ := (D.comp W).isOrientationReversing_gluing₂ D') h₂)
    ((D.gluing W).preservesOrientationAt_inr (hc₁ := D.isOrientationPreserving_gluing₁ W)
      (hc₂ := D.isOrientationReversing_gluing₂ W) h₁) d₂ d₁⟩

/-- Restriction to the middle surface carries the cup product form of the capped surface to the
form on the classes that vanish on the boundary. -/
theorem interiorCupForm_eq_cupForm [IsEmpty E₀.carrier] [IsEmpty E₁.carrier]
    [Subsingleton (RealFirstCohomology D.carrier)] [Subsingleton (RealFirstCohomology D'.carrier)]
    {C : ClosedOrientedManifold 2}
    (κ : C.carrier ≃ₘ^∞⟮𝓡 2, collarModel 1⟯ ((D.comp W).comp D').carrier)
    (hκ : IsOrientationPreserving C.orientation ((D.comp W).comp D').orientation κ)
    (w w' : RealFirstCohomology ((D.comp W).comp D').carrier) {u v : W.interiorCohomology}
    (hu : (u : RealFirstCohomology W.carrier) =
      RealFirstCohomology.map (cappedInclusion D W D') w)
    (hv : (v : RealFirstCohomology W.carrier) =
      RealFirstCohomology.map (cappedInclusion D W D') w') :
    W.interiorCupForm u v =
      C.cupForm
        (RealFirstCohomology.map
          (⟨κ, κ.continuous⟩ : C(C.carrier, ((D.comp W).comp D').carrier)) w)
        (RealFirstCohomology.map
          (⟨κ, κ.continuous⟩ : C(C.carrier, ((D.comp W).comp D').carrier)) w') := by
  obtain ⟨a, ha, hnull⟩ := exists_isRepresentedBy_null (X := ((D.comp W).comp D').carrier)
    IsEmbedding.subtypeVal (map_subtypeInclusion_caps_eq_zero D W D' w)
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass w'
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle (m := 1) C.orientation
  set j := cappedInclusion D W D'
  set k : C(C.carrier, ((D.comp W).comp D').carrier) := ⟨κ, κ.continuous⟩
  set K := j '' W.away 1
  have hin : ∀ σ : SingularSimplex ((D.comp W).comp D').carrier 1, range σ ⊆ Kᶜ → a σ = 0 :=
    fun σ hσ ↦ by
      exact hnull σ fun p hp ↦ ⟨⟨p, compl_image_away_subset D W D' (hσ hp)⟩, rfl⟩
  have hKc : ∀ y ∈ (W.away 1)ᶜ, j y ∈ Kᶜ := fun y hy ⟨y', hy', he⟩ ↦
    hy (cappedInclusion_injective D W D' he ▸ hy')
  have na : W.IsCollarNull fun σ : SingularSimplex W.carrier 1 ↦ a (j.comp σ) := fun σ hσ ↦
    hin _ (by rintro _ ⟨t, rfl⟩; exact hKc _ (hσ ⟨t, rfl⟩))
  refine Eq.trans ?_ (C.cupForm_eq_evalChain hz (RealFirstCohomology.IsRepresentedBy.map ha k)
      (RealFirstCohomology.IsRepresentedBy.map hb k)).symm
  refine (W.interiorCupForm_eq_evalChain W.isClassAway_awayChain
    (hu ▸ RealFirstCohomology.IsRepresentedBy.map ha j)
    (hv ▸ RealFirstCohomology.IsRepresentedBy.map hb j) na).trans
      (((evalChain_cup_pushChain j a b W.awayChain).symm.trans ?_).trans
        (evalChain_cup_pushChain k a b z))
  set c := W.awayChain
  have hc := W.isClassAway_awayChain
  have hbd : singularBoundary ((D.comp W).comp D').carrier 1 (pushChain k 2 z) = 0 := by
    rw [← pushChain_singularBoundary, isSingularCycle_succ.1 hz.isSingularCycle, map_zero]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 1 + 1 := by
    simp
  have hK : IsCompact K := (W.isClosed_away 1).isCompact.image j.continuous
  obtain ⟨t, ht⟩ := ((D.comp W).comp D').isTopExact_of_isInteriorPoint hK
    (fun p _ ↦ ((D.comp W).comp D').isInteriorPoint_of_isEmpty p) 2
    (pushChain k 2 z - pushChain j 2 c) le_rfl
    (by
      rw [isCycleAway_succ, map_sub, hbd, zero_sub, ← pushChain_singularBoundary]
      exact neg_mem (pushChain_mem_chainsWithin j hKc hc.boundary_mem))
    fun _ p hp ↦ by
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨hd, ho⟩ := preservesOrientationAt_cappedInclusion D W D' hx
      have hzx : HasLocalOrientationClass ((D.comp W).comp D').orientation (j x)
          (pushChain k 2 z) := by
        have h := ((isFundamentalCycle_iff.1 hz).2 (κ.symm (j x))
          BoundarylessManifold.isInteriorPoint).pushChain
            (f := k) (o' := ((D.comp W).comp D').orientation) (finrank_euclideanSpace_fin)
            BoundarylessManifold.isInteriorPoint
            (((D.comp W).comp D').isInteriorPoint_of_isEmpty _)
            (κ.mdifferentiable (by simp) _) (hκ _) (fun y hy ↦ κ.injective hy)
        rwa [show k (κ.symm (j x)) = j x from κ.apply_symm_apply (j x)] at h
      exact hzx.isNullAway_sub (((D.comp W).comp D').isInteriorPoint_of_isEmpty _)
        ((hc.2 x hx).pushChain hE (W.isInteriorPoint_of_mem_away one_pos hx)
          (((D.comp W).comp D').isInteriorPoint_of_isEmpty _) hd ho
          fun y hy ↦ cappedInclusion_injective D W D' hy)
  set F := evalChain (realCupCochain a b)
  have e : F (pushChain k 2 z - pushChain j 2 c -
      singularBoundary ((D.comp W).comp D').carrier 2 t) = 0 :=
    chainsOf_le (H := F.ker) (fun σ hσ ↦ (evalChain_toChain (realCupCochain a b) σ).trans
      (mul_eq_zero_of_left (hin (σ.face 2) fun _ ⟨_, hq⟩ ↦ hσ ⟨_, hq⟩) _)) ht
  have hb0 : F (singularBoundary ((D.comp W).comp D').carrier 2 t) = 0 :=
    evalChain_realCupCochain_boundary (isRealOneCocycle_of_cycleClass ha)
      (isRealOneCocycle_of_cycleClass hb) t
  refine (sub_eq_zero.1 ?_).symm
  calc F (pushChain k 2 z) - F (pushChain j 2 c)
      = F (pushChain k 2 z - pushChain j 2 c) -
          F (singularBoundary ((D.comp W).comp D').carrier 2 t) := by
        rw [hb0, sub_zero]; exact (map_sub F _ _).symm
    _ = 0 := (map_sub F _ _).symm.trans e

end Bordism

end Canon

end
