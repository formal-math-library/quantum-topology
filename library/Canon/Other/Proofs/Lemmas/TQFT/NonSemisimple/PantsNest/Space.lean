import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.InSpacePlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SumPlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.HolePiece
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Moves
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Product

/-!
# The nestings in space

The composite of round pants with round pants and an identity cylinder beside each other lies
planar in space as the nesting: the ball of radius four without three balls of radius `1/4`,
with radial collars and the picture of the nesting.

## Main definitions

* `Canon.RoundPants.leftRates`, `Canon.RoundPants.rightRates`: the radii along the small collars.

## Main results

* `Canon.RoundPants.exists_nestLeft`, `Canon.RoundPants.exists_nestRight`.
-/

noncomputable section

open Set Metric Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open DecoratedSurface (gradingSphere)
open DecoratedCobordism
open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- Surfaces of two grading spheres have no first cohomology. -/
private theorem subsingleton_twoSpheres (a b : ℤ) : Subsingleton (RealFirstCohomology
    ((gradingSphere r a).disjointUnion (gradingSphere r b)).surface.carrier) := by
  have hs : Subsingleton (RealFirstCohomology (UnitSphere 2)) := by
    have : Subsingleton (singularHomology 1 (UnitSphere 2)) :=
      subsingleton_singularHomology_sphere (m := 2) finrank_euclideanSpace_fin one_ne_zero
        (by norm_num)
    exact ⟨fun u v ↦ AddMonoidHom.ext fun z ↦ by
      rw [Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0, map_zero, map_zero]⟩
  exact ⟨fun _ _ ↦ RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (hs.elim _ _) (hs.elim _ _)⟩

/-- The face of a piece is the sphere of the hole. -/
private theorem IsHolePiece.val_outFace {c : ℝ} {D : Set E3} {S : DecoratedSurface r} {a : ℤ}
    {A : DecoratedCobordism S (gradingSphere r a)} {j : A.Carrier → E3}
    (h : IsHolePiece c D A j) (y : UnitSphere 2) :
    j (A.bordism.outFace y) = planePoint c 0 + (y : E3) := by
  refine (h.outCollar y).self_of_nhds.trans ?_
  rw [halfLineCoord_zero, neg_zero, RadialCollar.collarMap_zero, one_smul]

private theorem basePoint_two (a b : ℤ)
    (i : Fin ((gradingSphere r a).disjointUnion (gradingSphere r b)).numComponents) :
    ((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint i =
        Sum.inl SphereCurves.southPole ∨
      ((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint i =
        Sum.inr SphereCurves.southPole := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · exact Or.inl (by simp [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint]; rfl)
  · exact Or.inr (by simp [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint]; rfl)

private theorem val_inFace_low (a b : ℤ)
    (i : Fin ((gradingSphere r a).disjointUnion (gradingSphere r b)).numComponents) :
    domain.val (bordism.inFace
      (((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint i)) 2 ≤ 0 := by
  rcases basePoint_two a b i with h | h <;> rw [h]
  · exact (congrArg (fun v : E3 ↦ v 2) (val_inFace_inl SphereCurves.southPole)).trans_le
      (by simp [SphereCurves.southPole])
  · exact (congrArg (fun v : E3 ↦ v 2) (val_inFace_inr SphereCurves.southPole)).trans_le
      (by simp [SphereCurves.southPole])

variable {S S' : DecoratedSurface r} {a b : ℤ} {A : DecoratedCobordism S (gradingSphere r a)}
  {B : DecoratedCobordism S' (gradingSphere r b)} {DA DB : Set E3} {jA : A.Carrier → E3}
  {jB : B.Carrier → E3}

/-- Two pieces in the holes of round pants make, glued to them, a cobordism planar in the union
whose picture is that of the three and whose collars are theirs. -/
theorem exists_nested (hA : IsHolePiece (-2) DA A jA) (hB : IsHolePiece 2 DB B jB)
    (hsc : IsSimplyConnected ((DA ∪ DB ∪ region) ∩ {v : E3 | v 2 ≤ 0})) :
    ∃ (R : DecoratedCobordism (S.disjointUnion S') (gradingSphere r (a + b)))
      (ι : R.Carrier → E3),
      IsComposite (A.disjointSum B) (cobordism a b r) R ∧ R.IsPlanarIn (DA ∪ DB ∪ region) ι ∧
      R.weight = 0 ∧ R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) =
        (((RibbonPicture.ofGraph A.graph).map jA).union
          ((RibbonPicture.ofGraph B.graph).map jB)).union
            ((RibbonPicture.ofGraph (graph a b r)).map domain.val) ∧
      (∀ q z, ι (R.bordism.inCollar (Sum.inl q, z)) = jA (A.bordism.inCollar (q, z))) ∧
      (∀ q z, ι (R.bordism.inCollar (Sum.inr q, z)) = jB (B.bordism.inCollar (q, z))) ∧
      ∀ x, ι (R.bordism.outCollar x) = RadialCollar.halfCollar 0 (-1 / 4) 4 x := by
  have h₂ : (cobordism a b r).IsPlanarIn region domain.val :=
    ⟨domain.contMDiff_val, domain.val_injective, fun x ↦ (domain.bijective_differential_val x).1,
      domain.isOrientationPreserving_val, domain.range_val, fun _ hx ↦ val_image a b r hx,
      band_planar a b r, pathValue_eq_zero a b r⟩
  have hsub : ∀ {c D}, D ⊆ closedBall (planePoint c 0) 1 → ∀ v ∈ D, ‖v - planePoint c 0‖ ≤ 1 :=
    fun h v hv ↦ by simpa [mem_closedBall, dist_eq_norm] using h hv
  have hd : Disjoint DA DB := disjoint_left.2 fun v hvA hvB ↦ by
    have := norm_sub_le_norm_sub_add_norm_sub (planePoint (-2) 0) v (planePoint 2 0)
    rw [norm_sub_rev _ v, planePoint_zero_sub, norm_planePoint_zero] at this
    norm_num at this
    linarith [hsub hA.subset v hvA, hsub hB.subset v hvB]
  have h₁ := hA.planar.disjointSum hB.planar hd
  have hCA : (A.disjointSum B).HasAdaptedCollar := hA.adapted.disjointSum hB.adapted
  obtain ⟨R, φ, hC⟩ := exists_isCollarGluing (A.disjointSum B) (cobordism a b r) hCA
    (hasAdaptedInCollar_cobordism a b r)
  -- where the halves meet
  have hmeet : ∀ p q, Sum.elim jA jB p = domain.val q →
      ∃ y, p = (A.disjointSum B).bordism.outFace y := fun p q e ↦ by
    obtain ⟨-, hl, hr⟩ := mem_region.1 (domain.val_mem q)
    rcases p with x | x
    · rw [← e] at hl
      obtain ⟨y, hy⟩ := hA.exists_outFace x
        (le_antisymm (hsub hA.subset _ (hA.planar.2.2.2.2.1.subset ⟨x, rfl⟩)) hl)
      exact ⟨Sum.inl y, congrArg Sum.inl hy⟩
    · rw [← e] at hr
      obtain ⟨y, hy⟩ := hB.exists_outFace x
        (le_antisymm (hsub hB.subset _ (hB.planar.2.2.2.2.1.subset ⟨x, rfl⟩)) hr)
      exact ⟨Sum.inr y, congrArg Sum.inr hy⟩
  let σ : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ → E3 := fun p ↦ collarMap (Sum.inl p.1, p.2)
  have hσ : ∀ y, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ (y, 0) := fun y ↦
    (isLocalDiffeomorph_collarMap _).contMDiffAt.comp (y, (0 : ℝ))
      ((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have hσ₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      Sum.elim jA jB ((A.disjointSum B).bordism.outCollar p) =
        σ (p.1, -halfLineCoord p.2) := by
    rintro (y | y)
    · exact Filter.Eventually.filter_mono ((Topology.IsOpenEmbedding.inl.prodMap
        Topology.IsOpenEmbedding.id).map_nhds_eq (y, (0 : EuclideanHalfSpace 1))).ge
          (eventually_map.2 (hA.outCollar y))
    · exact Filter.Eventually.filter_mono ((Topology.IsOpenEmbedding.inr.prodMap
        Topology.IsOpenEmbedding.id).map_nhds_eq (y, (0 : EuclideanHalfSpace 1))).ge
          (eventually_map.2 (hB.outCollar y))
  have hσ₂ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      domain.val ((cobordism a b r).bordism.inCollar p) = σ (p.1, halfLineCoord p.2) :=
    fun y ↦ .of_forall fun p ↦ rfl
  -- joins below
  have hout : ∀ y : UnitSphere 2, (y : E3) 2 ≤ 0 →
      jA (A.bordism.outFace y) 2 ≤ 0 ∧ jB (B.bordism.outFace y) 2 ≤ 0 := fun y hy ↦ by
    rw [hA.val_outFace, hB.val_outFace, planePoint_add_apply_two, planePoint_add_apply_two]
    exact ⟨hy, hy⟩
  have hsouth : (SphereCurves.southPole : E3) 2 ≤ 0 := by simp [SphereCurves.southPole]
  have hj₁ : ∀ p ∈ (A.disjointSum B).basePoints, Sum.elim jA jB p 2 ≤ 0 → ∃ i,
      JoinedIn ((DA ∪ DB) ∩ {v : E3 | v 2 ≤ 0}) (Sum.elim jA jB p)
        (Sum.elim jA jB ((A.disjointSum B).bordism.outFace
          (((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint i))) := by
    rintro (x | x) - hlow
    · refine ⟨finSumFinEquiv (Sum.inl (0 : Fin 1)), ?_⟩
      rw [show ((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint
          (finSumFinEquiv (Sum.inl (0 : Fin 1))) = Sum.inl SphereCurves.southPole by
        simp [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint]; rfl]
      exact (hA.joined.joinedIn _ ⟨hA.planar.2.2.2.2.1.subset ⟨x, rfl⟩, hlow⟩ _
        ⟨hA.planar.2.2.2.2.1.subset ⟨_, rfl⟩, (hout _ hsouth).1⟩).mono
          (inter_subset_inter_left _ subset_union_left)
    · refine ⟨finSumFinEquiv (Sum.inr (0 : Fin 1)), ?_⟩
      rw [show ((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint
          (finSumFinEquiv (Sum.inr (0 : Fin 1))) = Sum.inr SphereCurves.southPole by
        simp [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint]; rfl]
      exact (hB.joined.joinedIn _ ⟨hB.planar.2.2.2.2.1.subset ⟨x, rfl⟩, hlow⟩ _
        ⟨hB.planar.2.2.2.2.1.subset ⟨_, rfl⟩, (hout _ hsouth).2⟩).mono
          (inter_subset_inter_left _ subset_union_right)
  have hin : ∀ i, domain.val ((cobordism a b r).bordism.inFace
      (((gradingSphere r a).disjointUnion (gradingSphere r b)).basePoint i)) ∈
        region ∩ {v : E3 | v 2 ≤ 0} := fun i ↦ ⟨domain.val_mem _, val_inFace_low a b i⟩
  obtain ⟨ι, hl, hr, hι⟩ := hC.exists_isPlanarIn_union h₁ h₂ hsc hj₁
    (fun q _ hq ↦ ⟨finSumFinEquiv (Sum.inl (0 : Fin 1)),
      isPathConnected_region_low.joinedIn _ ⟨domain.val_mem q, hq⟩ _ (hin _)⟩)
    (fun i j _ _ ↦ .single (Or.inr (isPathConnected_region_low.joinedIn _ (hin i) _ (hin j))))
    hmeet hσ hσ₁ hσ₂
  refine ⟨R, ι, ⟨_, _, R, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl R,
    hC.isGluing⟩, hι, ?_, hC.hasAdaptedCollar (hasAdaptedCollar_cobordism a b r),
    hC.hasAdaptedInCollar (hA.adaptedIn.disjointSum hB.adaptedIn), ?_, fun q z ↦ ?_,
    fun q z ↦ ?_, fun x ↦ ?_⟩
  · have := subsingleton_twoSpheres (r := r) a b
    rw [hC.weight, Subsingleton.elim ((A.disjointSum B).bordism.pushLagrangian
        (S.disjointUnion S').lagrangian) (source a b r).lagrangian,
      maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _)]
    show A.weight + B.weight + 0 - 0 = 0
    rw [hA.weight, hB.weight]
    rfl
  · set G := (A.disjointSum B).bordism.gluing (cobordism a b r).bordism
    have hl' : ι ∘ (φ ∘ G.inl) = Sum.elim jA jB := funext hl
    have hr' : ι ∘ (φ ∘ G.inr) = domain.val := funext hr
    have hs := hι.1.mdifferentiable (by simp)
    rw [hC.ofGraph_eq, RibbonPicture.map_union,
      RibbonPicture.map_map _ ((IsCollarGluing.contMDiff_left φ).mdifferentiable (by simp)) hs,
      RibbonPicture.map_map _ ((IsCollarGluing.contMDiff_right φ).mdifferentiable (by simp)) hs,
      hl', hr', show RibbonPicture.ofGraph (A.disjointSum B).graph = _ from
        ofGraph_disjointSum A.graph B.graph]
    refine congrArg₂ RibbonPicture.union ((RibbonPicture.map_union _ _ _).trans
      (congrArg₂ RibbonPicture.union
        ((RibbonPicture.map_map _ (fun x ↦ mdifferentiableAt_inl x)
          (h₁.1.mdifferentiable (by simp))).trans ?_)
        ((RibbonPicture.map_map _ (fun x ↦ mdifferentiableAt_inr x)
          (h₁.1.mdifferentiable (by simp))).trans ?_))) rfl
    · rw [Sum.elim_comp_inl]
    · rw [Sum.elim_comp_inr]
  · rw [hC.inCollar]
    exact hl _
  · rw [hC.inCollar]
    exact hl _
  · rw [hC.outCollar]
    exact hr _

/-- The radii along the collars of the small spheres of the left nesting. -/
def leftRates : Fin 3 → ℝ → ℝ :=
  ![RadialCollar.radius (1 / 4) (1 / 4), RadialCollar.radius (1 / 4) (1 / 4),
    fun u ↦ shellRadius (collarProfile u)]

/-- The radii along the collars of the small spheres of the right nesting. -/
def rightRates : Fin 3 → ℝ → ℝ :=
  ![fun u ↦ shellRadius (collarProfile u), RadialCollar.radius (1 / 4) (1 / 4),
    RadialCollar.radius (1 / 4) (1 / 4)]

/-- The two holes of shrunk pants within theirs. -/
private theorem mem_shrink_region {c : ℝ} {v : E3} :
    v ∈ shrink c '' region ↔ ‖v - planePoint c 0‖ ≤ 1 ∧
      1 / 4 ≤ ‖v - planePoint (c - 1 / 2) 0‖ ∧ 1 / 4 ≤ ‖v - planePoint (c + 1 / 2) 0‖ := by
  have key : ∀ w : E3, ‖shrink c w - planePoint (c - 1 / 2) 0‖ = ‖w - leftCentre‖ / 4 ∧
      ‖shrink c w - planePoint (c + 1 / 2) 0‖ = ‖w - rightCentre‖ / 4 := fun w ↦ by
    have e : ∀ d, shrink c w - planePoint (c + d) 0 = (1 / 4 : ℝ) • (w - planePoint (4 * d) 0) :=
      fun d ↦ by
      rw [shrink, smul_sub, smul_planePoint, mul_zero,
        show planePoint (c + d) 0 = planePoint c 0 + planePoint (1 / 4 * (4 * d)) 0 by
          rw [planePoint_add]; congr 1 <;> ring]
      abel
    constructor
    · rw [sub_eq_add_neg c, e, norm_smul, show (4 : ℝ) * -(1 / 2) = -2 by norm_num]
      norm_num
      rw [show planePoint (-2) 0 = leftCentre from rfl]
      ring
    · rw [e, norm_smul, show (4 : ℝ) * (1 / 2) = 2 by norm_num]
      norm_num
      rw [show planePoint 2 0 = rightCentre from rfl]
      ring
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h, hl, hr⟩ := mem_region.1 hw
    rw [norm_shrink_sub, (key w).1, (key w).2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h, hl, hr⟩
    set w : E3 := (4 : ℝ) • (v - planePoint c 0)
    have hw : shrink c w = v := by simp [shrink, w, smul_smul]
    rw [← hw, norm_shrink_sub] at h
    rw [← hw, (key w).1] at hl
    rw [← hw, (key w).2] at hr
    exact ⟨w, mem_region.2 ⟨by linarith, by linarith, by linarith⟩, hw⟩

/-- Distances on the axis and a bound on the norm. -/
private theorem axis_bounds (v : E3) (x y : ℝ) :
    |x - y| - ‖v - planePoint x 0‖ ≤ ‖v - planePoint y 0‖ ∧
      ‖v - planePoint y 0‖ ≤ ‖v - planePoint x 0‖ + |x - y| ∧
      ‖v‖ ≤ ‖v - planePoint x 0‖ + |x| := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (planePoint x 0) v (planePoint y 0)
  rw [norm_sub_rev _ v, planePoint_zero_sub, norm_planePoint_zero] at h1
  have h2 := norm_le_norm_sub_add v (planePoint x 0)
  rw [norm_planePoint_zero] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub v (planePoint x 0) (planePoint y 0)
  rw [planePoint_zero_sub, norm_planePoint_zero] at h3
  exact ⟨by linarith, h3, h2⟩

private theorem mem_nesting {c : Fin 3 → ℝ} {v : E3} :
    v ∈ closedBall 0 4 \ ⋃ i, ball (planePoint (c i) 0) (1 / 4) ↔
      ‖v‖ ≤ 4 ∧ 1 / 4 ≤ ‖v - planePoint (c 0) 0‖ ∧ 1 / 4 ≤ ‖v - planePoint (c 1) 0‖ ∧
        1 / 4 ≤ ‖v - planePoint (c 2) 0‖ := by
  simp [dist_eq_norm, Fin.forall_fin_succ]

private theorem left_union : shrink (-2) '' region ∪ shellSet 2 ∪ region =
    closedBall 0 4 \ ⋃ i, ball (planePoint (leftCentres i) 0) (1 / 4) := by
  ext v
  rw [mem_nesting]
  simp only [mem_union, mem_shrink_region, shellSet, mem_region, leftCentres, mem_ofPred_eq,
    mem_Icc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, show leftCentre = planePoint (-2) 0 from rfl,
    show rightCentre = planePoint 2 0 from rfl]
  norm_num
  obtain ⟨a1, -, a2⟩ := axis_bounds v (-2) 2
  obtain ⟨a3, b3, -⟩ := axis_bounds v (-5 / 2) (-2)
  obtain ⟨a4, b4, -⟩ := axis_bounds v (-3 / 2) (-2)
  obtain ⟨a5, -, b5⟩ := axis_bounds v 2 (-5 / 2)
  obtain ⟨a6, -, -⟩ := axis_bounds v 2 (-3 / 2)
  norm_num at a1 a2 a3 b3 a4 b4 a5 b5 a6
  constructor
  · rintro ((⟨h, hl, hr⟩ | ⟨hl, hu⟩) | ⟨h, hl, hr⟩)
    · exact ⟨by linarith, hl, hr, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, hl⟩
    · exact ⟨h, by linarith, by linarith, by linarith⟩
  · rintro ⟨h, h0, h1, h2⟩
    by_cases hL : ‖v - planePoint (-2) 0‖ ≤ 1
    · exact .inl (.inl ⟨hL, h0, h1⟩)
    by_cases hR : ‖v - planePoint 2 0‖ ≤ 1
    · exact .inl (.inr ⟨h2, hR⟩)
    exact .inr ⟨h, (not_le.1 hL).le, (not_le.1 hR).le⟩

private theorem right_union : shellSet (-2) ∪ shrink 2 '' region ∪ region =
    closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4) := by
  ext v
  rw [mem_nesting]
  simp only [mem_union, mem_shrink_region, shellSet, mem_region, rightCentres, mem_ofPred_eq,
    mem_Icc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, show leftCentre = planePoint (-2) 0 from rfl,
    show rightCentre = planePoint 2 0 from rfl]
  norm_num
  obtain ⟨a1, -, a2⟩ := axis_bounds v 2 (-2)
  obtain ⟨a3, b3, -⟩ := axis_bounds v (5 / 2) 2
  obtain ⟨a4, b4, -⟩ := axis_bounds v (3 / 2) 2
  obtain ⟨a5, -, b5⟩ := axis_bounds v (-2) (5 / 2)
  obtain ⟨a6, -, -⟩ := axis_bounds v (-2) (3 / 2)
  norm_num at a1 a2 a3 b3 a4 b4 a5 b5 a6
  constructor
  · rintro ((⟨hl, hu⟩ | ⟨h, hl, hr⟩) | ⟨h, hl, hr⟩)
    · exact ⟨by linarith, hl, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, hl, hr⟩
    · exact ⟨h, by linarith, by linarith, by linarith⟩
  · rintro ⟨h, h0, h1, h2⟩
    by_cases hL : ‖v - planePoint (-2) 0‖ ≤ 1
    · exact .inl (.inl ⟨h0, hL⟩)
    by_cases hR : ‖v - planePoint 2 0‖ ≤ 1
    · exact .inl (.inr ⟨hR, h1, h2⟩)
    exact .inr ⟨h, (not_le.1 hL).le, (not_le.1 hR).le⟩

/-- The lower half of a ball without three small balls on the axis is simply connected. -/
private theorem isSimplyConnected_nesting {c : Fin 3 → ℝ} (hin : ∀ i, |c i| ≤ 5 / 2)
    (hap : ∀ i j, i ≠ j → 1 ≤ |c i - c j|) :
    IsSimplyConnected ((closedBall 0 4 \ ⋃ i, ball (planePoint (c i) 0) (1 / 4)) ∩
      {v : E3 | v 2 ≤ 0}) := by
  let R : RoundRegion :=
    { numHoles := 3
      centre := 0
      radius := 4
      holeCentre := fun i ↦ planePoint (c i) 0
      holeRadius := fun _ ↦ 1 / 4
      radius_pos := by norm_num
      holeRadius_pos := fun _ ↦ by norm_num
      inside := fun i ↦ by
        rw [dist_zero_right, norm_planePoint_zero]
        linarith [hin i]
      apart := fun i j h ↦ by
        rw [dist_eq_norm, planePoint_zero_sub, norm_planePoint_zero]
        linarith [hap i j h] }
  exact R.isSimplyConnected_lowerHalf (by simp [R]) fun i ↦ by simp [R]

/-- The collar of the shrunk pants at their small spheres. -/
private theorem shrink_inCollar (c : ℝ) (k l : ℤ) (y : UnitSphere 2) (z : EuclideanHalfSpace 1) :
    shrink c (domain.val ((cobordism k l r).bordism.inCollar (Sum.inl y, z))) =
        planePoint (c - 1 / 2) 0 +
          RadialCollar.radius (1 / 4) (1 / 4) (halfLineCoord z) • (y : E3) ∧
      shrink c (domain.val ((cobordism k l r).bordism.inCollar (Sum.inr y, z))) =
        planePoint (c + 1 / 2) 0 +
          RadialCollar.radius (1 / 4) (1 / 4) (halfLineCoord z) • (y : E3) := by
  have e : ∀ x : ℝ, shrink c (planePoint x 0 +
      RadialCollar.radius (1 / 4) 1 (halfLineCoord z) • (y : E3)) =
      planePoint (c + x / 4) 0 +
        RadialCollar.radius (1 / 4) (1 / 4) (halfLineCoord z) • (y : E3) := fun x ↦ by
    rw [shrink, smul_add, smul_planePoint, smul_smul, mul_zero, ← add_assoc, planePoint_add,
      add_zero, RadialCollar.radius, RadialCollar.radius]
    congr 2 <;> ring
  constructor
  · exact (e (-2)).trans (by norm_num [sub_eq_add_neg])
  · exact (e 2).trans (by norm_num)

variable (k l p : ℤ) (r)

/-- The left nesting in space. -/
theorem exists_nestLeft :
    ∃ (R : DecoratedCobordism ((source k l r).disjointUnion (gradingSphere r p))
        (gradingSphere r (k + l + p))) (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)),
      IsComposite ((cobordism k l r).disjointSum (gradingSphere r p).identityCylinder)
        (cobordism (k + l) p r) R ∧
      R.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (leftCentres i) 0) (1 / 4)) ι ∧
      R.weight = 0 ∧ R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) = nestLeftPicture k l p r ∧
      (∀ q z, ι (R.bordism.inCollar (q, z)) = planePoint (leftCentres (nestHole q).1) 0 +
        leftRates (nestHole q).1 (halfLineCoord z) •
          ((nestHole q).2 : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ x, ι (R.bordism.outCollar x) = RadialCollar.halfCollar 0 (-1 / 4) 4 x := by
  obtain ⟨R, ι, hR, hP, hw, ho, hi, hpic, hl, hr, hout⟩ := exists_nested
    (isHolePiece_shrink (r := r) k l (-2)) (isHolePiece_shell (r := r) p 2) (by
      rw [left_union]
      refine isSimplyConnected_nesting (fun i ↦ ?_) fun i j h ↦ ?_
      · fin_cases i <;> norm_num [leftCentres]
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [leftCentres])
  rw [left_union] at hP
  refine ⟨R, ι, hR, hP, hw, ho, hi, hpic, ?_, hout⟩
  rintro ((y | y) | y) z
  · refine (hl _ z).trans ?_
    refine (shrink_inCollar (-2) k l y z).1.trans ?_
    norm_num [leftCentres, leftRates, nestHole]
  · refine (hl _ z).trans ?_
    refine (shrink_inCollar (-2) k l y z).2.trans ?_
    norm_num [leftCentres, leftRates, nestHole]
  · refine (hr _ z).trans ?_
    rfl

/-- The right nesting in space. -/
theorem exists_nestRight :
    ∃ (R : DecoratedCobordism ((gradingSphere r k).disjointUnion (source l p r))
        (gradingSphere r (k + (l + p)))) (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)),
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum (cobordism l p r))
        (cobordism k (l + p) r) R ∧
      R.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) ι ∧
      R.weight = 0 ∧ R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) = nestRightPicture k l p r ∧
      (∀ (q : UnitSphere 2 ⊕ UnitSphere 2 ⊕ UnitSphere 2) z,
        ι (R.bordism.inCollar (q, z)) =
          planePoint (rightCentres (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1) 0 +
          rightRates (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1 (halfLineCoord z) •
            ((nestHole ((Equiv.sumAssoc _ _ _).symm q)).2 : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ x, ι (R.bordism.outCollar x) = RadialCollar.halfCollar 0 (-1 / 4) 4 x := by
  obtain ⟨R, ι, hR, hP, hw, ho, hi, hpic, hl, hr, hout⟩ := exists_nested
    (isHolePiece_shell (r := r) k (-2)) (isHolePiece_shrink (r := r) l p 2) (by
      rw [right_union]
      refine isSimplyConnected_nesting (fun i ↦ ?_) fun i j h ↦ ?_
      · fin_cases i <;> norm_num [rightCentres]
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [rightCentres])
  rw [right_union] at hP
  refine ⟨R, ι, hR, hP, hw, ho, hi, hpic, ?_, hout⟩
  rintro (y | (y | y)) z
  · refine (hl _ z).trans ?_
    rfl
  · refine (hr _ z).trans ?_
    refine (shrink_inCollar 2 l p y z).1.trans ?_
    norm_num [rightCentres, rightRates, nestHole, Equiv.sumAssoc]
  · refine (hr _ z).trans ?_
    refine (shrink_inCollar 2 l p y z).2.trans ?_
    norm_num [rightCentres, rightRates, nestHole, Equiv.sumAssoc, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

end Canon.RoundPants

end
