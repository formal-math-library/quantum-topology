/-
Discs and standard structures for the glueing of two spheres with three points.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.GluedSphere
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Glueing
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Pieces
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Gluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMoves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscLift

/-!
# The glued standard structure of the separating glueing

The discs of the two spheres are chosen in the coordinates of the glueing.  After one step of the
rotation the points of the glued sphere are in their order, and its two halves are the closed
hemispheres on the two sides of the circle of the standard points.

## Main results

* `FarTopology.ConformalBlocks.Separation.exists_twoSpheres_data`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open Set Filter Function
open BordismB.ParametrizedSurface (StandardSphere Union Gluing)
open Surface.CircleDomain (planeEquiv)
open FarTopology.ConformalBlocks.StandardSpheres (Sphere2 E3 height)
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

open FarTopology.ConformalBlocks.Skein

/-- The halves of a standard sphere are closed, cover it, and each is the closure of what is
outside the other. -/
theorem halves_standardSphere {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) :
    IsClosed P.lower ∧ IsClosed P.upper ∧ P.lower ∪ P.upper = univ ∧
      P.lower ⊆ closure P.upperᶜ ∧ P.upper ⊆ closure P.lowerᶜ := by
  have hA : ∀ s : Set ℂ, insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' s) =
      ((fun z : ℂ => (z : OnePoint ℂ)) '' sᶜ)ᶜ := fun s => by
    ext ξ
    induction ξ using OnePoint.rec <;> simp
  have hl : P.lower = (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | 0 < z.im}))ᶜ := by
    rw [← image_compl_eq P.model.bijective, StandardSphere.lower, hA,
      show {z : ℂ | z.im ≤ 0}ᶜ = {z | 0 < z.im} by ext; simp]
  have hu : P.upper = (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | z.im < 0}))ᶜ := by
    rw [← image_compl_eq P.model.bijective, StandardSphere.upper, hA,
      show {z : ℂ | 0 ≤ z.im}ᶜ = {z | z.im < 0} by ext; simp]
  have hclosed : ∀ s : Set ℂ, IsOpen s →
      IsClosed (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' s))ᶜ := fun s hs =>
    (P.model.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hs)).isClosed_compl
  have hdense : ∀ s : Set ℂ, (∀ r : ℝ, 0 < r → ∃ z ∈ s, r ≤ ‖z‖) →
      P.model '' insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' closure s) ⊆
        closure (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' s)) := fun s hfar => by
    refine (image_mono ?_).trans (image_closure_subset_closure_image P.model.continuous)
    rintro ξ (rfl | hξ)
    · choose g hg hgn using fun n : ℕ => hfar ((n : ℝ) + 1) (by positivity)
      refine mem_closure_of_tendsto (f := fun n => ((g n : ℂ) : OnePoint ℂ)) (b := atTop) ?_
        (Eventually.of_forall fun n => mem_image_of_mem _ (hg n))
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono hgn
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact image_closure_subset_closure_image OnePoint.continuous_coe hξ
  refine ⟨hl ▸ hclosed _ (isOpen_lt continuous_const Complex.continuous_im),
    hu ▸ hclosed _ (isOpen_lt Complex.continuous_im continuous_const), ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rw [hl, hu, mem_union, mem_compl_iff, mem_compl_iff, ← not_and_or]
    rintro ⟨⟨_, ⟨z, hz, rfl⟩, e⟩, ⟨_, ⟨z', hz', rfl⟩, e'⟩⟩
    obtain rfl := OnePoint.coe_injective (P.model.injective (e.trans e'.symm))
    exact lt_asymm (show 0 < z.im from hz) (show z.im < 0 from hz')
  · conv_rhs => rw [hu, compl_compl]
    rw [StandardSphere.lower, ← Complex.closure_setOfPred_im_lt]
    exact hdense _ fun r hr =>
      ⟨-(r : ℂ) * Complex.I, by simpa using hr, by simp [abs_of_pos hr]⟩
  · conv_rhs => rw [hl, compl_compl]
    rw [StandardSphere.upper, ← Complex.closure_setOfPred_lt_im]
    exact hdense _ fun r hr =>
      ⟨(r : ℂ) * Complex.I, by simpa using hr, by simp [abs_of_pos hr]⟩

/-- The two spheres with three points as the parts of their union, the second first. -/
def partEquiv : twoSpheres.points ≃ (standardSphere 3).points ⊕ (standardSphere 3).points where
  toFun x := match x with
    | ⟨.inl y, h⟩ => .inr ⟨y, Finset.inl_mem_disjSum.1 h⟩
    | ⟨.inr y, h⟩ => .inl ⟨y, Finset.inr_mem_disjSum.1 h⟩
  invFun := Sum.elim (sumInr (standardSphere 3) (standardSphere 3))
    (sumInl (standardSphere 3) (standardSphere 3))
  left_inv := by rintro ⟨y | y, h⟩ <;> rfl
  right_inv := by rintro (⟨y, h⟩ | ⟨y, h⟩) <;> rfl

/-- The side of a point of the two spheres. -/
def side (x : twoSpheres.surface.carrier) : ℝ :=
  Sum.elim (fun y : Sphere2 => (y : E3) 0) (fun y : Sphere2 => (y : E3) 0) x

/-- The rotation keeps the sides. -/
theorem rigidStep_first (y : (standardSphere 4).surface.carrier) :
    ((rigidStep 4).1 y).1 0 = y.1 0 := by
  show (Surface.rotAxis (2 * Real.pi / (4 : ℕ)) y.1) 0 = _
  rw [Surface.rotAxis_apply]
  simp

/-- An axial map keeps the sign of the first coordinate. -/
theorem IsAxialAt.sign_first {f : Sphere2 → Sphere2} {x : Sphere2} (h : IsAxialAt f x) :
    SignType.sign ((f x : E3) 0) = SignType.sign ((x : E3) 0) := by
  obtain ⟨-, m, -, hm, hf⟩ := h
  rw [hf, sign_mul, sign_pos hm, one_mul]

/-- Off the seam the collapse keeps the sides. -/
theorem sign_side_collapseMap {y : (standardSphere 4).surface.carrier}
    (hy : y ∉ range glueing.seam) :
    SignType.sign (side (glueing.collapse y)) = SignType.sign (y.1 0) := by
  change SignType.sign (side (collapseMap y)) = _
  change y ∉ range seamMap at hy
  rw [range_seamMap] at hy
  rcases lt_or_gt_of_ne (show height (eighth y) ≠ 0 from hy) with h | h
  · rw [collapseMap_of_nonpos h.le]
    exact (isAxialAt_lowerMap h).sign_first
  · rw [collapseMap_of_pos h]
    exact (isAxialAt_upperMap h).sign_first

/-- The coordinates of a point of the plane. -/
theorem planeEquiv_coords (u : ℂ) : planeEquiv u 0 = u.re ∧ planeEquiv u 1 = u.im :=
  ⟨Surface.CircleDomain.planeEquiv_zero u, by
    simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]⟩

/-- A chart followed by a turn, in the plane of the complex numbers, is a germ of a disc. -/
theorem germ_turn_chart {chart : EuclideanSpace ℝ (Fin 2) → Sphere2}
    (hc : ContMDiff (𝓡 2) (𝓡 2) ∞ chart)
    (hor : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2) chart 0)
    (hsign : ∀ w, SignType.sign ((chart w : E3) 0) = SignType.sign (w 0)) (θ t : ℝ)
    (frame : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hframe : ∀ v, frame v = mfderiv (𝓡 2) (𝓡 2) (turn θ t ∘ chart) 0 v) :
    let P : ℂ → Sphere2 := fun u => turn θ t (chart (planeEquiv u))
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P 0 ∧
      planeOrientation.PreservesAt (Manifold.sphereOrientation 2) P 0 ∧
      (∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v : EuclideanSpace ℝ (Fin 2)) =
        frame (planeEquiv v)) ∧
      (∀ u, SignType.sign ((P u : E3) 0) = SignType.sign u.re) := by
  intro P
  have hpl : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeEquiv := planeEquiv.contDiff.contMDiff
  have hg : ContMDiff (𝓡 2) (𝓡 2) ∞ (turn θ t ∘ chart) := (turn θ t).contMDiff.comp hc
  have hd : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v : EuclideanSpace ℝ (Fin 2)) =
      frame (planeEquiv v) := fun v => by
    refine (mfderiv_comp_apply_of_eq (0 : ℂ) (g := turn θ t ∘ chart) (f := planeEquiv)
      (hg.mdifferentiableAt (by simp)) (hpl.mdifferentiableAt (by simp)) (map_zero planeEquiv)
      v).trans ?_
    refine (congrArg _ ?_).trans (hframe _).symm
    rw [mfderiv_eq_fderiv, planeEquiv.fderiv]
    rfl
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (hg.comp hpl) y) ?_,
    ?_, hd, fun u => ?_⟩
  · show Bijective fun v : ℂ => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 v : EuclideanSpace ℝ (Fin 2))
    simp only [hd]
    exact frame.bijective.comp planeEquiv.bijective
  · have h0 : planeOrientation.PreservesAt (Manifold.Orientation.euclidean 2) planeEquiv 0 :=
      BordismB.preserves_complexToEuclidean 0
    have h1 : planeOrientation.PreservesAt (Manifold.sphereOrientation 2)
        (chart ∘ planeEquiv) 0 :=
      ((map_zero planeEquiv).symm ▸ hor :).comp h0 (hc.mdifferentiableAt (by simp))
        (hpl.mdifferentiableAt (by simp))
    exact (preserves_turn θ t _).comp h1 ((turn θ t).mdifferentiable (by simp) _)
      ((hc.comp hpl).mdifferentiableAt (by simp))
  · rw [← (planeEquiv_coords u).1, ← hsign]
    exact (isAxialAt_turn θ t _).sign_first

/-- The chart at the north pole keeps the sides. -/
theorem sign_northChart (w : EuclideanSpace ℝ (Fin 2)) :
    SignType.sign ((northChart w : E3) 0) = SignType.sign (w 0) := by
  show SignType.sign (4 * w 0 / (w 0 ^ 2 + w 1 ^ 2 + 4)) = _
  rw [mul_div_right_comm, sign_mul, sign_pos (by positivity), one_mul]

/-- The chart at the south pole keeps the sides. -/
theorem sign_southChart (w : EuclideanSpace ℝ (Fin 2)) :
    SignType.sign ((southChart w : E3) 0) = SignType.sign (w 0) := by
  show SignType.sign (4 * w 0 / (w 0 ^ 2 + (-w 1) ^ 2 + 4)) = _
  rw [mul_div_right_comm, sign_mul, sign_pos (by positivity), one_mul]

/-- Discs of the two spheres together. -/
def pairDiscs (D₁ D₂ : DiscFamily (standardSphere 3)) (x : twoSpheres.points) :
    ℂ → twoSpheres.surface.carrier :=
  match partEquiv x with
  | .inl y => Sum.inr ∘ D₂.disc y
  | .inr y => Sum.inl ∘ D₁.disc y

/-- They are discs. -/
theorem isMarkedDisc_pairDiscs (D₁ D₂ : DiscFamily (standardSphere 3)) (x : twoSpheres.points) :
    IsMarkedDisc twoSpheres x (pairDiscs D₁ D₂ x) := by
  obtain ⟨i, rfl⟩ := partEquiv.symm.surjective x
  simp only [pairDiscs, Equiv.apply_symm_apply]
  rcases i with y | y
  · obtain ⟨h0, hl, hinj, hor, ⟨hne, hray⟩, hpts⟩ := D₂.isMarkedDisc y
    have hd : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Sum.inr ∘ D₂.disc y : ℂ → twoSpheres.surface.carrier) 0
        (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D₂.disc y) 0 (1 : ℂ) :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℂ))
        (Manifold.mfderiv_inr_comp (M := Sphere2) (D₂.disc y) 0)
    refine ⟨congrArg Sum.inr h0, fun z => isLocalDiffeomorphAt_inr_comp_iff.2 (hl z),
      Sum.inr_injective.comp hinj,
      (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ (D₂.disc y) 0).2 hor, ?_, ?_⟩
    · refine ⟨by rwa [hd], Eq.trans ?_ hray⟩
      congr 1
    · rintro ⟨_, hy⟩ ⟨z, rfl⟩
      exact congrArg (sumInr (standardSphere 3) (standardSphere 3))
        (hpts ⟨D₂.disc y z, Finset.inr_mem_disjSum.1 hy⟩ ⟨z, rfl⟩)
  · obtain ⟨h0, hl, hinj, hor, ⟨hne, hray⟩, hpts⟩ := D₁.isMarkedDisc y
    have hd : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Sum.inl ∘ D₁.disc y : ℂ → twoSpheres.surface.carrier) 0
        (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D₁.disc y) 0 (1 : ℂ) :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℂ))
        (Manifold.mfderiv_inl_comp (M' := Sphere2) (D₁.disc y) 0)
    refine ⟨congrArg Sum.inl h0, fun z => isLocalDiffeomorphAt_inl_comp_iff.2 (hl z),
      Sum.inl_injective.comp hinj,
      (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ (D₁.disc y) 0).2 hor, ?_, ?_⟩
    · refine ⟨by rwa [hd], Eq.trans ?_ hray⟩
      congr 1
    · rintro ⟨_, hy⟩ ⟨z, rfl⟩
      exact congrArg (sumInl (standardSphere 3) (standardSphere 3))
        (hpts ⟨D₁.disc y z, Finset.inl_mem_disjSum.1 hy⟩ ⟨z, rfl⟩)

/-- Every class of degree one of two spheres lies in each sum of Lagrangian subspaces. -/
theorem mem_sumLagrangian_spheres
    (L L' : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1))
    (x : singularCohomologyB ℝ
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier ℝ 1) :
    x ∈ sumLagrangian L L' := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h : ∀ (M : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1))
      (v : singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1), v ∈ M :=
    fun M v => by rw [Subsingleton.elim v 0]; exact zero_mem _
  exact ⟨h L _, h L' _⟩

/-- The Lagrangian subspace of two spheres is carried to that of the exchanged ones. -/
theorem lagrangian_sumComm
    (L L' : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1))
    (e : C(twoSpheres.surface.carrier,
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier))
    (e' : C(((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier,
      twoSpheres.surface.carrier)) (he : ∀ x, e' (e x) = x) :
    Submodule.span ℝ (intClassMap twoSpheres.surface.carrier 1 '' twoSpheres.lagrangian) =
      (sumLagrangian L L').map (singularCohomologyB.map ℝ ℝ 1 e) := by
  refine SetLike.ext fun x => iff_of_true ?_
    (Submodule.mem_map.2 ⟨singularCohomologyB.map ℝ ℝ 1 e' x,
      mem_sumLagrangian_spheres L L' _, ?_⟩)
  · rw [span_intClassMap_union]
    exact mem_sumLagrangian_spheres _ _ x
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show e'.comp e = ContinuousMap.id _ from ContinuousMap.ext he, singularCohomologyB.map_id]
    rfl

/-- **Discs and standard structures of the separating glueing after one step of the rotation**:
the two spheres with their structures make the glued sphere a standard one, with its points in
their order and the closed hemispheres as halves. -/
theorem exists_twoSpheres_data :
    ∃ (G : twoSpheres.Glueing glueFirst glueSecond glueMap (standardSphere 4))
      (D : DiscFamily twoSpheres) (D' : DiscFamily (standardSphere 4))
      (hD : IsGlueingFamily G D D') (S S' : ParametrizedSurface) (P : StandardSphere S (2 + 1))
      (P' : StandardSphere S' (2 + 1)) (U : Union S S' D.parametrized)
      (Q : StandardSphere D'.parametrized (2 + 2)),
      (∀ y, G.collapse ((rigidStep 4).1 y) = glueing.collapse y) ∧
      U.indexEquiv glueFirst = .inr (P'.order 0) ∧
      U.indexEquiv glueSecond = .inl (P.order (Fin.last 2)) ∧
      hD.gluing.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩
        D.parametrized.body) ⊆ Q.lower ∧
      hD.gluing.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩
        D.parametrized.body) ⊆ Q.upper ∧
      (∀ k, U.indexEquiv (hD.gluing.keep (Q.order (Fin.castAdd 2 k))) =
        .inl (P.order k.castSucc)) ∧
      (∀ k, U.indexEquiv (hD.gluing.keep (Q.order (Fin.natAdd 2 k))) =
        .inr (P'.order k.succ)) ∧
      (∀ k, Q.order k = standardNumbering 4 k.rev) ∧
      Q.lower = {x | 0 ≤ x.1 0} ∧ Q.upper = {x | x.1 0 ≤ 0} := by
  have : Subsingleton (singularCohomologyB ℤ (standardSphere 4).surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  obtain ⟨G, hG⟩ :=
    StandardSpheres.exists_glueing_of_markedDiffeo glueing (rigidStep 4)
  obtain ⟨hf1, hf3, hf4, hf5⟩ := germ_turn_chart contMDiff_northChart
    preservesAt_northChart_zero sign_northChart _ _ frameFirst frameFirst_apply
  obtain ⟨hs1, hs3, hs4, hs5⟩ := germ_turn_chart contMDiff_southChart
    preservesAt_southChart_zero sign_southChart _ _ frameSecond frameSecond_apply
  have hf2 : lowerTurn (northChart (planeEquiv (0 : ℂ))) = point 3 2 := by
    rw [map_zero, northChart_zero, lowerTurn_north]
  have hs2 : upperTurn (southChart (planeEquiv (0 : ℂ))) = point 3 0 := by
    rw [map_zero, southChart_zero, upperTurn_south]
  have hplane1 : (planeEquiv (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = MarkedSurface.polar 1 0 := by
    ext i
    fin_cases i <;> simp [MarkedSurface.polar, (planeEquiv_coords 1).1, (planeEquiv_coords 1).2]
  obtain ⟨a, ha, hfv⟩ := exists_mfderiv_lowerTurn_northChart
  obtain ⟨b, hb, hsv⟩ := exists_mfderiv_upperTurn_southChart
  obtain ⟨D₁, Q₁, hQ₁, hl₁, hu₁, hd₁, hside₁, hgerm₁⟩ :=
    exists_standardStructure_eventuallyEq (n := 3) 0 hf1 hf2 hf3
      ⟨a, ha, ((hf4 1).trans (congrArg frameFirst hplane1)).trans
        ((frameFirst_apply _).trans hfv)⟩ (Eventually.of_forall hf5)
  obtain ⟨D₂, Q₂, hQ₂, hl₂, hu₂, hd₂, hside₂, hgerm₂⟩ :=
    exists_standardStructure_eventuallyEq (n := 3) 2 hs1 hs2 hs3
      ⟨b, hb, ((hs4 1).trans (congrArg frameSecond hplane1)).trans
        ((frameSecond_apply _).trans hsv)⟩ (Eventually.of_forall hs5)
  have hmark : ∀ x, IsMarkedDisc twoSpheres x (pairDiscs D₁ D₂ x) := fun x =>
    isMarkedDisc_pairDiscs D₁ D₂ x
  have hapart : Pairwise fun x y =>
      Disjoint (range (pairDiscs D₁ D₂ x)) (range (pairDiscs D₁ D₂ y)) := fun x y hxy => by
    obtain ⟨i, rfl⟩ := partEquiv.symm.surjective x
    obtain ⟨j, rfl⟩ := partEquiv.symm.surjective y
    have hij : i ≠ j := fun h => hxy (congrArg _ h)
    simp only [pairDiscs, Equiv.apply_symm_apply]
    rw [Set.disjoint_left]
    rcases i with i | i <;> rcases j with j | j <;> rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    · exact Set.disjoint_left.1 (hd₂ fun h => hij (congrArg Sum.inl h)) ⟨u, rfl⟩
        ⟨v, Sum.inr_injective hv⟩
    · exact Sum.inl_ne_inr hv
    · exact Sum.inr_ne_inl hv
    · exact Set.disjoint_left.1 (hd₁ fun h => hij (congrArg Sum.inr h)) ⟨u, rfl⟩
        ⟨v, Sum.inl_injective hv⟩
  let D : DiscFamily twoSpheres := ⟨pairDiscs D₁ D₂, hmark, fun x y h =>
    (hapart h).mono (image_subset_range _ _) (image_subset_range _ _)⟩
  have hdiscs : IsGlueingDiscs glueMap (D.disc glueFirst) (D.disc glueSecond) := by
    refine ⟨hmark _, hmark _, hapart glueing.isGlueingMap.1, fun z hz hz' => ?_⟩
    have e₁ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc glueFirst) 0 z : EuclideanSpace ℝ (Fin 2)) =
        frameFirst (planeEquiv z) :=
      (DFunLike.congr_fun (mfderiv_inl_comp (M' := Sphere2) (D₁.disc _) 0) z).trans
        ((DFunLike.congr_fun hgerm₁.mfderiv_eq z).trans (hf4 z))
    have e₂ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc glueSecond) 0 (starRingEnd ℂ z) :
        EuclideanSpace ℝ (Fin 2)) = frameSecond (planeReflection (planeEquiv z)) := by
      refine (DFunLike.congr_fun (mfderiv_inr_comp (M := Sphere2) (D₂.disc _) 0) _).trans
        ((DFunLike.congr_fun hgerm₂.mfderiv_eq _).trans ((hs4 _).trans (congrArg frameSecond ?_)))
      rw [planeReflection_apply]
      ext i
      fin_cases i <;> simp [(planeEquiv_coords _).1, (planeEquiv_coords _).2]
    refine (Module.Ray.map_apply _ _ _).trans ((ray_eq_iff _ _).2 ?_)
    rw [e₂]
    show SameRay ℝ (glueEquiv _) _
    rw [e₁]
    simp only [glueEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact SameRay.refl _
  obtain ⟨D', hlift⟩ := exists_liftFamily G D
  have hD : IsGlueingFamily G D D' :=
    ⟨hdiscs, fun x h₁ h₂ => Set.disjoint_union_right.2
      ⟨(hapart h₁).mono (image_subset_range _ _) (image_subset_range _ _),
        (hapart h₂).mono (image_subset_range _ _) (image_subset_range _ _)⟩, hlift⟩
  let U : Union D₂.parametrized D₁.parametrized D.parametrized :=
    { homeo := Homeomorph.sumComm Sphere2 Sphere2
      preserves := (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves
        (ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
          (ClosedOrientedManifold.sphere 2))).1 (ClosedOrientedManifold.preserves_sumComm _ _)
      indexEquiv := partEquiv
      disc_inl := fun i z _ => by
        show Sum.swap (pairDiscs D₁ D₂ (partEquiv.symm (.inl i)) _) = _
        simp only [pairDiscs, Equiv.apply_symm_apply]
        rfl
      disc_inr := fun i z _ => by
        show Sum.swap (pairDiscs D₁ D₂ (partEquiv.symm (.inr i)) _) = _
        simp only [pairDiscs, Equiv.apply_symm_apply]
        rfl
      lagrangian_eq := lagrangian_sumComm _ _ _
        ⟨Sum.swap, (Homeomorph.sumComm Sphere2 Sphere2).continuous⟩
        (Homeomorph.sumComm Sphere2 Sphere2).symm_apply_apply }
  have hfa : U.indexEquiv glueFirst = .inr (Q₁.order 0) := by rw [hQ₁]; rfl
  have hfb : U.indexEquiv glueSecond = .inl (Q₂.order (Fin.last 2)) := by rw [hQ₂]; rfl
  obtain ⟨Gp, hGp⟩ : ∃ Gp : Gluing D.parametrized (U.indexEquiv.symm (.inr (Q₁.order 0)))
      (U.indexEquiv.symm (.inl (Q₂.order (Fin.last 2)))) D'.parametrized,
      Gp.toFun = hD.gluing.toFun ∧ Gp.keep = hD.gluing.keep := by
    have key : ∀ a b, a = glueFirst → b = glueSecond →
        ∃ Gp : Gluing D.parametrized a b D'.parametrized,
          Gp.toFun = hD.gluing.toFun ∧ Gp.keep = hD.gluing.keep := by
      rintro a b rfl rfl
      exact ⟨hD.gluing, rfl, rfl⟩
    exact key _ _ ((Equiv.symm_apply_eq _).2 hfa.symm) ((Equiv.symm_apply_eq _).2 hfb.symm)
  obtain ⟨Q, hlow, hupp, hleft, hright⟩ := exists_standardSphere_of_gluing Q₂ Q₁ U Gp
  rw [hGp.1] at hlow hupp
  rw [hGp.2] at hleft hright
  refine ⟨G, D, D', hD, _, _, Q₂, Q₁, U, Q, hG, hfa, hfb, hlow, hupp, hleft, hright, ?_⟩
  have hGc : ∀ y, G.collapse y = glueing.collapse ((rigidStep 4).1.symm y) := fun y => by
    rw [← hG, (rigidStep 4).1.apply_symm_apply]
  -- the order
  have hord : ∀ k, Q.order k = standardNumbering 4 k.rev := by
    obtain ⟨h0, h1, h2, h3⟩ := collapseMap_standardPoint
    have hkeep : ∀ (j : Fin 4) (i : (standardSphere 3).points ⊕ (standardSphere 3).points),
        glueing.collapse (standardPoint 4 j) = (partEquiv.symm i : twoSpheres.surface.carrier) →
        U.indexEquiv (hD.gluing.keep (standardNumbering 4 (j + 1))) = i := fun j i h => by
      refine (congrArg partEquiv (Subtype.ext ?_)).trans (partEquiv.apply_symm_apply i)
      show G.collapse (standardPoint 4 (j + 1)) = _
      exact ((congrArg G.collapse (rigidStep_apply 4 j).symm).trans (hG _)).trans h
    have hinj : ∀ {y z}, U.indexEquiv (hD.gluing.keep y) = U.indexEquiv (hD.gluing.keep z) →
        y = z := fun h => hD.gluing.injective_keep (U.indexEquiv.injective h)
    intro k
    fin_cases k
    · exact hinj ((hleft 0).trans ((congrArg Sum.inl (hQ₂ _)).trans
        (hkeep 2 (.inl (standardNumbering 3 2)) h2).symm))
    · exact hinj ((hleft 1).trans ((congrArg Sum.inl (hQ₂ _)).trans
        (hkeep 1 (.inl (standardNumbering 3 1)) h1).symm))
    · exact hinj ((hright 0).trans ((congrArg Sum.inr (hQ₁ _)).trans
        (hkeep 0 (.inr (standardNumbering 3 1)) h0).symm))
    · exact hinj ((hright 1).trans ((congrArg Sum.inr (hQ₁ _)).trans
        (hkeep 3 (.inr (standardNumbering 3 0)) h3).symm))
  -- the sides under the collapse and the gluing
  have hcol : ∀ y : (standardSphere 4).surface.carrier, y ∉ range G.seam →
      SignType.sign (side (G.collapse y)) = SignType.sign (y.1 0) := fun y hy => by
    have hy' : (rigidStep 4).1.symm y ∉ range glueing.seam := fun h =>
      hy ((G.mem_range_seam_iff y).2 ((hGc y).trans ((glueing.mem_range_seam_iff _).1 h)))
    rw [hGc]
    refine (sign_side_collapseMap hy').trans ?_
    rw [← rigidStep_first, (rigidStep 4).1.apply_symm_apply]
  have hdisc : ∀ x u, SignType.sign (side (D.disc x u)) = SignType.sign u.re := fun x u => by
    obtain ⟨i, rfl⟩ := partEquiv.symm.surjective x
    show SignType.sign (side (pairDiscs D₁ D₂ (partEquiv.symm i) u)) = _
    simp only [pairDiscs, Equiv.apply_symm_apply]
    rcases i with i | i
    exacts [hside₂ i u, hside₁ i u]
  set T := G.gluingMap (D.disc glueFirst) (D.disc glueSecond) with hT
  have hoff : ∀ x, x ∉ D.disc glueFirst '' Metric.closedBall 0 1 ∪
      D.disc glueSecond '' Metric.closedBall 0 1 →
      SignType.sign ((T x).1 0) = SignType.sign (side x) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := Glueing.gluingMap_spec (G := G) hD.discs hx
    rw [← hcol _ h₁, h₂]
    have hpos : ∀ w : ℂ, w ∉ Metric.closedBall (0 : ℂ) 1 → 0 < shrinkFactor w := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      refine lt_max_of_lt_right (lt_min one_pos ?_)
      rw [max_eq_left hw.le, sub_pos, div_lt_iff₀ (one_pos.trans hw)]
      linarith
    rcases shrinkMap_cases (hD.discs.1.2.2.1) (hD.discs.2.1.2.2.1) hD.discs.2.2.1 x with
      ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨-, -, e⟩
    · rw [e, hdisc, hdisc, Complex.smul_re, smul_eq_mul, sign_mul,
        sign_pos (hpos w fun h => hx (Or.inl ⟨w, h, rfl⟩)), one_mul]
    · rw [e, hdisc, hdisc, Complex.smul_re, smul_eq_mul, sign_mul,
        sign_pos (hpos w fun h => hx (Or.inr ⟨w, h, rfl⟩)), one_mul]
    · rw [e]
  have hbody : ∀ x ∈ D.parametrized.body,
      (side x < 0 → (T x).1 0 ≤ 0) ∧ (0 < side x → 0 ≤ (T x).1 0) := by
    intro x hx
    by_cases hc : x ∈ D.disc glueFirst '' Metric.closedBall 0 1 ∪
        D.disc glueSecond '' Metric.closedBall 0 1
    swap
    · have h := hoff x hc
      exact ⟨fun hn => sign_nonpos_iff.1 (by rw [h, sign_neg hn]; decide),
        fun hp => sign_nonneg_iff.1 (by rw [h, sign_pos hp]; decide)⟩
    -- a point of one of the two circles is the limit from outside along its radius
    have key : ∀ g ∈ ({glueFirst, glueSecond} : Set twoSpheres.points), ∀ w : ℂ, ‖w‖ = 1 →
        D.disc g w ∈ D.parametrized.body →
        (w.re < 0 → (T (D.disc g w)).1 0 ≤ 0) ∧ (0 < w.re → 0 ≤ (T (D.disc g w)).1 0) := by
      intro g hg w hw hwb
      let γ : ℝ → twoSpheres.surface.carrier := fun t => D.disc g (t • w)
      have hnorm : ∀ t : ℝ, 1 < t → ‖t • w‖ = t := fun t ht => by
        rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (zero_le_one.trans ht.le)]
      have hoffd : ∀ t ∈ Ioo (1 : ℝ) 2, ∀ h, γ t ∉ D.disc h '' Metric.closedBall 0 1 := by
        rintro t ⟨ht, ht'⟩ h ⟨v, hv, e⟩
        by_cases hh : h = g
        · subst hh
          rw [(D.isMarkedDisc h).2.2.1 e, Metric.mem_closedBall, dist_zero_right, hnorm t ht] at hv
          exact absurd hv ht.not_ge
        · exact Set.disjoint_left.1 (hapart hh) ⟨v, e⟩ ⟨t • w, rfl⟩
      have hIoo : Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT one_lt_two
      have hγb : ∀ᶠ t in 𝓝[>] (1 : ℝ), γ t ∈ D.parametrized.body := by
        filter_upwards [hIoo] with t ht
        exact D.mem_body_iff.2 fun h hm =>
          hoffd t ht h (image_mono Metric.ball_subset_closedBall hm)
      have hγ : Tendsto γ (𝓝[>] 1) (𝓝[D.parametrized.body] D.disc g w) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hγb⟩
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        exact ((D.isMarkedDisc g).continuous.comp
          (continuous_id.smul continuous_const)).tendsto' 1 _ (by simp)
      have hlim : Tendsto (fun t => (T (γ t)).1 0) (𝓝[>] 1) (𝓝 ((T (D.disc g w)).1 0)) :=
        ((continuous_coordinate 0).tendsto _).comp
          ((hD.gluing.continuousOn_toFun _ hwb).tendsto.comp hγ)
      have hs : ∀ᶠ t in 𝓝[>] (1 : ℝ),
          SignType.sign ((T (γ t)).1 0) = SignType.sign w.re := by
        filter_upwards [hIoo] with t ht
        rw [hoff _ fun h => h.elim (hoffd t ht _) (hoffd t ht _), hdisc, Complex.smul_re,
          smul_eq_mul, sign_mul, sign_pos (one_pos.trans ht.1), one_mul]
      exact ⟨fun hn => le_of_tendsto hlim (hs.mono fun t e =>
          sign_nonpos_iff.1 (by rw [e, sign_neg hn]; decide)),
        fun hp => ge_of_tendsto hlim (hs.mono fun t e =>
          sign_nonneg_iff.1 (by rw [e, sign_pos hp]; decide))⟩
    have hcirc : ∀ g : twoSpheres.points, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        D.disc g w ∈ D.parametrized.body → ‖w‖ = 1 := fun g w hw hb =>
      le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h =>
        D.mem_body_iff.1 hb g ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
    rcases hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    all_goals
      have hk := key _ (by simp) w (hcirc _ w hw hx) hx
      exact ⟨fun h => hk.1 (sign_eq_neg_one_iff.1 ((hdisc _ w).symm.trans (sign_neg h))),
        fun h => hk.2 (sign_eq_one_iff.1 ((hdisc _ w).symm.trans (sign_pos h)))⟩
  -- the halves
  obtain ⟨hc₁, hc₂, hcov, hdl, hdu⟩ := halves_standardSphere Q
  -- a point in a cap of a kept circle is on the side of its parameter
  have hcap : ∀ y ∉ D'.parametrized.body, ∃ (k : Fin (2 + 2)) (w : ℂ),
      y = Q.model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ) ∧
        SignType.sign (y.1 0) = SignType.sign (-w.im) := by
    intro y hy
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hy :
      y ∈ ⋃ j, D'.parametrized.disc j '' Metric.ball 0 1)
    obtain ⟨k, rfl⟩ := Q.order.surjective j
    refine ⟨k, w, Q.disc_eq k w (Metric.ball_subset_closedBall hw), ?_⟩
    show SignType.sign ((D'.disc (Q.order k) (Complex.I * w)).1 0) = _
    obtain ⟨e, hns⟩ := hD.lift (Q.order k) (Complex.I * w)
    rw [← hcol _ hns, e, hdisc]
    simp
  have himage : ∀ y ∈ D'.parametrized.body, ∃ x ∈ D.parametrized.body, T x = y :=
    fun y hy => hD.image_body.ge hy
  have hmem : ∀ x : twoSpheres.surface.carrier,
      (0 ≤ side x → Sum.swap x ∈ Sum.inl '' Q₂.lower ∪ Sum.inr '' Q₁.lower) ∧
      (side x ≤ 0 → Sum.swap x ∈ Sum.inl '' Q₂.upper ∪ Sum.inr '' Q₁.upper) := by
    rintro (u | u) <;> refine ⟨fun h => ?_, fun h => ?_⟩
    exacts [Or.inr ⟨u, hl₁.symm ▸ h, rfl⟩, Or.inr ⟨u, hu₁.symm ▸ h, rfl⟩,
      Or.inl ⟨u, hl₂.symm ▸ h, rfl⟩, Or.inl ⟨u, hu₂.symm ▸ h, rfl⟩]
  have hpos : ∀ y : (standardSphere 4).surface.carrier, 0 < y.1 0 → y ∈ Q.lower := by
    intro y hy
    by_cases hyb : y ∈ D'.parametrized.body
    · obtain ⟨x, hx, rfl⟩ := himage y hyb
      have hxs : 0 ≤ side x := le_of_not_gt fun h => ((hbody x hx).1 h).not_gt hy
      exact hlow ⟨x, ⟨(hmem x).1 hxs, hx⟩, rfl⟩
    · obtain ⟨k, w, rfl, e⟩ := hcap y hyb
      refine mem_image_of_mem _ (Or.inr ⟨_, ?_, rfl⟩)
      rw [sign_pos hy, eq_comm, sign_eq_one_iff] at e
      show (2 * ((k : ℕ) : ℂ) + w / 2).im ≤ 0
      simp
      linarith
  have hneg : ∀ y : (standardSphere 4).surface.carrier, y.1 0 < 0 → y ∈ Q.upper := by
    intro y hy
    by_cases hyb : y ∈ D'.parametrized.body
    · obtain ⟨x, hx, rfl⟩ := himage y hyb
      have hxs : side x ≤ 0 := le_of_not_gt fun h => ((hbody x hx).2 h).not_gt hy
      exact hupp ⟨x, ⟨(hmem x).2 hxs, hx⟩, rfl⟩
    · obtain ⟨k, w, rfl, e⟩ := hcap y hyb
      refine mem_image_of_mem _ (Or.inr ⟨_, ?_, rfl⟩)
      rw [sign_neg hy, eq_comm, sign_eq_neg_one_iff] at e
      show 0 ≤ (2 * ((k : ℕ) : ℂ) + w / 2).im
      simp
      linarith
  obtain ⟨F₀, P₀, -, hP₀s, hP₀i, -⟩ := exists_standardStructure 4
  obtain ⟨h₀l, h₀u⟩ := lower_upper_eq_of_sign P₀ hP₀s hP₀i
  obtain ⟨-, -, -, h₀dl, h₀du⟩ := halves_standardSphere P₀
  rw [h₀l, h₀u] at h₀dl h₀du
  refine ⟨hord, subset_antisymm (fun y hy => ?_)
    (h₀dl.trans (closure_minimal (fun y hy => hpos y (not_le.1 hy)) hc₁)),
    subset_antisymm (fun y hy => ?_)
      (h₀du.trans (closure_minimal (fun y hy => hneg y (not_le.1 hy)) hc₂))⟩
  · by_contra h
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (hdl hy) {x | x.1 0 < 0}
      (isOpen_lt (continuous_coordinate 0) continuous_const) (not_le.1 h : y.1 0 < 0)
    exact hz' (hneg z hz)
  · by_contra h
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (hdu hy) {x | 0 < x.1 0}
      (isOpen_lt continuous_const (continuous_coordinate 0)) (not_le.1 h : 0 < y.1 0)
    exact hz' (hpos z hz)

end FarTopology.ConformalBlocks.Separation

end
