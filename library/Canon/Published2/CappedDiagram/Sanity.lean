import Canon.FloerAnalysis.Moves.Sanity
import Canon.Geometry.Manifold.FiberwiseOpenEmbedding.Sanity
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateSurface
import Canon.Lemmas.Links2.CappedAnnulus
import Canon.Lemmas.Links2.CappedDisc
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.Puncture
import Canon.Published2.CappedDiagram
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Models.ShellDiagram

/-!
# Tests of capped diagrams

A pointed diagram without small discs about its basepoints is capped off to this diagram, and the
size of the discs does not matter. The surface and the capped surface have the same genus, and a
basepoint for every boundary circle. So an annulus is capped off only to a sphere with two
basepoints. The diagram of the shell with two parallel circles is an example. Regions without
basepoint, and the number of circles, are kept.
-/

namespace Published2.CappedDiagramSanity

open Set Topology TopologicalSpace Metric FloerAnalysis CappedDisc HeegaardFloer.Conjugation
open scoped Manifold ContDiff

/-- **The source's diagrams.** A pointed diagram from which disjoint closed discs about the
basepoints, off the circles, are removed is capped off by these discs. -/
theorem isCapping_of_discs (P : PointedDiagram) (c : Fin P.k → ℂ → P.Surface)
    (hc : ∀ m, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c m)) (hw : ∀ m, c m 0 = P.w m)
    (hd : Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1))
    (V : Opens P.Surface) (hV : (V : Set P.Surface) = (⋃ m, c m '' closedBall 0 1)ᶜ)
    (α β : Fin P.d → Circle → V) (hα : ∀ i u, (α i u : P.Surface) = P.lower i u)
    (hβ : ∀ i u, (β i u : P.Surface) = P.upper i u) :
    IsCapping α β P.lower P.upper P.w ((↑) : V → P.Surface) where
  compactSpace := inferInstance
  connectedSpace := inferInstance
  isOpenEmbedding := V.isOpen.isOpenEmbedding_subtypeVal
  contMDiff := contMDiff_subtype_val
  isOrientationPreservingOn p _ := by
    rw [Manifold.FEmbSanity.mfderiv_subtype_val]
    change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact one_pos
  range_lower := congrArg range (funext fun i => congrArg range (funext (hα i)))
  range_upper := congrArg range (funext fun i => congrArg range (funext (hβ i)))
  exists_discs := ⟨c, fun m => ⟨hc m, hw m⟩, hd, by rw [Subtype.range_coe, hV, compl_compl]⟩

/-- Every pointed diagram can be cut along small discs about its basepoints. -/
theorem exists_isCapping (P : PointedDiagram) : ∃ (V : Opens P.Surface)
    (α β : Fin P.d → Circle → V), IsCapping α β P.lower P.upper P.w ((↑) : V → P.Surface) := by
  obtain ⟨V, α, β, c, hα, hβ, hc, hd, hV⟩ := exists_piece P
  exact ⟨V, α, β, isCapping_of_discs P c (fun m => (hc m).1) (fun m => (hc m).2) hd V hV α β hα hβ⟩

section Capping

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {n d k : ℕ}
  {α β : Fin n → Circle → S} {α' β' : Fin d → Circle → T} {w : Fin k → T} {e : S → T}

/-- The points of the circles of the capped surface are the images of the points of the circles. -/
theorem image_circleSet (h : IsCapping α β α' β' w e) :
    e '' Manifold3.circleSet α = Manifold3.circleSet α' ∧
      e '' Manifold3.circleSet β = Manifold3.circleSet β' := by
  constructor
  · simpa only [Manifold3.circleSet, image_iUnion, ← range_comp, sUnion_range,
      Function.comp_apply] using
      congrArg sUnion h.range_lower
  · simpa only [Manifold3.circleSet, image_iUnion, ← range_comp, sUnion_range,
      Function.comp_apply] using
      congrArg sUnion h.range_upper

/-- **Regions are kept.** A region of the capped surface that comes from a point of the surface and
holds no basepoint is the image of a region of the surface. -/
theorem image_region (h : IsCapping α β α' β' w e) {p : S}
    (hp : p ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β)
    (hw : ∀ m, w m ∉
      connectedComponentIn (Manifold3.circleSet α' ∪ Manifold3.circleSet β')ᶜ (e p)) :
    e '' connectedComponentIn (Manifold3.circleSet α ∪ Manifold3.circleSet β)ᶜ p =
      connectedComponentIn (Manifold3.circleSet α' ∪ Manifold3.circleSet β')ᶜ (e p) := by
  have hC : e '' (Manifold3.circleSet α ∪ Manifold3.circleSet β) =
      Manifold3.circleSet α' ∪ Manifold3.circleSet β' := by
    rw [image_union, (image_circleSet h).1, (image_circleSet h).2]
  rw [← hC] at hw ⊢
  set C := Manifold3.circleSet α ∪ Manifold3.circleSet β
  have hinj := h.isOpenEmbedding.injective
  have hp' : e p ∈ (e '' C)ᶜ := fun h => hp (hinj.mem_set_image.1 h)
  have hr : connectedComponentIn (e '' C)ᶜ (e p) ⊆ range e := fun q hq => by
    by_contra hq'
    obtain ⟨c, hc, -, hce⟩ := h.exists_discs
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hce.subset hq')
    refine hw m ?_
    rw [connectedComponentIn_eq hq]
    exact ((convex_closedBall 0 1).isPreconnected.image _
      (hc m).1.contMDiff.continuous.continuousOn).subset_connectedComponentIn hm
        (((subset_iUnion (fun m => c m '' closedBall 0 1) m).trans hce.superset).trans
          (compl_subset_compl.2 (image_subset_range _ _)))
        ⟨0, mem_closedBall_self zero_le_one, (hc m).2⟩
  refine subset_antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image e
      h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
        ⟨p, mem_connectedComponentIn hp, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩ h
    exact connectedComponentIn_subset _ _ hq (hinj.mem_set_image.1 h)
  · rw [← image_preimage_eq_of_subset hr]
    refine image_mono ((isPreconnected_connectedComponentIn.preimage_of_isOpenMap hinj
      h.isOpenEmbedding.isOpenMap hr).subset_connectedComponentIn (mem_connectedComponentIn hp') ?_)
    exact fun q hq hqC => connectedComponentIn_subset _ _ hq (mem_image_of_mem e hqC)

/-- **The mirror image.** The surface with the opposite orientation is not capped off by the same
embedding. -/
theorem not_isCapping_toConj [Nonempty S] (h : IsCapping α β α' β' w e) :
    ¬ IsCapping (fun i => toConj S ∘ α i) (fun i => toConj S ∘ β i) α' β' w
      (e ∘ (toConj S).symm) := fun h' => by
  obtain ⟨x⟩ := ‹Nonempty S›
  have h1 := det_mfderiv_comp (f := toConj S) (h'.contMDiff.mdifferentiable (by simp) _)
    (hasMFDerivAt_toConj x).mdifferentiableAt
  rw [(hasMFDerivAt_toConj x).mfderiv] at h1
  exact (h.isOrientationPreservingOn x trivial).not_ge (h1.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (h'.isOrientationPreservingOn _ trivial).le (Complex.det_conjAe.trans_le (by norm_num))))

/-- **The boundary.** The surface is the interior of the surface with boundary that is left of the
capped surface when small open discs about the basepoints are removed. -/
theorem range_eq_interior (h : IsCapping α β α' β' w e) : ∃ c : Fin k → ℂ → T,
    (∀ m, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c m) ∧ c m 0 = w m) ∧
      (Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1)) ∧
      range e = interior (⋃ m, c m '' ball 0 1)ᶜ := by
  obtain ⟨c, hc, hd, hr⟩ := h.exists_discs
  refine ⟨c, hc, hd, ?_⟩
  rw [interior_compl, closure_iUnion_of_finite, ← compl_compl (range e), hr]
  refine congrArg _ (iUnion_congr fun m => subset_antisymm ?_ (closure_minimal
    (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image (hc m).1.contMDiff.continuous).isClosed))
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image (hc m).1.contMDiff.continuous

/-- No basepoint lies in the surface. -/
theorem w_notMem (h : IsCapping α β α' β' w e) (m : Fin k) : w m ∉ range e := by
  obtain ⟨c, hc, -, hr⟩ := h.exists_discs
  exact hr.superset (mem_iUnion.2 ⟨m, 0, mem_closedBall_self zero_le_one, (hc m).2⟩)

/-- **Genus and boundary circles.** The surface has the genus of the capped surface and an end for
every basepoint. -/
theorem isOfType (h : IsCapping α β α' β' w e) {g : ℕ} (hT : Surface.IsOfType T g 0 0) :
    Surface.IsOfType S g 0 k := by
  classical
  obtain ⟨c, hc, hd, hr⟩ := h.exists_discs
  have : Nonempty T := h.connectedSpace.toNonempty
  choose c' hc' hc0 hcr using fun m => exists_isDisc (hc m).1
  obtain ⟨F, hs, ht, -⟩ := exists_blowUps hc' (by simpa only [hcr] using hd) isClosed_empty
    fun m => disjoint_empty _
  have hw : Function.Injective w := fun m m' hm => by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨0, mem_closedBall_self zero_le_one, (hc m).2⟩
      ⟨0, mem_closedBall_self zero_le_one, (hc m').2.trans hm.symm⟩
  have h1 := hT.compl_finset_of_closed (Finset.univ.image w)
  rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin] at h1
  refine h1.of_homeomorph (h.isOpenEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (t := F.target) ?_).trans (F.toHomeomorphSourceTarget.symm.trans
    (Homeomorph.setCongr (t := {x | x ∉ Finset.univ.image w}) ?_)))).symm
  · rw [ht, ← compl_compl (range e), hr]
    simp only [hcr]
  · ext x
    simp [hs, hc0, hc]

end Capping

section Pointed

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {α β : Fin n → Circle → S} {P : PointedDiagram}

/-- **The size of the discs does not matter.** A surface with circles is capped off to a pointed
diagram exactly when it is the surface of the diagram without the basepoints. -/
theorem exists_isCapping_iff : (∃ e, IsCapping α β P.lower P.upper P.w e) ↔
    ∃ e : S → P.Surface, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ∧
      IsOrientationPreservingOn e univ ∧ range e = (range P.w)ᶜ ∧
      (range fun i => range (e ∘ α i)) = range (range ∘ P.lower) ∧
      (range fun i => range (e ∘ β i)) = range (range ∘ P.upper) := by
  set C := (⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j)
  have hC : IsClosed C :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (P.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (P.upper_isSmoothEmbedding j).contMDiff.continuous).isClosed)
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨c, hc, hd, hr⟩ := h.exists_discs
    choose c' hc' hc0 hcr using fun m => exists_isDisc (hc m).1
    have hCe : C ⊆ range e := by
      rw [show C = _ from congrArg₂ (· ∪ ·) (image_circleSet h).1.symm (image_circleSet h).2.symm]
      exact union_subset (image_subset_range _ _) (image_subset_range _ _)
    obtain ⟨F, hs, ht, h1, h2, h3, h4, h5⟩ := exists_blowUps hc' (by simpa only [hcr] using hd) hC
      fun m => disjoint_left.2 fun x hx hxC => hr.superset
        (mem_iUnion.2 ⟨m, (hcr m 1).subset hx⟩) (hCe hxC)
    have hrt : range e = F.target := by
      rw [ht, ← compl_compl (range e), hr]
      simp only [hcr]
    have hF : EqOn F.symm id C := fun x hx => by
      refine (congrArg F.symm (h5 hx)).symm.trans (F.left_inv ?_)
      rw [hs]
      rintro ⟨m, rfl⟩
      exact hr.superset (mem_iUnion.2 ⟨m, (hcr m 1).subset
        ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩) (hCe hx)
    obtain ⟨g1, g2, g3, g4⟩ := comp_openPartialHomeomorph h.isOpenEmbedding h.contMDiff
      h.isOrientationPreservingOn (F := F.symm) h2 h4 hrt
    refine ⟨F.symm ∘ e, g1, g2, g3, ?_, range_comp_eq (hF.mono subset_union_left) h.range_lower,
      range_comp_eq (hF.mono subset_union_right) h.range_upper⟩
    rw [g4, F.symm_target, hs]
    simp [hc0, hc]
  · rintro ⟨e, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨c, hc, hd⟩ := exists_discs P.w_injective hC P.w_notMem
    have hd' : Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1) :=
      fun m m' h => (hd h).mono (image_subset_range _ _) (image_subset_range _ _)
    obtain ⟨F, hs, ht, f1, -, f2, -, f3⟩ := exists_blowUps (fun m => (hc m).1) hd' hC
      fun m => (hc m).2.2.mono_left (image_subset_range _ _)
    obtain ⟨g1, g2, g3, g4⟩ := comp_openPartialHomeomorph h1 h2 h3 f1 f2 (by
      rw [h4, hs]
      simp only [hc])
    exact ⟨F ∘ e, inferInstance, inferInstance, g1, g2, g3,
      range_comp_eq (f3.mono subset_union_left) h5, range_comp_eq (f3.mono subset_union_right) h6,
      c, fun m => ⟨isSmoothEmbedding_of_isDisc (hc m).1, (hc m).2.1⟩, hd', by
        rw [g4, ht, compl_compl]⟩

/-- A diffeomorphism of pointed diagrams carries cappings to cappings. -/
theorem comp_isPointedDiffeomorphism {e : S → P.Surface} (h : IsCapping α β P.lower P.upper P.w e)
    {P' : PointedDiagram} (f : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface)
    (hf : P.IsPointedDiffeomorphism P' f) : IsCapping α β P'.lower P'.upper P'.w (f ∘ e) where
  compactSpace := inferInstance
  connectedSpace := inferInstance
  isOpenEmbedding := f.toHomeomorph.isOpenEmbedding.comp h.isOpenEmbedding
  contMDiff := f.contMDiff.comp h.contMDiff
  isOrientationPreservingOn x _ := by
    rw [mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) x)]
    refine (mul_pos (hf.1 (e x) trivial) (h.isOrientationPreservingOn x trivial)).trans_eq ?_
    exact (LinearMap.det_comp _ _).symm
  range_lower := by
    have := congrArg (image (image f)) h.range_lower
    simp only [← range_comp, Function.comp_def] at this
    exact this.trans hf.2.1
  range_upper := by
    have := congrArg (image (image f)) h.range_upper
    simp only [← range_comp, Function.comp_def] at this
    exact this.trans hf.2.2.1
  exists_discs := by
    obtain ⟨c, hc, hd, hr⟩ := h.exists_discs
    have hw : ∀ j, ∃ i, f (P.w i) = P'.w j := fun j => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.2.2.2.superset (mem_range_self j)
      exact ⟨i, hi⟩
    choose i hi using hw
    have hi1 : Function.Injective i := fun j j' h => P'.w_injective (by rw [← hi, h, hi])
    have hi2 : Function.Surjective i := fun m => by
      obtain ⟨j, hj⟩ := hf.2.2.2.subset (mem_image_of_mem f (mem_range_self m))
      exact ⟨j, P.w_injective (f.injective ((hi j).trans hj))⟩
    refine ⟨fun j => f ∘ c (i j), fun j => ⟨(hc (i j)).1.diffeomorph_comp f, ?_⟩,
      fun j j' h => ?_, ?_⟩
    · exact (congrArg f (hc (i j)).2).trans (hi j)
    · change Disjoint (f ∘ c (i j) '' _) (f ∘ c (i j') '' _)
      rw [image_comp, image_comp]
      exact disjoint_image_of_injective f.injective (hd (hi1.ne h))
    · simp only [image_comp]
      rw [range_comp, ← image_compl_eq (f := f) f.bijective, hr, image_iUnion]
      exact (hi2.iUnion_comp fun m => f '' (c m '' closedBall 0 1)).symm

end Pointed

section Balanced

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- The number of circles is kept. -/
theorem d_eq_size {D : Sutured.BalancedDiagram γ} {P : PointedDiagram} (h : IsCappedDiagram D P) :
    P.d = D.size := by
  obtain ⟨e, h⟩ := h
  have hP : Function.Injective (range ∘ P.lower) := fun i j hij => by
    by_contra hne
    exact (P.lower_disjoint hne).ne (range_nonempty _).ne_empty hij
  have hD : Function.Injective fun i => range (e ∘ D.lower i) := fun i j hij => by
    by_contra hne
    exact (D.lower_pairwise_disjoint hne).ne (range_nonempty _).ne_empty
      (h.isOpenEmbedding.injective.image_injective (by simpa only [← range_comp] using hij))
  have := congrArg Nat.card (congrArg Set.Elem h.range_lower)
  rw [Nat.card_range_of_injective hP, Nat.card_range_of_injective hD] at this
  simpa using this.symm

end Balanced

section Annulus

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {b : ℝ} (hb : |(0 : ℝ)| ≠ |b|)

/-- **An example.** The plane without `0`, with two circles about `0`, is capped off to the sphere
with basepoints `0` and `∞`. -/
theorem exists_isCapping_annulus : ∃ e, IsCapping (fun _ : Fin 1 => annulusCircle b)
    (fun _ : Fin 1 => annulusCircle (-b)) (polarDiagram hb).lower (polarDiagram hb).upper
    (polarDiagram hb).w e :=
  exists_isCapping_iff.2 ⟨annulusToSphere, isOpenEmbedding_annulusToSphere,
    contMDiff_annulusToSphere, isOrientationPreservingOn_annulusToSphere, range_annulusToSphere hb,
    congrArg range (funext fun _ => range_annulusToSphere_comp b),
    congrArg range (funext fun _ => range_annulusToSphere_comp (-b))⟩

/-- The basepoints themselves are not caps. -/
theorem not_isCapping_annulusToSphere : ¬ IsCapping (fun _ : Fin 1 => annulusCircle b)
    (fun _ : Fin 1 => annulusCircle (-b)) (polarDiagram hb).lower (polarDiagram hb).upper
    (polarDiagram hb).w annulusToSphere := fun h => by
  obtain ⟨c, hc, -, hr⟩ := h.exists_discs
  exact ((infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds 0 one_pos)).image
    (hc (0 : Fin 2)).1.isEmbedding.injective.injOn) ((finite_range (polarDiagram hb).w).subset
      (((subset_iUnion (fun m => c m '' closedBall 0 1) _).trans hr.superset).trans
        (compl_subset_comm.1 (range_annulusToSphere hb).superset)))

/-- The balanced diagram of the shell with two parallel circles is capped off to the sphere. -/
theorem isCappedDiagram_shell :
    IsCappedDiagram (Sutured.Shell.diagram 0 b hb) (polarDiagram hb) := by
  have h : ∀ c, Sutured.Shell.equatorCircle 0 c = annulusCircle c := fun c => funext fun z =>
    Subtype.ext (by simp [Sutured.Shell.equatorCircle, Sutured.Shell.graphCircle, annulusCircle])
  have h' : Sutured.Shell.equatorCircle (-0) (-b) = annulusCircle (-b) := by rw [neg_zero, h]
  have e := exists_isCapping_annulus hb
  rw [← h b, ← h'] at e
  exact e

/-- **An example.** A balanced diagram is capped off to a sphere with two basepoints and with
different lower and upper circles. -/
theorem exists_isCappedDiagram : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X)
    (_ : T2Space X) (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o)
    (D : Sutured.BalancedDiagram γ) (P : PointedDiagram), IsCappedDiagram D P ∧ P.genus = 0 ∧
      P.k = 2 ∧ ∀ i j, range (P.lower i) ≠ range (P.upper j) := by
  have hb : |(0 : ℝ)| ≠ |1| := by norm_num
  exact ⟨_, _, _, _, _, _, _, _, Sutured.Shell.diagram 0 1 hb, polarDiagram hb,
    isCappedDiagram_shell hb, rfl, rfl, range_polarDiagram_ne hb⟩

end Annulus

section Caps

variable {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {n d g k : ℕ}
  {α' β' : Fin d → Circle → T} {w : Fin k → T}

/-- **Caps have no genus.** An open disc is capped off only to a sphere with one basepoint. -/
theorem genus_eq_zero_of_complex (hT : Surface.IsOfType T g 0 0) {α β : Fin n → Circle → ℂ}
    {e : ℂ → T} (h : IsCapping α β α' β' w e) : g = 0 ∧ k = 1 :=
  have h1 := (isOfType h hT).type_unique Surface.isOfType_complex
  ⟨h1.1, h1.2.2⟩

/-- **A cap has one boundary circle.** An open annulus is capped off only to a sphere with two
basepoints. A torus with one basepoint is not got from it. -/
theorem genus_eq_zero_of_annulus (hT : Surface.IsOfType T g 0 0) {α β : Fin n → Circle → Annulus}
    {e : Annulus → T} (h : IsCapping α β α' β' w e) : g = 0 ∧ k = 2 := by
  have hb : |(0 : ℝ)| ≠ |1| := by norm_num
  obtain ⟨e', h'⟩ := exists_isCapping_annulus hb
  have h1 := (isOfType h hT).type_unique (isOfType h' (polarDiagram hb).isOfType)
  exact ⟨h1.1, h1.2.2⟩

end Caps

end Published2.CappedDiagramSanity
