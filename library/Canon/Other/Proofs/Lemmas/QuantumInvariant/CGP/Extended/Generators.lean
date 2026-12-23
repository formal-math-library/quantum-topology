import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridiansSphere
import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class

/-!
# A class with a value outside a subgroup has such a value on a meridian

Every loop off the graph of a triple moves off the new cores of a surgery, and in the exterior the
meridians of the link and of the strands generate the first homology. So a class that takes a
value outside a subgroup of `ℂ / 2ℤ`, for instance a non-integral one, has such a degree on the
link or such a value on a meridian of a strand.

## Main results

* `Canon.ColouredTriple.IsReadBy.exists_degree_notMem_or_meridian`
-/

noncomputable section

open CategoryTheory Set Function TopologicalSpace
open scoped Real Manifold ContDiff

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A loop in an open subset of a three-manifold has the class of a loop there that misses finitely
many closed curves. -/
theorem exists_loop_disjoint_curves {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] (U : Opens M) {ι : Type*} [Finite ι]
    {c : ι → ℝ → M} (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hcU : ∀ i t, c i t ∈ U) (γ : C(Circle, ↥U)) :
    ∃ γ' : C(Circle, ↥U), loopHomologyClass γ' = loopHomologyClass γ ∧
      ∀ w i t, (γ' w : M) ≠ c i t := by
  let k : ι → ℝ → ↥U := fun i t => ⟨c i t, hcU i t⟩
  have hk : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff U (k i)).1 (hc i)
  set K := ⋃ i, range (k i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (((hper i).image_Icc one_pos 0).symm ▸
      (isCompact_Icc.image (hc i).continuous) : IsCompact (range (c i))).isClosed.preimage
        continuous_subtype_val |> fun h => by
      convert h using 1
      ext x
      exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let δ : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  obtain ⟨f, -, F, hf, hfp, -, -, hFp, hF0, hF1, -⟩ :=
    Skein.exists_smooth_loop_homotopy (I := 𝓡 3) δ
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_periodic hK (k := k) hk subset_rfl
    isOpen_univ (subset_univ K) (c := fun _ : Unit => f) (fun _ => hf) (fun _ => hfp)
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh
  have hmem : ∀ t, Φ 1 (f t) ∈ (univ : Set ↥U) := fun t => mem_univ _
  obtain ⟨γ', hγ'⟩ : ∃ γ' : C(Circle, ↥U),
      ∀ t : ℝ, γ' (Circle.exp (2 * π * t)) = Φ 1 (f t) := by
    obtain ⟨a, ha⟩ := exists_circleLoop (S := univ) (f := fun t => Φ 1 (f t))
      ((Φ 1).continuous.comp hf.continuous) (fun t => congrArg (Φ 1) (hfp t)) hmem
    exact ⟨⟨fun w => a w, continuous_subtype_val.comp a.continuous⟩, ha⟩
  refine ⟨γ', ?_, fun w i t he => ?_⟩
  · have hG : Continuous (uncurry fun u t => Φ u (f t)) :=
      hΦ.continuous.comp (continuous_fst.prodMk (hf.continuous.comp continuous_snd))
    let S : Set ↥U := univ
    let lift : C(Circle, ↥U) → C(Circle, ↥S) := fun g =>
      ⟨fun w => ⟨g w, mem_univ _⟩, g.continuous.subtype_mk _⟩
    obtain ⟨γf, hγf⟩ := exists_circleLoop (S := S) (f := f) hf.continuous hfp fun t => mem_univ _
    have h1 : loopHomologyClass γf = loopHomologyClass (lift γ') :=
      loopHomologyClass_eq_of_periodic (H := fun u t => Φ u (f t)) hG
        (fun u t => congrArg (Φ u) (hfp t)) (fun _ _ _ => mem_univ _)
        (fun t => (hγf t).trans (hΦ0 _).symm) fun t => hγ' t
    have h2 : loopHomologyClass (lift γ) = loopHomologyClass γf :=
      loopHomologyClass_eq_of_periodic (H := fun u t => F (u, t))
        (F.continuous.comp (by fun_prop)) hFp (fun _ _ _ => mem_univ _)
        (fun t => by
          rw [hF0,
            Path.extend_extends' δ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
          show γ _ = γ (Circle.exp (2 * π * Int.fract t))
          rw [Int.fract, mul_sub, Circle.exp_sub,
            show 2 * π * (⌊t⌋ : ℝ) = (⌊t⌋ : ℤ) * (2 * π) by ring, Circle.exp_int_mul_two_pi,
            div_one])
        fun t => (hγf t).trans (hF1 t).symm
    have := congrArg (singularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, ↥U)))
      (h2.trans h1)
    rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass] at this
    exact this.symm
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, hγ'] at he
    exact disjoint_left.1 (hd ()) (mem_image_of_mem _ (mem_range_self _))
      (mem_iUnion.2 ⟨i, t, (Subtype.ext he).symm⟩)

namespace ColouredTriple.IsReadBy

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {H : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}

/-- If the class of a compatible triple has a value outside `H`, then so has one of the degrees
of the link or a meridian of a strand, the latter in a copy of space that avoids the cores. -/
theorem exists_degree_notMem_or_meridian (hX : X.IsCompatible) (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    {γ₀ : C(Circle, ↥X.graph.imageᶜ)}
    (hγ₀ : X.omega (loopHomologyClass γ₀) ∉ H) :
    (∃ i, g i ∉ H) ∨
      ∃ (e : X.graph.Strand) (φ : E3 → X.manifold.carrier) (μ : C(Circle, ↥X.graph.imageᶜ)),
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧
        (∀ x, φ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0) ∧ (∀ i t, σ i (t, 0) ∉ range φ) ∧
        IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e)
          μ ∧
        (∀ w : Circle, (μ w : X.manifold.carrier) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) ∧
        X.omega (loopHomologyClass μ) ∉ H := by
  by_contra hall
  simp only [not_or, not_exists, not_and, not_not] at hall
  obtain ⟨hlink, hedge⟩ := hall
  have hcol : ∀ i, ∃ V, weightDegree (r := r) (g i) V := fun i => by
    obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (g i)
    exact ⟨highestWeightModule r (α - r + 1),
      weightDegree_highestWeightModule_iff.2 (hα.symm.trans (congrArg _ (by ring)))⟩
  choose c hc using hcol
  have hd : Disjoint L.toFramedLink.image G.1.image := L.toFramedLink_image_eq ▸ hR.disjoint
  obtain ⟨θ, -, hθ⟩ := SpaceRibbonGraph.exists_class_withLoops hX hg hR c hc hd
  let W := G.withLoops L.toFramedLink c hd
  have himg : W.inSphere.image = toSphereThree '' W.1.image := EmbeddedRibbonGraph.image_map ..
  have himg' : W.inSphere.image = toSphereThree '' (L.toLink.image ∪ G.1.image) :=
    SpaceRibbonGraph.image_inSphere_withLoops G L c hd
  let v : C(↥(toSphereThree '' W.1.image)ᶜ, ↥W.inSphere.imageᶜ) :=
    ⟨fun x => ⟨x, fun h => x.2 (himg.subset h)⟩, by fun_prop⟩
  have hzero : (QuotientAddGroup.mk' H).comp
      (θ.comp (singularHomologyMap 1 v)) = 0 := by
    refine W.1.hom_ext_meridians_sphere W.2
      (A := (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ⧸ H) fun e γ hγ => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, singularHomologyMap_loopHomologyClass]
    set δ := v.comp ((complToSphereThree W.1.image).comp γ)
    obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩ := hγ
    have hδ : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
        (W.inSphere.curve e) (W.inSphere.domain e) δ := by
      refine ⟨toSphereThree ∘ φ, fun x => ?_, toSphereThree_injective.comp h2,
        IsOrientationPreserving.comp preservesOrientationAt_toSphereThree h3
          (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt
            (by simp)) fun y => (h1 y).mdifferentiableAt (by simp),
        fun x => ?_, ⟨s, hs, hsc, fun z => ⟨(hsa z).1, ?_⟩⟩,
        fun w => congrArg toSphereThree (h6 w)⟩
      · exact (h1 x).comp (hg := CircleSurgery.isLocalDiffeomorphAt_toSphereThree (φ x))
      · rw [himg]
        exact toSphereThree_injective.mem_set_image.trans (h4 x)
      · show toSphereThree (φ _) = _
        rw [(hsa z).2]
        cases e <;> rfl
    have hδ' : ∀ w, ψ (δ w) ∉ X.graph.image := fun w h => by
      rw [← hR.carried.image_eq] at h
      obtain ⟨x, hx, e⟩ := h
      have hw : (δ w : SphereThree) ∉ toSphereThree '' (L.toLink.image ∪ G.1.image) :=
        himg' ▸ (δ w).2
      have := hg.exterior_injective (x₁ := toSphereThree x) (x₂ := (δ w : SphereThree))
        (fun hm => disjoint_left.1 hR.disjoint (toSphereThree_injective.mem_set_image.1 hm) hx)
        (fun hm => hw (image_mono subset_union_left hm)) e
      exact hw (this ▸ mem_image_of_mem _ (Or.inr hx))
    have hψc : Continuous fun w => ψ (δ w) := continuous_iff_continuousAt.2 fun w =>
      ((hg.exterior_localDiffeomorph _ fun hm => (δ w).2
        (himg'.symm.subset (image_mono subset_union_left hm))).contMDiffAt.continuousAt).comp
        (f := fun w => (δ w : SphereThree)) (continuous_subtype_val.comp δ.continuous).continuousAt
    let δX : C(Circle, ↥X.graph.imageᶜ) := ⟨fun w => ⟨ψ (δ w), hδ' w⟩, hψc.subtype_mk _⟩
    rw [hθ δ δX fun w => rfl]
    rcases SpaceRibbonGraph.strand_withLoops_cases G L.toFramedLink c hd e with
      ⟨i, hcur, hdom, -⟩ | ⟨e₀, hcur, hdom, -⟩
    · rw [hcur, hdom] at hδ
      obtain ⟨μ, ν, hμ, hν, -, heq⟩ :=
        SpaceRibbonGraph.exists_meridian_loop G L hg.tubes c hd i hδ
      obtain ⟨j, hj⟩ := exists_exteriorMap hg hR.disjoint hR.carried
      rw [← hθ δ δX fun w => rfl, heq, hθ ν (j.comp μ) fun w => by
        rw [ContinuousMap.comp_apply, hj, hν],
        ← hR.degree i μ (j.comp μ) hμ fun w => hj _]
      exact hlink i
    · rw [hcur, hdom] at hδ
      obtain ⟨e₁, φ₁, hl, hi, hm, hcore, -, hmer⟩ := hR.exists_meridian_carried hg himg' hδ
      exact hedge e₁ φ₁ δX hl hi hm hcore (hmer δX fun w => rfl).1 (hmer δX fun w => rfl).2
  -- a loop off the graph moves into the exterior
  let U : Opens X.manifold.carrier :=
    ⟨X.graph.imageᶜ, X.graph.isCompact_image.isClosed.isOpen_compl⟩
  have hσs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => σ i (t, (0 : ℂ)) := fun i t =>
    ((hg.solid_localDiffeomorph i (t, 0)).contMDiffAt).comp t
      ((contDiff_id.prodMk contDiff_const).contMDiff t)
  obtain ⟨γ₁, hγ₁, hoff⟩ := exists_loop_disjoint_curves U hσs
    (fun i t => hg.solid_periodic i t 0) (hR.core_notMem_graph hg) γ₀
  have hA : ∀ q : ↥(toSphereThree '' W.1.image)ᶜ, (q : SphereThree) ∉ L.toLink.sphereImage ∧
      ψ q ∉ X.graph.image := fun q => by
    have hq : (q : SphereThree) ∉ toSphereThree '' (L.toLink.image ∪ G.1.image) :=
      himg' ▸ himg.symm ▸ q.2
    have hqL : (q : SphereThree) ∉ L.toLink.sphereImage :=
      fun hm => hq (image_mono subset_union_left hm)
    refine ⟨hqL, fun h => ?_⟩
    rw [← hR.carried.image_eq] at h
    obtain ⟨x, hx, e⟩ := h
    have := hg.exterior_injective (x₁ := toSphereThree x) (x₂ := (q : SphereThree))
      (fun hm => disjoint_left.1 hR.disjoint (toSphereThree_injective.mem_set_image.1 hm) hx) hqL e
    exact hq (this ▸ mem_image_of_mem _ (Or.inr hx))
  have hlift : ∀ w, ∃ q : ↥(toSphereThree '' W.1.image)ᶜ, ψ q = (γ₁ w : X.manifold.carrier) :=
    fun w => by
      rcases hg.cover (γ₁ w) with ⟨q, hq, e⟩ | ⟨i, t, e⟩
      · refine ⟨⟨q, fun hm => ?_⟩, e⟩
        rw [← himg, himg', image_union] at hm
        rcases hm with hm | ⟨x, hx, rfl⟩
        · exact hq hm
        · exact (γ₁ w).2 (e ▸ hR.carried.image_eq ▸ mem_image_of_mem _ hx)
      · exact absurd e.symm (hoff w i t)
  choose q hq using hlift
  have hqc : Continuous q := by
    let J : ↥(toSphereThree '' W.1.image)ᶜ → X.manifold.carrier := fun p => ψ p
    have hJ : IsLocalHomeomorph J :=
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ).2
        ((IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := L.toLink.sphereImageᶜ)
          fun x => hg.exterior_localDiffeomorph x x.2).comp
          ((W.1.isCompact_image.image continuous_toSphereThree).isClosed.isOpen_compl
            |>.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
          fun p _ => (hA p).1)
    have hJi : Injective J := fun a b e =>
      Subtype.ext (hg.exterior_injective (hA a).1 (hA b).1 e)
    rw [(hJ.isOpenEmbedding_of_injective hJi).isEmbedding.continuous_iff]
    exact (continuous_subtype_val.comp γ₁.continuous).congr fun w => (hq w).symm
  have hval : θ (singularHomologyMap 1 v (loopHomologyClass (⟨q, hqc⟩ : C(Circle, _)))) =
      X.omega (loopHomologyClass γ₀) := by
    rw [singularHomologyMap_loopHomologyClass, hθ _ ⟨γ₁, γ₁.continuous⟩ fun w => (hq w).symm]
    exact congrArg X.omega hγ₁
  refine hγ₀ ((QuotientAddGroup.eq_zero_iff _).1 ?_)
  rw [← hval]
  exact DFunLike.congr_fun hzero _

end ColouredTriple.IsReadBy

end Canon

end
