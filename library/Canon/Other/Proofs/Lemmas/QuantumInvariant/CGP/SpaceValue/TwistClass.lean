import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps

/-!
# The class beside one component of a surgery link

Let a surgery of the sphere read a graph, and let an isotopy fixed near the link move the graph.
On the complement of the moved graph and of all but one component of the link, coloured in their
degrees, there is a compatible class. On that component it takes minus the framing number times
the degree, as the class vanishes on a small parallel of it.

## Main results

* `Canon.SpaceRibbonGraph.exists_compatible_of_diffeomorph`
* `Canon.SphereSurgery.exists_class_rest`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open UnrolledWeightModule Link.IsOpenTubeFamily

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In the sphere the strands run along the images of those in space. -/
private lemma curve_inSphere_eq (G : SpaceRibbonGraph r) (e : G.1.Strand) (t : ℝ) :
    G.inSphere.curve e t = toSphereThree (G.1.curve e t) := by
  rcases e with j | j <;> rfl

/-- An orientation-preserving diffeomorphism of the sphere that carries the strands of one graph to
strands of another of the same colours carries compatible classes back to compatible classes. -/
lemma SpaceRibbonGraph.exists_compatible_of_diffeomorph {R R' : SpaceRibbonGraph r}
    (Ξ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hΞ : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Ξ)
    (himg : Ξ '' R'.inSphere.image = R.inSphere.image)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible)
    (hs : ∀ s : R'.inSphere.Strand, ∃ s' : R.inSphere.Strand,
      (∀ t ∈ R'.inSphere.domain s, Ξ (R'.inSphere.curve s t) = R.inSphere.curve s' t) ∧
      R.inSphere.domain s' = R'.inSphere.domain s ∧
      R.inSphere.strandColour s' = R'.inSphere.strandColour s) :
    ∃ θ', (R'.sphereTriple θ').IsCompatible ∧
      ∀ (γ' : C(Circle, ↥R'.inSphere.imageᶜ)) (γ : C(Circle, ↥R.inSphere.imageᶜ)),
        (∀ w, (γ w : SphereThree) = Ξ (γ' w)) →
        θ' (loopHomologyClass γ') = θ (loopHomologyClass γ) := by
  let u : C(↥R'.inSphere.imageᶜ, ↥R.inSphere.imageᶜ) :=
    ⟨fun p => ⟨Ξ p, fun h => p.2 (Ξ.injective.mem_set_image.1 (himg.symm.subset h))⟩,
      (Ξ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨θ.comp (singularHomologyMap 1 u), fun s (γ : C(Circle, ↥R'.inSphere.imageᶜ)) hγ => ?_,
    fun γ' γ h => ?_⟩
  · obtain ⟨s', hc, hd, hcol⟩ := hs s
    show weightDegree (θ (singularHomologyMap 1 u (loopHomologyClass γ))) _
    rw [singularHomologyMap_loopHomologyClass]
    refine Eq.subst (motive := fun X => weightDegree (θ (loopHomologyClass (u.comp γ))) X) hcol
      (hθ s' _ ?_)
    have hm := (show IsMeridianLoop (ManifoldOrientation.sphere 3) R'.inSphere.image
      (R'.inSphere.curve s) (R'.inSphere.domain s) γ from hγ).map Ξ hΞ himg hc
        (γ' := u.comp γ) fun w => rfl
    show IsMeridianLoop (ManifoldOrientation.sphere 3) R.inSphere.image (R.inSphere.curve s')
      (R.inSphere.domain s') (u.comp γ)
    rwa [hd]
  · show θ (singularHomologyMap 1 u (loopHomologyClass γ')) = _
    rw [singularHomologyMap_loopHomologyClass]
    exact congrArg (fun x => θ (loopHomologyClass x))
      (ContinuousMap.ext fun w => Subtype.ext (h w).symm)

namespace SphereSurgery

/-- Beside the moved graph and all components of the link but `i₀`, coloured in their degrees,
some compatible class is minus the framing number times the degree of `i₀` on that component. -/
theorem exists_class_rest (A : SphereSurgery) {GA G' : SpaceRibbonGraph r}
    {θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {gA : Fin A.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (G'.sphereTriple θ).IsCompatible)
    (hA : (G'.sphereTriple θ).IsReadBy A.link A.glue GA gA) (i₀ : Fin A.link.numComponents)
    {n : ℕ} (f : Fin n ↪ Fin A.link.numComponents)
    (e : Fin A.link.numComponents ≃ Fin n ⊕ Fin 1) (he : ∀ k, e (f k) = .inl k)
    (he₀ : e i₀ = .inr 0) {φ : AmbientIsotopy}
    (hφ : ∀ᶠ x in 𝓝ˢ A.link.toLink.image, φ.toFun 1 x = x)
    (c : Fin n → UnrolledWeightModule r) (hc : ∀ k, weightDegree (gA (f k)) (c k))
    (hd : Disjoint (A.link.selectComponents f).toFramedLink.image (GA.moved φ).1.image) :
    ∃ θ₀, (((GA.moved φ).withLoops (A.link.selectComponents f).toFramedLink c hd).sphereTriple
        θ₀).IsCompatible ∧
      ∃ γ : C(Circle, ↥((GA.moved φ).withLoops (A.link.selectComponents f).toFramedLink c
          hd).inSphere.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
          toSphereThree (A.link.curve i₀ t)) ∧
        A.link.framingNumber i₀ • gA i₀ + θ₀ (loopHomologyClass γ) = 0 := by
  classical
  let L' := A.link.selectComponents f
  let U := A.link.selectComponents
    ⟨fun _ : Fin 1 => i₀, fun _ _ _ => Subsingleton.elim _ _⟩
  let RA := GA.moved φ
  let R := RA.withLoops L'.toFramedLink c hd
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (gA i₀)
  let V₀ : UnrolledWeightModule r := highestWeightModule r (α - r + 1)
  let cA : Fin A.link.numComponents → UnrolledWeightModule r := fun i =>
    Sum.elim c (fun _ => V₀) (e i)
  have heinl : ∀ k, e.symm (.inl k) = f k := fun k => by rw [← he k, e.symm_apply_apply]
  have heinr : ∀ u, e.symm (.inr u) = i₀ := fun u => by
    rw [Subsingleton.elim u 0, ← he₀, e.symm_apply_apply]
  have hcases : ∀ i, i = i₀ ∨ ∃ k, f k = i := fun i => by
    rcases h : e i with k | u
    · exact .inr ⟨k, e.injective ((he k).trans h.symm)⟩
    · exact .inl (by rw [← heinr u, ← h, e.symm_apply_apply])
  have hcA : ∀ i, weightDegree (gA i) (cA i) := fun i => by
    rcases hcases i with rfl | ⟨k, rfl⟩
    · simp only [cA, he₀, Sum.elim_inr]
      refine weightDegree_highestWeightModule_iff.2 ?_
      rw [← hα]
      congr 1
      ring
    · simpa [cA, he] using hc k
  have hdA : Disjoint A.link.toFramedLink.image GA.1.image := by
    rw [A.link.toFramedLink_image_eq]; exact hA.disjoint
  obtain ⟨θA, hθA, hθAv⟩ :=
    SpaceRibbonGraph.exists_class_withLoops hθ A.gluing hA cA hcA hdA
  -- the images
  have hLimg : A.link.toLink.image = L'.toLink.image ∪ U.toLink.image := by
    ext x
    simp only [Link.image, mem_iUnion, mem_union, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      rcases hcases i with rfl | ⟨k, rfl⟩
      · exact .inr ⟨(0 : Fin 1), t, rfl⟩
      · exact .inl ⟨k, t, rfl⟩
    · rintro (⟨k, t, rfl⟩ | ⟨u, t, rfl⟩)
      · exact ⟨f k, t, rfl⟩
      · exact ⟨i₀, t, rfl⟩
  have hRAimg : RA.1.image = φ.toFun 1 '' GA.1.image := GA.image_moved φ
  have hLd : Disjoint A.link.toLink.image RA.1.image :=
    SpaceRibbonGraph.disjoint_moved hA.disjoint hφ
  have hRimg : R.1.image = L'.toLink.image ∪ RA.1.image := by
    rw [← L'.toFramedLink_image_eq]; exact SpaceRibbonGraph.image_withLoops c hd
  have hdU : Disjoint U.toFramedLink.image R.1.image := by
    rw [U.toFramedLink_image_eq, hRimg]
    refine Disjoint.union_right (Set.disjoint_left.2 ?_)
      (hLd.mono_left (hLimg ▸ subset_union_right))
    intro x hx hx'
    obtain ⟨u, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hx'
    have := (A.link.eq_imp (f k) i₀ s t hs).1
    exact Sum.inl_ne_inr ((he k).symm.trans ((congrArg e this).trans he₀))
  let cU : Fin U.numComponents → UnrolledWeightModule r := fun _ => V₀
  let W := R.withLoops U.toFramedLink cU hdU
  let WA := GA.withLoops A.link.toFramedLink cA hdA
  have hWimg : W.inSphere.image =
      toSphereThree '' (U.toLink.image ∪ (L'.toLink.image ∪ RA.1.image)) :=
    (SpaceRibbonGraph.image_inSphere_withLoops R U cU hdU).trans (by rw [hRimg])
  -- a parallel of the component in the tube, seen by neither the graph nor the isotopy
  obtain ⟨δ₁, hδ₁, hzero⟩ := hA.omega_parallel_eq_zero A.gluing i₀
  obtain ⟨O, hO, hLO, hφO⟩ := eventually_nhdsSet_iff_exists.1 hφ
  have hcurve : ∀ t, A.link.curve i₀ t ∈ A.link.toLink.image := fun t => mem_iUnion.2 ⟨i₀, t, rfl⟩
  obtain ⟨δ₂, hδ₂, hthin₂⟩ := A.tubes.1.exists_thin i₀ hO.isClosed_compl
    fun t => not_not_intro (hLO (hcurve t))
  obtain ⟨δ₃, hδ₃, hthin₃⟩ := A.tubes.1.exists_thin i₀ GA.1.isCompact_image.isClosed
    fun t => Set.disjoint_left.1 hA.disjoint (hcurve t)
  obtain ⟨δ₄, hδ₄, hthin₄⟩ := A.tubes.1.exists_thin i₀ R.1.isCompact_image.isClosed
    fun t => Set.disjoint_left.1 hdU (by
      rw [U.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨(0 : Fin 1), t, rfl⟩)
  obtain ⟨ρ, hρ, hρlt⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
  simp only [lt_min_iff] at hρlt
  let p : ℝ → E3 := fun t => A.tube i₀ (t, (ρ : ℂ))
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hpfix : ∀ t, φ.toFun 1 (p t) = p t := fun t =>
    hφO _ (not_not.1 (hthin₂ t _ (hnorm.trans_lt hρlt.1.2)))
  have hpL : ∀ t, p t ∉ A.link.toLink.image := fun t h => by
    obtain ⟨j, s, hjs⟩ := mem_iUnion.1 h
    have hjs' : A.tube i₀ (t, (ρ : ℂ)) = A.tube j (s, 0) := hjs.symm.trans (A.tubes.1.core j s).symm
    exact Complex.ofReal_ne_zero.2 hρ.ne' (A.tubes.1.eq_imp _ _ _ _ hjs').2.1
  have hpc : Continuous p :=
    (A.tubes.1.smooth i₀).continuous.comp (continuous_id.prodMk continuous_const)
  have hpper : Periodic p 1 := fun t => A.tubes.1.periodic i₀ t _
  -- the class seen after the motion
  obtain ⟨g, hg, hgC⟩ := φ.exists_preserving_sphereDiffeomorph
    ((A.link.toLink.isCompact_image.union GA.1.isCompact_image).union
      (hpper.compact_of_continuous one_ne_zero hpc))
  have hgfix : ∀ x ∈ A.link.toLink.image, g (toSphereThree x) = toSphereThree x := fun x hx => by
    rw [hgC x (.inl (.inl hx)), hφO x (hLO hx)]
  have hgGA : ∀ x ∈ GA.1.image, g (toSphereThree x) = toSphereThree (φ.toFun 1 x) :=
    fun x hx => hgC x (.inl (.inr hx))
  have himg : g.symm '' W.inSphere.image = WA.inSphere.image := by
    have hWA : g '' WA.inSphere.image = W.inSphere.image := by
      rw [show WA.inSphere.image = _ from
          SpaceRibbonGraph.image_inSphere_withLoops GA A.link cA hdA,
        hWimg, image_image, image_union, image_congr hgfix, image_congr hgGA, ← union_assoc,
        union_comm U.toLink.image, ← hLimg, image_union, hRAimg, image_image]
    rw [← hWA, image_image]
    simp
  have hsymm : ∀ {x y}, g y = x → g.symm x = y := fun h => h ▸ g.symm_apply_apply _
  obtain ⟨θW, hθW, hθWv⟩ := SpaceRibbonGraph.exists_compatible_of_diffeomorph g.symm
    hg.symm_diffeomorph himg θA hθA fun s => by
    rcases SpaceRibbonGraph.strand_withLoops_cases R U.toFramedLink cU hdU s with
      ⟨u, h1, h2, h3⟩ | ⟨s₁, h1, h2, h3⟩
    · obtain ⟨s', k1, k2, k3⟩ :=
        SpaceRibbonGraph.exists_strand_withLoops_loop GA A.link.toFramedLink cA hdA i₀
      refine ⟨s', fun t _ => ?_, k2.trans h2.symm, k3.trans (Eq.trans ?_ h3.symm)⟩
      · rw [h1, k1]
        exact hsymm (hgfix _ (hcurve t))
      · simp [cA, cU, he₀]
    rcases SpaceRibbonGraph.strand_withLoops_cases RA L'.toFramedLink c hd s₁ with
      ⟨k, j1, j2, j3⟩ | ⟨s₀, j1, j2, j3⟩
    · obtain ⟨s', k1, k2, k3⟩ :=
        SpaceRibbonGraph.exists_strand_withLoops_loop GA A.link.toFramedLink cA hdA (f k)
      refine ⟨s', fun t _ => ?_, k2.trans ((h2.trans j2)).symm,
        k3.trans (Eq.trans ?_ (h3.trans j3).symm)⟩
      · rw [h1, k1]
        refine hsymm ((hgfix (A.link.curve (f k) t) (mem_iUnion.2 ⟨f k, t, rfl⟩)).trans ?_)
        exact ((curve_inSphere_eq R s₁ t).symm.trans (congrFun j1 t)).symm
      · simp only [cA]
        exact congrArg (Sum.elim c fun _ => V₀) (he k)
    · change GA.1.Strand at s₀
      obtain ⟨s', k1, k2, k3⟩ := GA.exists_strand_withLoops A.link.toFramedLink cA hdA s₀
      refine ⟨s', fun t ht => ?_, k2.trans ((h2.trans j2)).symm, k3.trans (h3.trans j3).symm⟩
      have ht' : t ∈ GA.1.domain s₀ := by
        have hdom : (R.withLoops U.toFramedLink cU hdU).inSphere.domain s = GA.1.domain s₀ :=
          h2.trans j2
        exact hdom ▸ ht
      have hx : GA.1.curve s₀ t ∈ GA.1.image := .inl (mem_iUnion.2 ⟨s₀, t, ht', rfl⟩)
      rw [h1, k1]
      refine hsymm (((congrArg g (curve_inSphere_eq GA s₀ t)).trans (hgGA _ hx)).trans ?_)
      refine (Eq.trans ?_ ((curve_inSphere_eq R s₁ t).symm.trans (congrFun j1 t)).symm)
      refine congrArg toSphereThree ?_
      rcases s₀ with j | j <;> rfl
  obtain ⟨θ₀, hθ₀, herase⟩ := SpaceRibbonGraph.exists_class_erase R U rfl cU hdU θW hθW (gA i₀)
    fun u (γ : C(Circle, ↥W.inSphere.imageᶜ)) hγ => by
      obtain ⟨s, h1, h2, h3⟩ :=
        SpaceRibbonGraph.exists_strand_withLoops_loop R U.toFramedLink cU hdU u
      have := hθW s γ (show IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
        (W.inSphere.curve s) (W.inSphere.domain s) γ by rw [h1, h2]; exact hγ)
      have hd' : weightDegree (θW (loopHomologyClass γ)) (W.inSphere.strandColour s) := this
      rw [show W.inSphere.strandColour s = V₀ from h3] at hd'
      rw [weightDegree_highestWeightModule_iff.1 hd', ← hα]
      congr 1
      ring
  refine ⟨θ₀, hθ₀, ?_⟩
  -- the component is homotopic to the parallel off the rest
  have hst : ∀ (t : ℝ) (z : ℂ), sphereTube A.tube i₀ (Circle.exp (2 * π * t), z) =
      toSphereThree (A.tube i₀ (t, z)) := fun t z =>
    congrArg toSphereThree (Link.onSolidTorus_tubeCover (A.tubes.1.periodic i₀) (t, z))
  have hsurj : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = w := fun w =>
    ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  have hRsimg : R.inSphere.image = toSphereThree '' R.1.image := EmbeddedRibbonGraph.image_map ..
  have hoff : ∀ (x : unitInterval) (w : Circle),
      sphereTube A.tube i₀ (w, (((1 - (x : ℝ)) * ρ : ℝ) : ℂ)) ∈ R.inSphere.imageᶜ := by
    intro x w h
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hRsimg, hst, toSphereThree_injective.mem_set_image] at h
    refine hthin₄ t _ ?_ h
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 x.2.2) hρ.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hρ.le (by linarith [x.2.1])) hρlt.2.2
  let H : C(unitInterval × Circle, ↥R.inSphere.imageᶜ) := ⟨fun q => ⟨_, hoff q.1 q.2⟩,
    ((A.tubes.1.isOpenEmbedding_sphereTube i₀).continuous.comp
      (continuous_snd.prodMk (by fun_prop))).subtype_mk _⟩
  let γp : C(Circle, ↥R.inSphere.imageᶜ) := H.comp ⟨fun w => (0, w), by fun_prop⟩
  let γc : C(Circle, ↥R.inSphere.imageᶜ) := H.comp ⟨fun w => (1, w), by fun_prop⟩
  have hhom : γp.Homotopic γc :=
    ⟨{ toContinuousMap := H, map_zero_left := fun w => rfl, map_one_left := fun w => rfl }⟩
  have hγp : ∀ t : ℝ, (γp (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (p t) :=
    fun t => by rw [show (γp _ : SphereThree) = _ from hst t _]; simp [p]
  have hγpW : ∀ w, (γp w : SphereThree) ∈ W.inSphere.imageᶜ := fun w h => by
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hWimg, hγp, toSphereThree_injective.mem_set_image] at h
    rcases h with h | h | h
    · exact hpL t (hLimg ▸ .inr h)
    · exact hpL t (hLimg ▸ .inl h)
    · exact (γp (Circle.exp (2 * π * t))).2
        (hRsimg.symm.subset ⟨p t, hRimg ▸ .inr h, (hγp t).symm⟩)
  let γW : C(Circle, ↥W.inSphere.imageᶜ) :=
    ⟨fun w => ⟨γp w, hγpW w⟩, (continuous_subtype_val.comp γp.continuous).subtype_mk _⟩
  have hγA : ∀ w, (γp w : SphereThree) ∈ WA.inSphere.imageᶜ := fun w h => by
    obtain ⟨t, rfl⟩ := hsurj w
    rw [show WA.inSphere.image = _ from SpaceRibbonGraph.image_inSphere_withLoops GA A.link cA hdA,
      hγp, toSphereThree_injective.mem_set_image] at h
    exact h.elim (hpL t) (hthin₃ t _ (hnorm.trans_lt hρlt.2.1))
  let γA : C(Circle, ↥WA.inSphere.imageᶜ) :=
    ⟨fun w => ⟨γp w, hγA w⟩, (continuous_subtype_val.comp γp.continuous).subtype_mk _⟩
  have hback : ∀ w, (γA w : SphereThree) = g.symm (γW w : SphereThree) := fun w => by
    obtain ⟨t, rfl⟩ := hsurj w
    show (γp _ : SphereThree) = g.symm (γp _ : SphereThree)
    rw [hγp]
    exact (hsymm (by rw [hgC _ (.inr ⟨t, rfl⟩), hpfix])).symm
  obtain ⟨j, hj⟩ := ColouredTriple.exists_exteriorMap (X := G'.sphereTriple θ) A.gluing
    hA.disjoint hA.carried
  have hpG : ∀ t, p t ∈ (A.link.toLink.image ∪ GA.1.image)ᶜ := fun t h =>
    h.elim (hpL t) (hthin₃ t _ (hnorm.trans_lt hρlt.2.1))
  have hne : ∀ w, (γp w : SphereThree) ≠ SphereThree.northPole := fun w => by
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hγp]; exact toSphereThree_ne_northPole _
  have hμm : ∀ w, ofSphereThree (γp w : SphereThree) ∈ (A.link.toLink.image ∪ GA.1.image)ᶜ :=
    fun w => by
      obtain ⟨t, rfl⟩ := hsurj w
      rw [hγp, ofSphereThree_toSphereThree]; exact hpG t
  let μ : C(Circle, ↥(A.link.toLink.image ∪ GA.1.image)ᶜ) := ⟨fun w => ⟨_, hμm w⟩,
    (continuousOn_ofSphereThree.comp_continuous
      (continuous_subtype_val.comp γp.continuous) hne).subtype_mk hμm⟩
  have h0 : θW (loopHomologyClass γW) = 0 := by
    rw [hθWv γW γA hback, hθAv γA (j.comp μ) fun w => (hj _).trans (congrArg A.glue
      (toSphereThree_ofSphereThree (hne w)))]
    exact hzero ρ ⟨hρ, hρlt.1.1⟩ _ fun t => (hj _).trans (congrArg A.glue (by
      show toSphereThree (ofSphereThree (γp _ : SphereThree)) = _
      rw [hγp, ofSphereThree_toSphereThree]))
  have hlk : AreDisjointLoops p (U.curve (0 : Fin 1)) :=
    (A.tubes.1.areDisjointLoops i₀ hρ.ne').symm
  obtain ⟨hd₁, hl₁⟩ := A.tubes.2 i₀
  have hf : Canon.linkingNumber hlk = A.link.framingNumber i₀ := by
    refine (linkingNumber_comm hlk).symm.trans ?_
    rw [← hl₁]
    show round (gaussLinkingIntegral (A.link.curve i₀) p) =
      round (gaussLinkingIntegral (A.link.curve i₀) fun t => A.tube i₀ (t, 1))
    rw [A.tubes.1.gaussLinkingIntegral_eq i₀ hρ one_pos, Complex.ofReal_one]
  refine ⟨γc, fun t => ?_, ?_⟩
  · rw [show (γc _ : SphereThree) = _ from hst t _]
    simp only [sub_self, zero_mul, Complex.ofReal_zero, ContinuousMap.coe_mk, Icc.coe_one]
    exact congrArg toSphereThree (A.tubes.1.core i₀ t)
  · have hsum := h0.symm.trans
      (herase p γW γp (0 : Fin 1) hlk (fun t => hγp t) fun w => rfl)
    rw [loopHomologyClass_eq_of_homotopic hhom, hf] at hsum
    rw [add_comm]
    exact hsum.symm

end SphereSurgery

end Canon

end
