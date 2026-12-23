import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComparisonFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Deletion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LinkedFormula

/-!
# Two readings across their dual surgery

The value read along the first link, times the normalisation of the dual surgery, is a weighted
sum of values read along the second beside the moved cores of the first. Both sides are limits of
the formula beside a linking knot, whose colours `V_(r-1)` and `V_(r+1)` differ by one non-zero
factor on each side.

## Main results

* `Canon.ColouredTriple.sum_value_eq_of_dualSurgery`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph with the dual surgery link, whose moved cores have colours of degree zero, carries the
class of the triple read along the second link. -/
private lemma exists_class_dualLink {X : ColouredTriple r} (hX : X.IsCompatible)
    {L' : SpatialFramedLink} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
    {ψ' : SphereThree → X.manifold.carrier} {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier}
    {G' : SpaceRibbonGraph r} {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') (hR' : X.IsReadBy L' ψ' G' g')
    (W K : SpatialFramedLink) {m : ℕ}
    (e : Fin L'.numComponents ⊕ Fin m ≃ Fin W.numComponents) (eK : Fin K.numComponents ≃ Fin m)
    (hcurve : ∀ i t, W.curve (e (.inl i)) t = L'.curve i t)
    (hK : ∀ i t, K.curve i t = W.curve (e (.inr (eK i))) t)
    (c : Fin W.numComponents → UnrolledWeightModule r)
    (hcl : ∀ i, weightDegree (g' i) (c (e (.inl i))))
    (hcr : ∀ j, weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (c (e (.inr j))))
    (hd : Disjoint W.toFramedLink.image G'.1.image) :
    ∃ θ, ((G'.withLoops W.toFramedLink c hd).sphereTriple θ).IsCompatible ∧
      ∀ (γ : C(Circle, ↥(G'.withLoops W.toFramedLink c hd).inSphere.imageᶜ))
        (γ' : C(Circle, ↥X.graph.imageᶜ)), (∀ w, (γ' w : X.manifold.carrier) = ψ' (γ w)) →
        θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ') := by
  have hWimg := W.toFramedLink_image_eq
  have hsplit : W.toLink.image = L'.toLink.image ∪ K.toLink.image := by
    ext x
    simp only [Link.image, mem_union, mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨c, t, rfl⟩
      obtain ⟨i | j, rfl⟩ := e.surjective c
      · exact .inl ⟨i, t, (hcurve i t).symm⟩
      · obtain ⟨i, rfl⟩ := eK.surjective j
        exact .inr ⟨i, t, hK i t⟩
    · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
      · exact ⟨_, t, hcurve i t⟩
      · exact ⟨_, t, (hK i t).symm⟩
  have hdL : Disjoint L'.toFramedLink.image G'.1.image := L'.toFramedLink_image_eq ▸ hR'.disjoint
  let cL : Fin L'.toFramedLink.numComponents → UnrolledWeightModule r := fun i => c (e (.inl i))
  let cK : Fin K.toFramedLink.numComponents → UnrolledWeightModule r := fun i => c (e (.inr (eK i)))
  have hdK : Disjoint K.toFramedLink.image (G'.withLoops L'.toFramedLink cL hdL).1.image := by
    rw [SpaceRibbonGraph.image_withLoops, K.toFramedLink_image_eq, L'.toFramedLink_image_eq]
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun x hx hx' => ?_,
      (hWimg ▸ hd).mono_left (hsplit ▸ subset_union_right)⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx'
    rw [← hcurve, hK] at hs
    exact Sum.inl_ne_inr (e.injective (W.eq_imp _ _ _ _ hs).1)
  obtain ⟨θ₁, hθ₁, hval₁⟩ := SpaceRibbonGraph.exists_class_withLoops hX hg' hR' cL hcl hdL
  obtain ⟨θ₂, hθ₂, hval₂⟩ := SpaceRibbonGraph.exists_class_withLoops_of_weightDegree_zero
    (G'.withLoops L'.toFramedLink cL hdL) θ₁ hθ₁ K.toFramedLink cK hdK fun i => hcr (eK i)
  let A := G'.withLoops W.toFramedLink c hd
  let B := (G'.withLoops L'.toFramedLink cL hdL).withLoops K.toFramedLink cK hdK
  have hBimg : B.inSphere.image = toSphereThree '' (W.toLink.image ∪ G'.1.image) := by
    rw [(G'.withLoops L'.toFramedLink cL hdL).image_inSphere_withLoops K cK hdK,
      SpaceRibbonGraph.image_withLoops, L'.toFramedLink_image_eq, hsplit]
    congr 1
    rw [← union_assoc, union_comm K.toLink.image]
  have himg : A.inSphere.image = B.inSphere.image :=
    (G'.image_inSphere_withLoops W c hd).trans hBimg.symm
  refine ⟨_, SpaceRibbonGraph.isCompatible_comp_inclusion himg θ₂ hθ₂ fun s => ?_,
    fun γ γ' hγ => ?_⟩
  · rcases SpaceRibbonGraph.strand_withLoops_cases G' W.toFramedLink c hd s with
      ⟨i, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
    · obtain ⟨i | j, rfl⟩ := e.surjective i
      · obtain ⟨s₁, k1, k2, k3⟩ :=
          SpaceRibbonGraph.exists_strand_withLoops_loop G' L'.toFramedLink cL hdL i
        obtain ⟨s₂, l1, l2, l3⟩ := SpaceRibbonGraph.exists_strand_withLoops
          (G'.withLoops L'.toFramedLink cL hdL) K.toFramedLink cK hdK s₁
        refine ⟨s₂, ?_, (l2.trans k2).trans h2.symm, (l3.trans k3).trans h3.symm⟩
        rw [l1, k1, h1]
        exact funext fun t => congrArg toSphereThree (hcurve i t).symm
      · obtain ⟨i, rfl⟩ := eK.surjective j
        obtain ⟨s₂, l1, l2, l3⟩ := SpaceRibbonGraph.exists_strand_withLoops_loop
          (G'.withLoops L'.toFramedLink cL hdL) K.toFramedLink cK hdK i
        refine ⟨s₂, ?_, l2.trans h2.symm, l3.trans h3.symm⟩
        rw [l1, h1]
        exact funext fun t => congrArg toSphereThree (hK i t)
    · obtain ⟨s₁, k1, k2, k3⟩ :=
        SpaceRibbonGraph.exists_strand_withLoops G' L'.toFramedLink cL hdL t
      obtain ⟨s₂, l1, l2, l3⟩ := SpaceRibbonGraph.exists_strand_withLoops
        (G'.withLoops L'.toFramedLink cL hdL) K.toFramedLink cK hdK s₁
      refine ⟨s₂, (l1.trans k1).trans (h1.trans ?_).symm, (l2.trans k2).trans (h2.trans ?_).symm,
        (l3.trans k3).trans (h3.trans ?_).symm⟩ <;> rcases t with _ | _ <;> rfl
  · let γ₂ : C(Circle, ↥B.inSphere.imageᶜ) :=
      (ContinuousMap.inclusion (compl_subset_compl.2 himg.ge)).comp γ
    have hsub : (G'.withLoops L'.toFramedLink cL hdL).inSphere.image ⊆ B.inSphere.image := by
      rw [hBimg, G'.image_inSphere_withLoops L' cL hdL, hsplit]
      exact image_mono (union_subset_union_left _ subset_union_left)
    show θ₂ (singularHomologyMap 1 _ (loopHomologyClass γ)) = _
    rw [singularHomologyMap_loopHomologyClass]
    exact (hval₂ γ₂ ((ContinuousMap.inclusion (compl_subset_compl.2 hsub)).comp γ₂)
      fun w => rfl).trans (hval₁ _ γ' hγ)

/-- The weighted values beside a knot are continuous in its colour where the colours of the second
link are no integers. -/
private lemma continuousAt_weighted {n : ℕ} {L' U W : FramedLink (𝓡 3) E3}
    (e : Fin L'.numComponents ⊕ Fin n ≃ Fin W.numComponents) (hne : 0 < L'.numComponents)
    (G : SpaceRibbonGraph r) (hU : Disjoint U.image G.1.image)
    (hWU : Disjoint W.image U.image)
    (hW : ∀ u : ℂ, Disjoint W.image
      (G.withLoops U (fun _ => highestWeightModule r u) hU).1.image)
    (b : Fin n → ℂ) (a : ℂ → Fin W.numComponents → ℂ) {u₀ : ℂ}
    (ha : ∀ c, ContinuousAt (fun u => a u c) u₀) (hint : ∀ i (m : ℤ), a u₀ (e (.inl i)) ≠ m) :
    ContinuousAt (fun u => ((∏ i, modifiedDim r (a u (e (.inl i)))) *
        ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a u (e (.inr j)) * b j))) *
      ((G.withLoops U (fun _ => highestWeightModule r u) hU).withLoops W
        (fun c => highestWeightModule r (a u c)) (hW u)).value) u₀ := by
  obtain ⟨J, f, hf⟩ := SpaceRibbonGraph.exists_joined_link hWU.symm
  have hJ : Disjoint J.image G.1.image := by
    have h := hW u₀
    rw [SpaceRibbonGraph.image_withLoops, disjoint_union_right] at h
    rw [FramedLink.image_eq_union f hf]
    exact hU.union_left h.2
  refine ((tendsto_finsetProd _ fun i _ => ?_).mul
    (tendsto_finsetProd _ fun j _ => ?_)).mul ?_
  · exact ContinuousAt.comp (g := modifiedDim r) (f := fun u => a u (e (.inl i)))
      (analyticAt_modifiedDim (a := fun x : ℂ => x) analyticAt_id (hint i)).continuousAt (ha _)
  · refine tendsto_const_nhds.mul ?_
    have hq : Continuous (qPow r) := by unfold qPow; fun_prop
    exact hq.continuousAt.comp' ((ha (e (.inr j))).mul continuousAt_const).neg
  · let α : ℂ → Fin J.numComponents → ℂ := fun u i => Sum.elim (fun _ => u) (a u) (f i)
    have hα : ContinuousAt α u₀ := continuousAt_pi.2 fun i => by
      show ContinuousAt (fun u => Sum.elim (fun _ => u) (a u) (f i)) u₀
      rcases f i with x | x
      · exact continuousAt_id
      · exact ha x
    have heq : ∀ u, ((G.withLoops U (fun _ => highestWeightModule r u) hU).withLoops W
        (fun c => highestWeightModule r (a u c)) (hW u)).value =
        (G.withLoops J (fun i => highestWeightModule r (α u i)) hJ).value := fun u => by
      rw [← SpaceRibbonGraph.value_eq_value_of_isIsotopic
        (SpaceRibbonGraph.withLoops_withLoops_isIsotopic f hf _ _ hJ hU (hW u))]
      refine congrArg (fun k => (G.withLoops J k hJ).value) (funext fun i => ?_)
      simp only [α]
      rcases f i with x | x <;> rfl
    simp only [heq]
    exact ContinuousAt.comp' (f := α)
      (g := fun a => (G.withLoops J (fun i => highestWeightModule r (a i)) hJ).value)
      (G.continuousAt_value_withLoops J hJ (α u₀)
      (.inr ⟨f.symm (.inr (e (.inl ⟨0, hne⟩))), fun m => by
        simpa [α] using hint ⟨0, hne⟩ m⟩)) hα

/-- The weighted values with the dual surgery link are the weighted values with the second link
beside the moved cores. -/
private lemma sum_split_eq (W L' K : SpatialFramedLink) {n : ℕ}
    (e : Fin L'.numComponents ⊕ Fin n ≃ Fin W.numComponents) (eK : Fin K.numComponents ≃ Fin n)
    (hcurve : ∀ i t, W.curve (e (.inl i)) t = L'.curve i t)
    (hfr : ∀ i, W.framingNumber (e (.inl i)) = L'.framingNumber i)
    (hK : ∀ i t, K.curve i t = W.curve (e (.inr (eK i))) t ∧
      K.framing i t = W.framing (e (.inr (eK i))) t)
    (G : SpaceRibbonGraph r) (hW : Disjoint W.toFramedLink.image G.1.image)
    (hdK : Disjoint K.toFramedLink.image G.1.image) (b : Fin n → ℂ)
    (α : Fin L'.numComponents → ℂ)
    (a : (Fin W.numComponents → Fin r) → Fin W.numComponents → ℂ)
    (hal : ∀ k i, a k (e (.inl i)) = α i + r - 1 - 2 * (k (e (.inl i)) : ℕ))
    (har : ∀ k j, a k (e (.inr j)) = (r : ℂ) - 1 - 2 * (k (e (.inr j)) : ℕ)) :
    ∑ k, ((∏ i, modifiedDim r (a k (e (.inl i)))) *
        ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a k (e (.inr j)) * b j))) *
        (G.withLoops W.toFramedLink (fun c => highestWeightModule r (a k c)) hW).value =
      ∑ k : Fin K.numComponents → Fin r,
        (∏ i, (-1 : ℂ) ^ (r - 1) * r *
          qPow r (-(((r : ℂ) - 1 - 2 * (k i : ℕ)) * b (eK i)))) *
          (G.withLoops K.toFramedLink
            (fun i => highestWeightModule r ((r : ℂ) - 1 - 2 * (k i : ℕ))) hdK).valueWithLoops
              L'.toFramedLink fun i => kirbyColour r (α i) := by
  classical
  let v : Fin W.numComponents → ℝ → E3 := fun c =>
    Sum.elim (fun i => L'.framing i) (fun j => W.framing (e (.inr j))) (e.symm c)
  have hv : ∀ c, IsFraming (W.curve c) (v c) := fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · simpa [v, funext (hcurve i)] using L'.isFraming i
    · simpa [v] using W.isFraming _
  let W' : SpatialFramedLink := ⟨W.toLink, v, hv⟩
  have hcongr : ∀ (A B : SpatialFramedLink) i j, A.curve i = B.curve j →
      A.framing i = B.framing j → A.framingNumber i = B.framingNumber j := fun A B i j h h' => by
    unfold SpatialFramedLink.framingNumber
    rw [h, show A.pushOff i = B.pushOff j by
      funext ε t; rw [SpatialFramedLink.pushOff, SpatialFramedLink.pushOff, h, h']]
  have hfn : ∀ c, (⟨W.toLink, W.framing, W.isFraming⟩ : SpatialFramedLink).framingNumber c =
      W'.framingNumber c := fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · exact (hfr i).trans (hcongr L' W' i _ (funext (hcurve i)).symm (by simp [W', v]))
    · exact hcongr _ W' _ _ rfl (by simp [W', v])
  have hW' : Disjoint W'.toFramedLink.image G.1.image := by
    rw [W'.toFramedLink_image_eq]; exact W.toFramedLink_image_eq ▸ hW
  let e' : Fin W.numComponents ≃ Fin K.numComponents ⊕ Fin L'.numComponents :=
    e.symm.trans ((Equiv.sumComm _ _).trans (eK.symm.sumCongr (Equiv.refl _)))
  have he'l : ∀ i, e' (e (.inl i)) = .inr i := fun i => by simp [e']
  have he'r : ∀ i, e' (e (.inr (eK i))) = .inl i := fun i => by simp [e']
  have hb : ∀ c, W'.toFramedLink.band c =
      Sum.elim K.toFramedLink.band L'.toFramedLink.band (e' c) := fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · rw [he'l]
      funext t
      show (⟨W.curve _ t, v _ t⟩ : TangentBundle (𝓡 3) E3) = ⟨L'.curve i t, L'.framing i t⟩
      simp only [v, Equiv.symm_apply_apply, Sum.elim_inl]
      exact congrArg (fun x : E3 => (⟨x, L'.framing i t⟩ : TangentBundle (𝓡 3) E3)) (hcurve i t)
    · obtain ⟨i, rfl⟩ := eK.surjective j
      rw [he'r]
      funext t
      show (⟨W.curve _ t, v _ t⟩ : TangentBundle (𝓡 3) E3) = ⟨K.curve i t, K.framing i t⟩
      simp only [v, Equiv.symm_apply_apply, Sum.elim_inr, (hK i t).2]
      exact congrArg (fun x : E3 =>
        (⟨x, W.framing (e (.inr (eK i))) t⟩ : TangentBundle (𝓡 3) E3)) (hK i t).1.symm
  have hsplit : W'.toFramedLink.image = K.toFramedLink.image ∪ L'.toFramedLink.image :=
    FramedLink.image_eq_union e' hb
  have hdL : ∀ c, Disjoint L'.toFramedLink.image (G.withLoops K.toFramedLink c hdK).1.image :=
    fun c => by
      rw [SpaceRibbonGraph.image_withLoops]
      exact (FramedLink.disjoint_image_parts (L := W'.toFramedLink) (L₁ := K.toFramedLink)
        (L₂ := L'.toFramedLink) e' hb).union_right
        (hW'.mono_left (hsplit ▸ subset_union_right))
  -- the values split
  let VK : (Fin K.numComponents → Fin r) → Fin K.numComponents → UnrolledWeightModule r :=
    fun k i => highestWeightModule r ((r : ℂ) - 1 - 2 * (k i : ℕ))
  let VL : (Fin L'.numComponents → Fin r) → Fin L'.numComponents → UnrolledWeightModule r :=
    fun k i => highestWeightModule r (α i + r - 1 - 2 * (k i : ℕ))
  have hrhs : ∀ k, (G.withLoops K.toFramedLink (VK k) hdK).valueWithLoops L'.toFramedLink
      (fun i => kirbyColour r (α i)) =
      ∑ l : Fin L'.numComponents → Fin r, (∏ i, modifiedDim r (α i + r - 1 - 2 * (l i : ℕ))) *
        ((G.withLoops K.toFramedLink (VK k) hdK).withLoops L'.toFramedLink (VL l) (hdL _)).value :=
    fun k => by
      simp only [SpaceRibbonGraph.valueWithLoops, dif_pos (hdL (VK k))]
      exact sum_piFinset_support_mul_eq (fun i => kirbyColour r (α i)) _ _
        (fun i => kirbyColour_eq_sum_fin (α i)) fun c =>
          ((G.withLoops K.toFramedLink (VK k) hdK).withLoops L'.toFramedLink c (hdL _)).value
  symm
  refine (Finset.sum_congr rfl fun k _ => congrArg (HMul.hMul _) (hrhs k)).trans ?_
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr e'.symm (Equiv.refl _))) _ _ ?_
  rintro ⟨k, l⟩
  set p : Fin W.numComponents → Fin r := fun c => Sum.elim k l (e' c) with hp
  have hpe : ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr e'.symm (Equiv.refl (Fin r)))) (k, l) = p := by
    funext c
    simp [hp, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow]
  rw [hpe]
  have hpl : ∀ i, a p (e (.inl i)) = α i + r - 1 - 2 * (l i : ℕ) := fun i => by
    simp [hal, hp, he'l]
  have hpr : ∀ i, a p (e (.inr (eK i))) = (r : ℂ) - 1 - 2 * (k i : ℕ) := fun i => by
    simp [har, hp, he'r]
  have hcol : (fun c => highestWeightModule r (a p c)) =
      fun c => Sum.elim (VK k) (VL l) (e' c) := funext fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · simp [he'l, hpl, VL]
    · obtain ⟨i, rfl⟩ := eK.surjective j
      simp [he'r, hpr, VK]
  have hval : (G.withLoops W.toFramedLink (fun c => highestWeightModule r (a p c)) hW).value =
      ((G.withLoops K.toFramedLink (VK k) hdK).withLoops L'.toFramedLink (VL l) (hdL _)).value :=
    (SpaceRibbonGraph.value_withLoops_eq_of_framingNumber_eq G W.toLink W.isFraming hv hfn _ hW
      hW').trans ((congrArg (fun c => (G.withLoops W'.toFramedLink c hW').value) hcol).trans
        (SpaceRibbonGraph.value_eq_value_of_isIsotopic
          (SpaceRibbonGraph.withLoops_withLoops_isIsotopic (L := W'.toFramedLink)
            (L₁ := K.toFramedLink) (L₂ := L'.toFramedLink) e' hb (VK k) (VL l) hW' hdK (hdL _))))
  rw [hval,
    ← Equiv.prod_comp eK fun j => (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a p (e (.inr j)) * b j))]
  simp only [hpl, hpr, VK]
  ring

/-- The value read along the first link, times the normalisation of the dual surgery of two
readings, is the weighted sum of the values read along the second beside the moved cores. -/
theorem ColouredTriple.sum_value_eq_of_dualSurgery (hsub : SpaceRibbonGraph.HasLoopPhases r)
    (hformula : ∀ P : SphereSurgery, P.HasFormula r) {X : ColouredTriple r} (hX : X.IsCompatible)
    {L L' : SpatialFramedLink} {τ₁ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ₁ : SphereThree → X.manifold.carrier}
    {σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ₁ : L.toLink.HasTubeFramings τ₁ L.framingNumber)
    (hpos : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (IsOpenTubeFamily.sphereTube τ₁))
    (hg₁ : L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁) (hR : X.IsReadBy L ψ₁ G g)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') (hR' : X.IsReadBy L' ψ' G' g')
    (P : SphereSurgery) (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents)
    (hcurve : ∀ i t, P.link.curve (e (.inl i)) t = L'.curve i t)
    (hfr : ∀ i, P.link.framingNumber (e (.inl i)) = L'.framingNumber i)
    (hcoreK : ∃ δ > 0, ∀ j p, P.core (e (.inr j)) p = toSphereThree (τ₁ j (p.1, squeeze δ p.2)))
    (hcore' : ∀ i t, P.core (e (.inl i)) (t, 0) ∉ L.toLink.sphereImage ∧
      P.core (e (.inl i)) (t, 0) ≠ SphereThree.northPole)
    (hext : ∀ q ∉ P.link.toLink.sphereImage, q ∉ L'.toLink.sphereImage ∧
      P.glue q ∉ L.toLink.sphereImage ∧ ψ₁ (P.glue q) = ψ' q)
    (hdP : Disjoint P.link.toLink.image G'.1.image)
    (hcP : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere)
    (hne : L.numComponents ≠ 0) (hne' : L'.numComponents ≠ 0)
    (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ))
    (b : Fin L.numComponents → ℂ) (hb : ∀ j, QuotientAddGroup.mk (b j + r - 1) = g j)
    (Ω' : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hΩ' : ∀ i, IsKirbyColour r (g' i) (Ω' i))
    (K : SpatialFramedLink) (eK : Fin K.numComponents ≃ Fin L.numComponents)
    (hK : ∀ i t, K.curve i t = P.link.curve (e (.inr (eK i))) t ∧
      K.framing i t = P.link.framing (e (.inr (eK i))) t)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hdK : Disjoint K.toFramedLink.image G'.1.image) :
    ∑ k : Fin K.numComponents → Fin r,
        (∏ i, (-1 : ℂ) ^ (r - 1) * r *
          qPow r (-(((r : ℂ) - 1 - 2 * (k i : ℕ)) * b (eK i)))) *
          (G'.withLoops K.toFramedLink
            (fun i => highestWeightModule r ((r : ℂ) - 1 - 2 * (k i : ℕ))) hdK).valueWithLoops
              L'.toFramedLink Ω' =
      P.normalisation r *
        (G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd).value := by
  choose α' hα' hmk hΩ using hΩ'
  obtain ⟨U, U₂, i₀, i₂, hU, hU₂, θ, z, n, hUn, hU₂n, hPU₂, hz, hθ, ⟨γU, hγU, hθU⟩, hzX, hkey⟩ :=
    exists_linkedFormula hformula hX hτ₁ hpos hg₁ hR hg' hR' P e hcurve hcoreK hcore' hext
      hdP hcP hne hgen b hb α' hα' hmk hd
  let R := G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd
  have hW : Disjoint P.link.toFramedLink.image G'.1.image := P.link.toFramedLink_image_eq ▸ hdP
  have hWU : ∀ u, Disjoint P.link.toFramedLink.image
      (G'.withLoops U₂.toFramedLink (fun _ => highestWeightModule r u) hU₂).1.image := fun u => by
    rw [SpaceRibbonGraph.image_withLoops]; exact hPU₂.union_right hW
  -- the colours of the cores in the limit
  let a : (Fin P.link.numComponents → Fin r) → Fin P.link.numComponents → ℂ :=
    fun k c => Sum.elim α' 0 (e.symm c) + r - 1 - 2 * (k c : ℕ)
  let w : (Fin P.link.numComponents → Fin r) → ℂ := fun k =>
    (∏ i, modifiedDim r (a k (e (.inl i)))) *
      ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a k (e (.inr j)) * b j))
  have hal : ∀ k i, a k (e (.inl i)) = α' i + r - 1 - 2 * (k (e (.inl i)) : ℕ) := fun k i => by
    simp [a]
  have har : ∀ k j, a k (e (.inr j)) = (r : ℂ) - 1 - 2 * (k (e (.inr j)) : ℕ) := fun k j => by
    simp [a]
  have haint : ∀ k i (m : ℤ), a k (e (.inl i)) ≠ m := fun k i m => by
    rw [hal]; exact add_sub_two_mul_ne_intCast (hα' i) _ m
  have hproj : R.HasProjectiveStrand := by
    refine SpaceRibbonGraph.hasProjectiveStrand_withLoops_loop (A := L.toFramedLink) _ hd
      ⟨0, Nat.pos_of_ne_zero hne⟩ (projective_highestWeightModule fun m hm =>
        hgen ⟨0, Nat.pos_of_ne_zero hne⟩ (m + r - 1)
          ((hb _).symm.trans (congrArg QuotientAddGroup.mk ?_)))
    push_cast
    exact congrArg (fun x : ℂ => x + r - 1) hm
  -- the formula at a colour of integral degree
  have hlim : ∀ u₀ : ℂ,
      (QuotientAddGroup.mk (u₀ + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 →
      ∑ k, w k * ((G'.withLoops U₂.toFramedLink (fun _ => highestWeightModule r u₀) hU₂).withLoops
          P.link.toFramedLink (fun c => highestWeightModule r (a k c)) (hWU u₀)).value =
        P.normalisation r *
          (R.withLoops U.toFramedLink (fun _ => highestWeightModule r u₀) hU).value := by
    intro u₀ hu₀
    let au : ℂ → (Fin P.link.numComponents → Fin r) → Fin P.link.numComponents → ℂ :=
      fun u k c => Sum.elim α' 0 (e.symm c) + n c * (u - u₀) + r - 1 - 2 * (k c : ℕ)
    have hau : au u₀ = a := by funext k c; simp [au, a]
    have hL := tendsto_finsetSum (Finset.univ : Finset (Fin P.link.numComponents → Fin r))
      fun k _ => continuousAt_weighted (L' := L'.toFramedLink) (U := U₂.toFramedLink)
        (W := P.link.toFramedLink) (n := L.numComponents) e (Nat.pos_of_ne_zero hne') G' hU₂
        hPU₂ hWU b (fun u => au u k) (u₀ := u₀) (fun c => by fun_prop)
        (fun i m => by show au u₀ k (e (.inl i)) ≠ m; rw [hau]; exact haint k i m)
    have hR : ContinuousAt (fun u => P.normalisation r *
        (R.withLoops U.toFramedLink (fun _ => highestWeightModule r u) hU).value) u₀ :=
      continuousAt_const.mul ((R.continuousAt_value_withLoops U.toFramedLink hU (fun _ => u₀)
        (.inl hproj)).comp (f := fun u _ => u) (continuous_pi fun _ => continuous_id).continuousAt)
    have h := tendsto_nhds_unique_of_eventuallyEq (hL.mono_left nhdsWithin_le_nhds)
      (hR.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ)))
      ((hkey u₀ hu₀ hWU).mono fun u hu => hu (au u) fun k c => rfl)
    simp only [hau] at h
    exact h
  -- the two colours differ by the phase
  have hsubk : ∀ k, ((G'.withLoops U₂.toFramedLink
        (fun _ => highestWeightModule r ((r : ℂ) - 1)) hU₂).withLoops P.link.toFramedLink
          (fun c => highestWeightModule r (a k c)) (hWU _)).value -
      ((G'.withLoops U₂.toFramedLink
        (fun _ => highestWeightModule r ((r : ℂ) + 1)) hU₂).withLoops P.link.toFramedLink
          (fun c => highestWeightModule r (a k c)) (hWU _)).value =
      (1 - Complex.exp (2 * π * Complex.I * z)) *
        (G'.withLoops P.link.toFramedLink (fun c => highestWeightModule r (a k c)) hW).value := by
    intro k
    let B := G'.withLoops P.link.toFramedLink (fun c => highestWeightModule r (a k c)) hW
    have hUB : Disjoint U₂.toFramedLink.image B.1.image := by
      rw [SpaceRibbonGraph.image_withLoops]; exact hPU₂.symm.union_right hU₂
    rw [SpaceRibbonGraph.value_withLoops_withLoops_comm hPU₂ _ _ hW hU₂ (hWU _) hUB,
      SpaceRibbonGraph.value_withLoops_withLoops_comm hPU₂ _ _ hW hU₂ (hWU _) hUB]
    obtain ⟨θk, hθk, hθkval⟩ := exists_class_dualLink hX hg' hR' P.link K e eK hcurve
      (fun i t => (hK i t).1) (fun c => highestWeightModule r (a k c))
      (fun i => weightDegree_highestWeightModule_iff.2 (by
        rw [hal, ← hmk]
        exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
          ⟨(r : ℤ) - 1 - (k (e (.inl i)) : ℕ), by rw [zsmul_eq_mul]; push_cast; ring⟩)))
      (fun j => weightDegree_highestWeightModule_iff.2 (by
        rw [har]
        exact ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2
          ⟨(r : ℤ) - 1 - (k (e (.inr j)) : ℕ), by rw [zsmul_eq_mul]; push_cast; ring⟩)).symm))
      hW
    have hmem : ∀ t, toSphereThree (U₂.curve i₂ t) ∈ B.inSphere.imageᶜ := fun t h => by
      replace h := (G'.image_inSphere_withLoops P.link _ hW).subset h
      rw [toSphereThree_injective.mem_set_image, ← P.link.toFramedLink_image_eq] at h
      refine disjoint_left.1 hUB
        (U₂.toFramedLink_image_eq.symm.subset (mem_iUnion.2 ⟨i₂, t, rfl⟩)) ?_
      rwa [SpaceRibbonGraph.image_withLoops]
    obtain ⟨γ, hγ⟩ := exists_circleLoop (f := fun t => toSphereThree (U₂.curve i₂ t))
      (continuous_toSphereThree.comp (U₂.smooth i₂).continuous)
      (fun t => congrArg toSphereThree (U₂.periodic i₂ t)) hmem
    obtain ⟨j', hj'⟩ := exists_exteriorMap hg' hR'.disjoint hR'.carried
    have hmem' : ∀ t, U₂.curve i₂ t ∈ (L'.toLink.image ∪ G'.1.image)ᶜ := fun t h => by
      have h2 : U₂.curve i₂ t ∈ U₂.toFramedLink.image :=
        U₂.toFramedLink_image_eq.symm ▸ mem_iUnion.2 ⟨i₂, t, rfl⟩
      refine h.elim (fun h => ?_) (disjoint_left.1 hU₂ h2)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact disjoint_right.1 hPU₂ h2 (P.link.toFramedLink_image_eq.symm ▸
        mem_iUnion.2 ⟨e (.inl i), s, (hcurve i s).trans hs⟩)
    obtain ⟨γs, hγs⟩ := exists_circleLoop (U₂.smooth i₂).continuous (U₂.periodic i₂) hmem'
    refine hsub B (SpaceRibbonGraph.hasProjectiveStrand_withLoops_loop (A := P.link.toFramedLink)
      _ hW (e (.inl ⟨0, Nat.pos_of_ne_zero hne'⟩)) (projective_highestWeightModule (haint k _)))
      θk hθk U₂ hU₂n hUB i₂ γ hγ z ((hθkval γ (j'.comp γs) fun w => ?_).trans
        (hzX _ fun t => by rw [ContinuousMap.comp_apply, hj', hγs]))
    obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    rw [show x = 2 * π * (x / (2 * π)) by field_simp, ContinuousMap.comp_apply, hj', hγs]
    exact congrArg ψ' (hγ _).symm
  have hR := hsub R hproj θ hθ U hUn hU i₀ γU hγU z hθU
  have h0 : ∀ m : ℤ, (QuotientAddGroup.mk ((2 * m : ℤ) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := fun m =>
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [zsmul_eq_mul]; push_cast; ring⟩)
  have h₁ := hlim ((r : ℂ) - 1) (by rw [← h0 ((r : ℤ) - 1)]; congr 1; push_cast; ring)
  have h₂ := hlim ((r : ℂ) + 1) (by rw [← h0 r]; congr 1; push_cast; ring)
  have hfac : 1 - Complex.exp (2 * π * Complex.I * z) ≠ 0 := fun h => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    exact hz m (mul_left_cancel₀ Complex.two_pi_I_ne_zero (hm.trans (mul_comm _ _)))
  have hmain : ∑ k, w k *
      (G'.withLoops P.link.toFramedLink (fun c => highestWeightModule r (a k c)) hW).value =
        P.normalisation r * R.value := by
    refine mul_left_cancel₀ hfac ?_
    rw [Finset.mul_sum, ← mul_left_comm, ← hR, mul_sub, ← h₁, ← h₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, ← hsubk k]
    ring
  rw [← hmain, show Ω' = fun i => kirbyColour r (α' i) from funext hΩ]
  exact (sum_split_eq P.link L' K e eK hcurve hfr hK G' hW hdK b α' a hal har).symm

end Canon

end
