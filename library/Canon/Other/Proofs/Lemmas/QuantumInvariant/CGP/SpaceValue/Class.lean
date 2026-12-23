import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ClassErase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion

/-!
# Classes on the complement of a link and a graph

The class of a triple read from a surgery gives a compatible class on the complement in the
sphere of the link and the graph, which vanishes on the small parallels of the link. A compatible
class extends over a loop added with a colour of any degree by the linking numbers with it.

## Main results

* `Canon.ColouredTriple.IsReadBy.omega_parallel_eq_zero`
* `Canon.SpaceRibbonGraph.exists_class_withLoops`
* `Canon.SpaceRibbonGraph.exists_class_addLoop`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A copy of space about a curve in space is one about its image in the sphere. -/
theorem IsMeridianChart.toSphere {K : Set E3} {a : ℝ → E3} {φ : E3 → E3} {s : ℝ → ℝ}
    (h : IsMeridianChart (standardOrientation 3) K a φ s) :
    IsMeridianChart (ManifoldOrientation.sphere 3) (toSphereThree '' K) (toSphereThree ∘ a)
      (toSphereThree ∘ φ) s where
  localDiffeomorph x := IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := SphereThree)
    (h.localDiffeomorph x) (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  injective := toSphereThree_injective.comp h.injective
  oriented := IsOrientationPreserving.comp preservesOrientationAt_toSphereThree h.oriented
    (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt (by simp))
    fun y => (h.localDiffeomorph y).mdifferentiableAt (by simp)
  mem_iff x := toSphereThree_injective.mem_set_image.trans (h.mem_iff x)
  strictMono := h.strictMono
  continuous_param := h.continuous_param
  axis z := congrArg toSphereThree (h.axis z)

section Restrict

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K C : Set M} {a : ℝ → M} {D : Set ℝ} {γ : C(Circle, ↥Kᶜ)}

/-- A meridian bounds off the part of the set that misses its piece. -/
theorem IsMeridianLoop.loopHomologyClass_eq_zero (h : IsMeridianLoop o K a D γ) (hCK : C ⊆ K)
    (ha : ∀ t ∈ D, a t ∉ C) (f : C(↥Kᶜ, ↥Cᶜ)) (hf : ∀ x, (f x : M) = x) :
    loopHomologyClass (f.comp γ) = 0 := by
  obtain ⟨φ, h1, -, -, h4, ⟨s, -, -, hsa⟩, h6⟩ := h
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun x =>
    (h1 x).contMDiffAt.continuousAt
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  have hC : ∀ x, φ x ∈ Cᶜ := fun x hx => by
    obtain ⟨h0, h1⟩ := (h4 x).1 (hCK hx)
    rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [h0, h1], (hsa _).2] at hx
    exact ha _ (hsa _).1 hx
  refine loopHomologyClass_eq_zero_of_homotopic_const (c := ⟨φ 0, hC 0⟩) ⟨{
    toFun := fun q => ⟨φ ((1 - (q.1 : ℝ)) • p q.2), hC _⟩
    continuous_toFun := (hφ.comp (Continuous.smul (f := fun q : unitInterval × Circle =>
      1 - (q.1 : ℝ)) (by fun_prop) (hp.comp continuous_snd))).subtype_mk _
    map_zero_left := fun w => Subtype.ext (by simp [hf, h6, p])
    map_one_left := fun w => Subtype.ext (by simp) }⟩

end Restrict

variable {r : ℕ} [r.AtLeastTwo]

/-- The class of a triple read from space vanishes on the small parallels of the link. -/
theorem ColouredTriple.IsReadBy.omega_parallel_eq_zero {X : ColouredTriple r}
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (i : Fin L.numComponents) : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, ∀ γ : C(Circle, ↥X.graph.imageᶜ),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) =
        ψ (toSphereThree (τ i (t, (ρ : ℝ))))) → X.omega (loopHomologyClass γ) = 0 := by
  have := hg.t2Space
  have hσ : Continuous fun w : ℂ => σ i (0, w) :=
    (continuous_iff_continuousAt.2 fun p =>
      (hg.solid_localDiffeomorph i p).contMDiffAt.continuousAt).comp
        (continuous_const.prodMk continuous_id)
  have h0 : σ i (0, 0) ∉ X.graph.image := by
    rw [← hR.carried.image_eq]
    rintro ⟨x, hx, e⟩
    exact hg.core_notMem i 0 ⟨_, fun ⟨y, hy, hye⟩ =>
      disjoint_left.1 hR.disjoint hy (toSphereThree_injective hye ▸ hx), e⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (X.graph.isCompact_image.isClosed.isOpen_compl.preimage hσ) 0 h0
  refine ⟨δ, hδ, fun ρ hρ γ hγ => ?_⟩
  have hglue : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) =
      σ i (0, (ρ : ℂ) * unitPoint t) := fun t => by
    rw [hγ, hg.gluing i 0 t ρ hρ.1]
    simp [unitPoint]
  have hin : ∀ (s : unitInterval) (w : Circle),
      σ i (0, (((1 - (s : ℝ)) * ρ : ℝ) : ℂ) * w) ∈ X.graph.imageᶜ := fun s w => by
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by linarith [s.2.2]) hρ.1.le)]
    exact (mul_le_of_le_one_left hρ.1.le (by linarith [s.2.1])).trans_lt hρ.2
  rw [loopHomologyClass_eq_zero_of_homotopic_const (γ := γ) (c := ⟨σ i (0, 0), h0⟩) ⟨{
    toFun := fun q => ⟨_, hin q.1 q.2⟩
    continuous_toFun := (hσ.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun w => Subtype.ext (by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
        ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
      simp [hglue, unitPoint])
    map_one_left := fun w => Subtype.ext (by simp) }⟩, map_zero]

/-- A meridian in the sphere of a strand of the graph, beside the link, is carried to a meridian
of a strand of the triple of the same colour, in a copy of space that avoids the new cores. -/
theorem ColouredTriple.IsReadBy.exists_meridian_carried {X : ColouredTriple r}
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) {K : Set SphereThree}
    (hK : K = toSphereThree '' (L.toLink.image ∪ G.1.image)) {e₀ : G.1.Strand}
    {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K
      (fun t => toSphereThree (G.1.curve e₀ t)) (G.1.domain e₀) γ) :
    ∃ (e : X.graph.Strand) (φ : E3 → X.manifold.carrier),
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      (∀ x, φ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∀ i t, σ i (t, 0) ∉ range φ) ∧
      X.graph.strandColour e = G.1.strandColour e₀ ∧
      ∀ γ' : C(Circle, ↥X.graph.imageᶜ), (∀ w, (γ' w : X.manifold.carrier) = ψ (γ w)) →
        IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e)
          γ' ∧
          ∀ w : Circle, (γ' w : X.manifold.carrier) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0] := by
  have hX' : X.graph.image = ψ '' (toSphereThree '' G.1.image) := by
    rw [← hR.carried.image_eq, image_image]
    rfl
  have hGL : ∀ x ∈ G.1.image, toSphereThree x ∉ L.toLink.sphereImage := fun x hx hx' =>
    disjoint_left.1 hR.disjoint (toSphereThree_injective.mem_set_image.1 hx') hx
  obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩ := hγ
  have hG : ∀ x, x 0 = 0 ∧ x 1 = 0 → φ x ∈ toSphereThree '' G.1.image := fun x hx => by
    rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [hx.1, hx.2], (hsa _).2]
    exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨e₀, _, (hsa _).1, rfl⟩))
  have hoffφ : ∀ x, φ x ∉ L.toLink.sphereImage := fun x hx => by
    obtain ⟨y, hy, e⟩ := hG x ((h4 x).1 (hK ▸ image_mono subset_union_left hx))
    exact hGL y hy (e ▸ hx)
  obtain ⟨eL, eE, eC, hcL, hcE, -, -, hloop, hedge⟩ := id hR.carried
  obtain ⟨e₁, ρ, hρ, hρc, hcarry, hcol₁⟩ : ∃ (e₁ : X.graph.Strand) (ρ : ℝ → ℝ),
      StrictMono ρ ∧ Continuous ρ ∧ (∀ t ∈ G.1.domain e₀, ρ t ∈ X.graph.domain e₁ ∧
        ψ (toSphereThree (G.1.curve e₀ t)) = X.graph.curve e₁ (ρ t)) ∧
      X.graph.strandColour e₁ = G.1.strandColour e₀ := by
    rcases e₀ with j | j
    · obtain ⟨h, F, ⟨hf, -⟩, -⟩ := hloop j
      exact ⟨.inl (eL j), h.toFun, strictMono_of_deriv_pos h.deriv_pos, h.smooth.continuous,
        fun t ht => ⟨mem_univ _, hf t ht⟩, hcL j⟩
    · obtain ⟨h, F, hf, -⟩ := hedge j
      exact ⟨.inr (eE j), h.toFun, strictMono_of_deriv_pos h.deriv_pos, h.smooth.continuous,
        fun t ht => ⟨h.mem_Icc ht, hf t ht⟩, hcE j⟩
  have hmem : ∀ x, ψ (φ x) ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [hX']
    refine ⟨?_, fun h => mem_image_of_mem ψ (hG x h)⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
    refine (h4 x).1 (hK ▸ ?_)
    rw [← hg.exterior_injective (hGL y hy) (hoffφ x) e]
    exact mem_image_of_mem _ (Or.inr hy)
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ φ) x := fun x =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := X.manifold.carrier) (h1 x)
      (hg.exterior_localDiffeomorph _ (hoffφ x))
  have hinj : Injective (ψ ∘ φ) := fun x y e => h2 (hg.exterior_injective (hoffφ x) (hoffφ y) e)
  refine ⟨e₁, ψ ∘ φ, hloc, hinj, hmem, ?_, hcol₁, fun γ' hγ' =>
    ⟨⟨ψ ∘ φ, hloc, hinj, fun x => ?_, hmem, ⟨ρ ∘ s, hρ.comp hs, hρc.comp hsc, fun z => ?_⟩,
      fun w => (hγ' w).trans (congrArg ψ (h6 w))⟩, fun w => (hγ' w).trans (congrArg ψ (h6 w))⟩⟩
  · rintro i t ⟨x, hx⟩
    exact hg.core_notMem i t ⟨_, hoffφ x, hx⟩
  · exact PreservesOrientationAt.comp
      (hg.preservesOrientationAt_exterior (hoffφ x) L.toLink.isClosed_sphereImage) (h3 x)
      ((hg.exterior_localDiffeomorph _ (hoffφ x)).mdifferentiableAt (by simp))
      ((h1 x).mdifferentiableAt (by simp))
  · refine ⟨(hcarry _ (hsa z).1).1, ?_⟩
    show ψ (φ _) = _
    rw [(hsa z).2]
    exact (hcarry _ (hsa z).1).2

namespace SpaceRibbonGraph

/-- The strands of a graph with loops are the loops and those of the graph. -/
lemma strand_withLoops_cases (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (e : (G.withLoops L c hd).inSphere.Strand) :
    (∃ i, (G.withLoops L c hd).inSphere.curve e = (fun t => toSphereThree (L.band i t).proj) ∧
        (G.withLoops L c hd).inSphere.domain e = univ ∧
        (G.withLoops L c hd).inSphere.strandColour e = c i) ∨
      ∃ e₀ : G.1.Strand,
        (G.withLoops L c hd).inSphere.curve e = (fun t => toSphereThree (G.1.curve e₀ t)) ∧
        (G.withLoops L c hd).inSphere.domain e = G.1.domain e₀ ∧
        (G.withLoops L c hd).inSphere.strandColour e = G.1.strandColour e₀ := by
  rcases e with j | j
  · change Fin (L.numComponents + G.1.numLoops) at j
    induction j using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i, funext fun t => ?_, rfl, ?_⟩
      · show toSphereThree ((Fin.append L.band G.1.loop (Fin.castAdd G.1.numLoops i)) t).proj = _
        erw [Fin.append_left]
      · show Fin.append c G.1.loopColour (Fin.castAdd G.1.numLoops i) = _
        erw [Fin.append_left]
    | right i =>
      refine Or.inr ⟨.inl i, funext fun t => ?_, rfl, ?_⟩
      · show toSphereThree ((Fin.append L.band G.1.loop (Fin.natAdd L.numComponents i)) t).proj = _
        erw [Fin.append_right]
        rfl
      · show Fin.append c G.1.loopColour (Fin.natAdd L.numComponents i) = _
        erw [Fin.append_right]
        rfl
  · change Fin (0 + G.1.numEdges) at j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact j.elim0
    refine Or.inr ⟨.inr j, funext fun t => ?_, rfl, ?_⟩
    · show toSphereThree ((Sum.elim
        (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c).1.edge
        G.1.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) t).proj = _
      erw [Equiv.symm_apply_apply]
      rfl
    · show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
      erw [Equiv.symm_apply_apply]
      rfl

/-- In the sphere a graph with loops covers the images of the link and of the graph. -/
lemma image_inSphere_withLoops (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    (G.withLoops L.toFramedLink c hd).inSphere.image =
      toSphereThree '' (L.toLink.image ∪ G.1.image) := by
  refine (EmbeddedRibbonGraph.image_map ..).trans (congrArg (toSphereThree '' ·) ?_)
  rw [← L.toFramedLink_image_eq]
  exact image_withLoops c hd

/-- A meridian in the sphere of a loop added to a graph has the class of one from space. -/
lemma exists_meridian_loop (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (hτ : L.toLink.IsOpenTubeFamily τ)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.toFramedLink.image G.1.image) (i : Fin L.numComponents)
    {γ : C(Circle, ↥(G.withLoops L.toFramedLink c hd).inSphere.imageᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3)
      (G.withLoops L.toFramedLink c hd).inSphere.image
      (fun t => toSphereThree (L.curve i t)) univ γ) :
    ∃ (μ : C(Circle, ↥(L.toLink.image ∪ G.1.image)ᶜ))
      (δ : C(Circle, ↥(G.withLoops L.toFramedLink c hd).inSphere.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ G.1.image) (L.curve i) univ μ ∧
      (∀ w, (δ w : SphereThree) = toSphereThree (μ w)) ∧
      IsMeridianLoop (ManifoldOrientation.sphere 3)
        (G.withLoops L.toFramedLink c hd).inSphere.image
        (fun t => toSphereThree (L.curve i t)) univ δ ∧
      loopHomologyClass γ = loopHomologyClass δ := by
  have himg := image_inSphere_withLoops G L c hd
  have hdis : Disjoint L.toLink.image G.1.image := L.toFramedLink_image_eq ▸ hd
  have hC := G.1.isCompact_image.isClosed
  obtain ⟨φ, s, hch, -⟩ := hτ.exists_isMeridianChart hC hdis i 0
  obtain ⟨μ, hμ, hμw⟩ := hch.exists_loop
  have hch' : IsMeridianChart (ManifoldOrientation.sphere 3)
      (G.withLoops L.toFramedLink c hd).inSphere.image (fun t => toSphereThree (L.curve i t))
      (toSphereThree ∘ φ) s := himg ▸ hch.toSphere
  obtain ⟨δ, hδ, hδw⟩ := hch'.exists_loop
  refine ⟨μ, δ, hμ, fun w => (hδw w).trans (congrArg toSphereThree (hμw w).symm), hδ, ?_⟩
  refine IsMeridianLoop.loopHomologyClass_eq
    (fun t t' e => (L.toLink.eq_imp i i t t' (toSphereThree_injective e)).2) (fun t => ?_) hγ hδ
  obtain ⟨φ', s', h', hs'⟩ := hτ.exists_isMeridianChart hC hdis i t
  exact ⟨toSphereThree ∘ φ', s', himg ▸ h'.toSphere, hs'⟩

/-- The class of a triple read from space is a compatible class on the complement of the link and
the graph, the components of the link coloured in its degrees. -/
theorem exists_class_withLoops {X : ColouredTriple r} (hX : X.IsCompatible) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hc : ∀ i, weightDegree (g i) (c i))
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    ∃ θ, ((G.withLoops L.toFramedLink c hd).sphereTriple θ).IsCompatible ∧
      ∀ (γ : C(Circle, ↥(G.withLoops L.toFramedLink c hd).inSphere.imageᶜ))
        (γ' : C(Circle, ↥X.graph.imageᶜ)), (∀ w, (γ' w : X.manifold.carrier) = ψ (γ w)) →
        θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ') := by
  set W := G.withLoops L.toFramedLink c hd
  have himg : W.inSphere.image = toSphereThree '' (L.toLink.image ∪ G.1.image) :=
    image_inSphere_withLoops G L c hd
  have hX' : X.graph.image = ψ '' (toSphereThree '' G.1.image) := by
    rw [← hR.carried.image_eq, image_image]
    rfl
  have hGL : ∀ x ∈ G.1.image, toSphereThree x ∉ L.toLink.sphereImage := fun x hx hx' =>
    disjoint_left.1 hR.disjoint (toSphereThree_injective.mem_set_image.1 hx') hx
  have hoff : ∀ {y}, y ∉ W.inSphere.image → y ∉ L.toLink.sphereImage := fun {y} hy h =>
    hy (himg ▸ image_mono subset_union_left h)
  have hmem : ∀ {y}, y ∉ L.toLink.sphereImage →
      (ψ y ∈ X.graph.image ↔ y ∈ toSphereThree '' G.1.image) := fun {y} hy => by
    rw [hX']
    refine ⟨?_, mem_image_of_mem ψ⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    rw [← hg.exterior_injective (hGL x hx) hy e]
    exact mem_image_of_mem _ hx
  let J : C(↥W.inSphere.imageᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun y => ⟨ψ y, fun h => y.2 (himg.symm.subset (image_mono subset_union_right
        ((hmem (hoff y.2)).1 h)))⟩,
      (continuous_iff_continuousAt.2 fun y =>
        (hg.exterior_localDiffeomorph _ (hoff y.2)).contMDiffAt.continuousAt.comp
          continuous_subtype_val.continuousAt).subtype_mk _⟩
  refine ⟨X.omega.comp (singularHomologyMap 1 J), fun e γ hγ => ?_, fun γ γ' h => ?_⟩
  swap
  · rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
      show J.comp γ = γ' from ContinuousMap.ext fun w => Subtype.ext (h w).symm]
  let γ₁ : C(Circle, ↥W.inSphere.imageᶜ) := γ
  show weightDegree (X.omega (singularHomologyMap 1 J (loopHomologyClass γ₁)))
    (W.inSphere.strandColour e)
  have hγ₁ : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
      (W.inSphere.curve e) (W.inSphere.domain e) γ₁ := hγ
  rcases strand_withLoops_cases G L.toFramedLink c hd e with
    ⟨i, hcur, hdom, hcol⟩ | ⟨e₀, hcur, hdom, hcol⟩
  · rw [hcol]
    rw [hcur, hdom] at hγ₁
    obtain ⟨μ, δ, hμ, hδ, -, heq⟩ := exists_meridian_loop G L hg.tubes c hd i hγ₁
    rw [heq, singularHomologyMap_loopHomologyClass,
      ← hR.degree i μ (J.comp δ) hμ fun w => congrArg ψ (hδ w)]
    exact hc i
  · rw [hcol, singularHomologyMap_loopHomologyClass]
    rw [hcur, hdom] at hγ₁
    obtain ⟨e₁, φ, -, -, -, -, hcol₁, hm⟩ := hR.exists_meridian_carried hg himg hγ₁
    rw [← hcol₁]
    exact hX e₁ _ (hm (J.comp γ₁) fun w => rfl).1

/-- A compatible class extends over a loop added to the graph, by the linking numbers with it
times the degree of its colour. -/
theorem exists_class_addLoop (G : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (G.sphereTriple θ).IsCompatible) (U : SpatialFramedLink) (hU : U.numComponents = 1)
    (hd : Disjoint U.toFramedLink.image G.1.image) (V : UnrolledWeightModule r) (v : ℂ)
    (hV : weightDegree (QuotientAddGroup.mk v) V) :
    ∃ θ', ((G.withLoops U.toFramedLink (fun _ => V) hd).sphereTriple θ').IsCompatible ∧
      ∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥(G.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ))
        (γ' : C(Circle, ↥G.inSphere.imageᶜ)) (i : Fin U.numComponents)
        (h : AreDisjointLoops γ₀ (U.curve i)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
        (∀ w, (γ' w : SphereThree) = γ w) →
        θ' (loopHomologyClass γ) =
          θ (loopHomologyClass γ') + Canon.linkingNumber h • QuotientAddGroup.mk v := by
  let i₀ : Fin U.numComponents := ⟨0, by omega⟩
  have hi : ∀ i : Fin U.numComponents, i = i₀ := fun i => Fin.ext (by omega)
  obtain ⟨τ, hτ⟩ := U.exists_hasTubeFramings
  obtain ⟨χ, hχ⟩ := U.toLink.exists_hom_linkingNumber i₀
  set W := G.withLoops U.toFramedLink (fun _ => V) hd
  have himg : W.inSphere.image = toSphereThree '' (U.toLink.image ∪ G.1.image) :=
    image_inSphere_withLoops G U _ hd
  have hGimg : G.inSphere.image = toSphereThree '' G.1.image := EmbeddedRibbonGraph.image_map ..
  have hdis : Disjoint U.toLink.image G.1.image := U.toFramedLink_image_eq ▸ hd
  have hGW : G.inSphere.image ⊆ W.inSphere.image := by
    rw [himg, hGimg]; exact image_mono subset_union_right
  have hUW : U.toLink.sphereImage ⊆ W.inSphere.image := by
    rw [himg]; exact image_mono subset_union_left
  let fG : C(↥W.inSphere.imageᶜ, ↥G.inSphere.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hGW)
  let fU : C(↥W.inSphere.imageᶜ, ↥(U.toLink.sphereImage)ᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hUW)
  let A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
  let a : A := QuotientAddGroup.mk v
  let θ' : singularHomology 1 ↥W.inSphere.imageᶜ →+ A :=
    θ.comp (singularHomologyMap 1 fG) +
      (zmultiplesHom A a).comp (χ.comp (singularHomologyMap 1 fU))
  have hval : ∀ γ : C(Circle, ↥W.inSphere.imageᶜ), θ' (loopHomologyClass γ) =
      θ (loopHomologyClass (fG.comp γ)) + χ (loopHomologyClass (fU.comp γ)) • a := fun γ => by
    show θ (singularHomologyMap 1 fG _) + χ (singularHomologyMap 1 fU _) • a = _
    rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass]
  refine ⟨θ', fun e γ hγ => ?_, fun γ₀ γ γ' i h hγ hγ' => ?_⟩
  · let γ₁ : C(Circle, ↥W.inSphere.imageᶜ) := γ
    show weightDegree (θ' (loopHomologyClass γ₁)) (W.inSphere.strandColour e)
    have hγ₁ : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
        (W.inSphere.curve e) (W.inSphere.domain e) γ₁ := hγ
    rcases strand_withLoops_cases G U.toFramedLink (fun _ => V) hd e with
      ⟨i, hcur, hdom, hcol⟩ | ⟨e₀, hcur, hdom, hcol⟩
    · rw [hcol]
      rw [hcur, hdom] at hγ₁
      obtain ⟨μ, δ, hμ, hδ, hδm, heq⟩ := exists_meridian_loop G U hτ.1 _ hd i hγ₁
      obtain rfl := hi i
      rw [heq, hval, hδm.loopHomologyClass_eq_zero hGW (fun t _ h => ?_) fG fun _ => rfl,
        map_zero, zero_add]
      swap
      · rw [hGimg, toSphereThree_injective.mem_set_image] at h
        exact disjoint_left.1 hdis (mem_iUnion.2 ⟨_, t, rfl⟩) h
      let μU : C(Circle, ↥U.toLink.complement) :=
        (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)).comp μ
      have hμU : IsMeridianLoop (standardOrientation 3) U.toLink.image (U.curve i₀) univ μU :=
        hμ.restrict subset_union_left (fun t _ => mem_iUnion.2 ⟨i₀, t, rfl⟩) _ fun _ => rfl
      have hdl := U.toLink.areDisjointLoops_of_isMeridianLoop hμU i₀
      have e1 : χ (loopHomologyClass (fU.comp δ)) = 1 := by
        rw [show fU.comp δ = U.toLink.complementMap.comp μU from
          ContinuousMap.ext fun w => Subtype.ext (hδ w), hχ μU _ hdl fun t => rfl,
          Link.linkingNumber_isMeridianLoop hμU i₀ hdl, if_pos rfl]
      rw [e1, one_smul]
      exact hV
    · rw [hcol]
      rw [hcur, hdom] at hγ₁
      have hpiece : ∀ t ∈ G.1.domain e₀, G.1.curve e₀ t ∈ G.1.image := fun t ht =>
        Or.inl (mem_iUnion.2 ⟨e₀, t, ht, rfl⟩)
      rw [hval, hγ₁.loopHomologyClass_eq_zero hUW (fun t ht h => ?_) fU fun _ => rfl, map_zero,
        zero_zsmul, add_zero]
      swap
      · exact disjoint_left.1 hdis (toSphereThree_injective.mem_set_image.1 h) (hpiece t ht)
      have key := hγ₁.restrict hGW
        (fun t ht => hGimg ▸ mem_image_of_mem toSphereThree (hpiece t ht)) fG fun _ => rfl
      have hc₀ : G.inSphere.curve e₀ = fun t => toSphereThree (G.1.curve e₀ t) := by
        funext t; rcases e₀ with j | j <;> rfl
      exact hθ e₀ (fG.comp γ₁) (show IsMeridianLoop (ManifoldOrientation.sphere 3)
        G.inSphere.image (G.inSphere.curve e₀) (G.inSphere.domain e₀) (fG.comp γ₁) from
          hc₀ ▸ key)
  · obtain rfl := hi i
    have hU0 : ∀ w, ∃ x, x ∈ U.toLink.complement ∧ toSphereThree x = (γ w : SphereThree) :=
      fun w => by
        obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
          ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
        refine ⟨γ₀ t, fun hx => (γ (Circle.exp (2 * π * t))).2 (hUW ?_), (hγ t).symm⟩
        rw [hγ]
        exact mem_image_of_mem _ hx
    have hne : ∀ w, (γ w : SphereThree) ≠ SphereThree.northPole := fun w => by
      obtain ⟨x, -, e⟩ := hU0 w
      exact e ▸ toSphereThree_ne_northPole x
    have hofS : ∀ w, ofSphereThree (γ w : SphereThree) ∈ U.toLink.complement := fun w => by
      obtain ⟨x, hx, e⟩ := hU0 w
      rwa [← e, ofSphereThree_toSphereThree]
    let γU : C(Circle, ↥U.toLink.complement) := ⟨fun w => ⟨_, hofS w⟩,
      (continuousOn_ofSphereThree.comp_continuous (continuous_subtype_val.comp γ.continuous)
        hne).subtype_mk hofS⟩
    rw [hval, show fG.comp γ = γ' from ContinuousMap.ext fun w => Subtype.ext (hγ' w).symm,
      show fU.comp γ = U.toLink.complementMap.comp γU from ContinuousMap.ext fun w =>
        Subtype.ext (toSphereThree_ofSphereThree (hne w)).symm,
      hχ γU γ₀ h fun t => by
        show ofSphereThree (γ _ : SphereThree) = _
        rw [hγ, ofSphereThree_toSphereThree]]

end SpaceRibbonGraph

end Canon

end
