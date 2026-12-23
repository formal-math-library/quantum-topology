import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.DualInertia
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback

/-!
# The dual surgery of two readings of a coloured triple

Let one coloured triple be read from space along two links. Once the cores of the surgery on the
first are moved off the second, the second link and these cores present the sphere, and the
graph of the second reading becomes that of the first.

## Main results

* `Canon.ColouredTriple.exists_dualSurgery`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule Link SphereThree
open Link.IsOpenTubeFamily (sphereTube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {L L' : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → X.manifold.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
  {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- The new cores and the point over the added point are off the graph that is read. -/
lemma IsReadBy.notMem_graph (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) :
    ψ northPole ∉ X.graph.image ∧ ∀ i t, σ i (t, 0) ∉ X.graph.image := by
  have hoff : ∀ x ∈ G.1.image, toSphereThree x ∉ L.toLink.sphereImage := fun x hx hm =>
    disjoint_right.1 hR.disjoint hx (toSphereThree_injective.mem_set_image.1 hm)
  rw [← hR.carried.image_eq]
  refine ⟨fun ⟨x, hx, e⟩ => toSphereThree_ne_northPole x
    (hg.exterior_injective (hoff x hx) L.toLink.northPole_notMem_sphereImage e), ?_⟩
  rintro i t ⟨x, hx, e⟩
  exact hg.core_notMem i t ⟨_, hoff x hx, e⟩

/-- An isotopy away from the graph does not change how it is read. -/
lemma IsReadBy.comp_isIsotopicToIdIn (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    {D : X.manifold.carrier → X.manifold.carrier}
    (hD : IsIsotopicToIdIn (𝓡 3) X.graph.imageᶜ D) : X.IsReadBy L (D ∘ ψ) G g := by
  refine ⟨hR.disjoint, hR.carried.congr fun x hx => ?_, fun i γ γ' hγ hγ' => ?_⟩
  · exact (hg.isLocalDiffeomorphAt_comp_toSphereThree
      (disjoint_right.1 hR.disjoint hx)).contMDiffAt.continuousAt.eventually
      (hD.eventually_eq_self (not_not.2 (hR.carried.image_eq.subset ⟨x, hx, rfl⟩)))
  obtain ⟨j, hj⟩ := exists_exteriorMap hg hR.disjoint hR.carried
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hKU, hΦK⟩ := hD
  have hoff : ∀ p : unitInterval × Circle,
      Φ p.1 (j (γ p.2)) ∉ X.graph.image := fun p hp => by
    have e := (Φ p.1).injective (hΦK p.1 _ fun hK => hKU hK hp)
    exact (j (γ p.2)).2 (e ▸ hp)
  have hH : (j.comp γ).Homotopic γ' := ⟨{
    toFun := fun p => ⟨_, hoff p⟩
    continuous_toFun := Continuous.subtype_mk (hΦ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
        ((j.comp γ).continuous.comp continuous_snd)))) _
    map_zero_left := fun w => Subtype.ext (hΦ0 _)
    map_one_left := fun w => Subtype.ext (by
      show Φ 1 (j (γ w) : X.manifold.carrier) = _
      rw [hΦ1, hγ', hj]; rfl) }⟩
  rw [hR.degree i γ (j.comp γ) hγ fun w => hj _, loopHomologyClass_eq_map (j.comp γ),
    loopHomologyClass_eq_map γ', Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hH]

/-- Thin positive tubes and a small motion of the first surgery put its cores and the point over
the added point off those of the second. -/
private lemma exists_position (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') :
    ∃ (τ₁ : Fin L.numComponents → ℝ × ℂ → E3) (ψ₁ : SphereThree → X.manifold.carrier)
      (σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
      L.toLink.HasTubeFramings τ₁ L.framingNumber ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ₁) ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁ ∧ X.IsReadBy L ψ₁ G g ∧
      (∀ j, Disjoint (range (τ₁ j)) G.1.image) ∧
      (∀ j t, ∃ x ∉ L'.toLink.image, ψ' (toSphereThree x) = σ₁ j (t, 0)) ∧
      ∀ i s, σ' i (s, 0) ≠ ψ₁ northPole := by
  obtain ⟨τ₁, σ₀, hτ₁, g₀, hpos, hτG⟩ := hg.exists_oriented_avoiding hτ
    (G.1.isCompact_image.image continuous_toSphereThree).isClosed
    (disjoint_image_of_injective toSphereThree_injective hR.disjoint.symm)
  let k : Option (Fin L'.numComponents) → ℝ → X.manifold.carrier := fun a =>
    a.elim (fun _ => ψ' northPole) fun i t => σ' i (t, 0)
  let γ : Option (Fin L.numComponents) → ℝ → X.manifold.carrier := fun a =>
    a.elim (fun _ => ψ northPole) fun i t => σ₀ i (t, 0)
  have hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a) := by
    rintro (_ | i)
    · exact contMDiff_const
    · exact (hg'.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)
  have hX : IsCompact (⋃ a, range (k a)) := by
    refine isCompact_iUnion fun a => Periodic.compact_of_continuous ?_ one_ne_zero (hk a).continuous
    rcases a with _ | i
    · exact fun _ => rfl
    · exact fun t => hg'.solid_periodic i t 0
  have hγ : ∀ a, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ a) (Icc 0 1) := by
    rintro (_ | i)
    · exact contMDiffOn_const
    · exact ((g₀.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn
  obtain ⟨hN, hC⟩ := hR.notMem_graph g₀
  obtain ⟨h, hh, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hX.isClosed subset_rfl
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1) hγ
    (B := ∅) isCompact_empty (empty_disjoint _)
    (V := X.graph.imageᶜ) X.graph.isCompact_image.isClosed.isOpen_compl (by
      rintro (_ | i) <;> rintro _ ⟨t, -, rfl⟩
      exacts [hN, hC i t])
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have key : ∀ a t b s, k a t ≠ D (γ b s) := by
    intro a t b s e
    have hs : γ b s ∈ γ b '' Icc 0 1 := by
      cases b with
      | none => exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      | some i =>
        obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀
          (f := fun t => σ₀ i (t, 0)) (fun t => g₀.solid_periodic i t 0) one_pos s
        exact ⟨u, Ico_subset_Icc_self hu, e.symm⟩
    exact disjoint_left.1 hdis ⟨γ b s, .inr (mem_iUnion.2 ⟨b, hs⟩), e.symm⟩
      (mem_iUnion.2 ⟨a, t, rfl⟩)
  exact ⟨τ₁, D ∘ ψ, fun i => D ∘ σ₀ i, hτ₁, hpos,
    g₀.comp_orientationPreserving D (hh.isOrientationPreserving X.manifold.orientation),
    hR.comp_isIsotopicToIdIn g₀ hh, fun j => disjoint_left.2 fun y ⟨p, hp⟩ hy =>
      disjoint_left.1 (hτG j) ⟨tubeCover p, by
        simp [sphereTube, onSolidTorus_tubeCover (hτ₁.1.periodic j), hp]⟩ ⟨y, hy, rfl⟩,
    fun j t => hg'.exists_spatial_eq (fun e => key none 0 (some j) t e.symm)
      fun i s e => key (some i) s (some j) t e,
    fun i s e => key (some i) s none 0 e⟩

/-- A gluing reads the squeeze of a tube on the squeezed solid torus about the new core. -/
private lemma glue_core_eq {T : Link} {τT : Fin T.numComponents → ℝ × ℂ → E3}
    {χ : SphereThree → SphereThree} {σT : Fin T.numComponents → ℝ × ℂ → SphereThree}
    (gT : T.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    {ψ₁ : SphereThree → X.manifold.carrier} {c : Fin T.numComponents} {i : Fin L'.numComponents}
    {δ : ℝ} (hδ : 0 < δ) (hc : ∀ p, τT c p = τ' i (p.1, squeeze δ p.2))
    (hχ : ∀ q ∉ T.sphereImage, ψ₁ (χ q) = ψ' q) (t : ℝ)
    (hψ₁ : ContinuousAt ψ₁ (σT c (t, 0))) : ψ₁ (σT c (t, 0)) = σ' i (t, 0) := by
  have hσT : Continuous (σT c) := continuous_iff_continuousAt.2 fun p =>
    (gT.solid_localDiffeomorph c p).contMDiffAt.continuousAt
  have hσ' : Continuous (σ' i) := continuous_iff_continuousAt.2 fun p =>
    (hg'.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  have h1 : Tendsto (fun ρ : ℝ => ψ₁ (σT c (t, (ρ : ℂ)))) (𝓝[>] 0) (𝓝 (ψ₁ (σT c (t, 0)))) := by
    have hc0 : ContinuousAt (fun ρ : ℝ => σT c (t, (ρ : ℂ))) 0 :=
      (hσT.comp (continuous_const.prodMk Complex.continuous_ofReal)).continuousAt
    exact (hψ₁.tendsto.comp (by simpa using hc0.tendsto)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ρ : ℝ => σ' i (t, squeeze δ (ρ : ℂ))) (𝓝[>] 0) (𝓝 (σ' i (t, 0))) := by
    have hc0 : ContinuousAt (fun ρ : ℝ => σ' i (t, squeeze δ (ρ : ℂ))) 0 :=
      (hσ'.comp (continuous_const.prodMk (OpenPartialHomeomorph.continuous_univBall
        (0 : ℂ) δ |>.comp
        Complex.continuous_ofReal))).continuousAt
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa [squeeze_zero] using hc0.tendsto
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hn : ∀ w : ℂ, ‖w‖ = 1 → squeeze δ ((ρ : ℂ) * w) =
      ((δ * (√(1 + ρ ^ 2))⁻¹ * ρ : ℝ) : ℂ) * w := fun w hw => by
    rw [squeeze_eq hδ, Complex.real_smul, norm_mul, hw, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hmem : toSphereThree (τT c (0, (ρ : ℂ) * unitPoint t)) ∉ T.sphereImage := fun hm => by
    obtain ⟨d, u, e⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 hm)
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)
      (gT.tubes.eq_imp c d _ _ (e.symm.trans (gT.tubes.core d u).symm)).2.1
  have h0 : (ρ : ℂ) * unitPoint 0 = (ρ : ℂ) := by simp [unitPoint]
  rw [← h0, gT.gluing c t 0 ρ hρ, hχ _ hmem, hc]
  dsimp only
  rw [hn (unitPoint t) (Circle.norm_coe _), hn (unitPoint 0) (Circle.norm_coe _),
    hg'.gluing i t 0 _ (by positivity)]

/-- The glue carries the graph of the second reading onto that of the first. -/
private lemma isCarriedBy_glue {P : SphereSurgery}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hR' : X.IsReadBy L' ψ' G' g') (hd : Disjoint P.link.toLink.image G'.1.image)
    (hglue : ∀ q ∉ P.link.toLink.sphereImage, P.glue q ∉ L.toLink.sphereImage ∧
      ψ (P.glue q) = ψ' q) :
    EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere := by
  have hN : ∀ x ∈ G'.1.image, P.glue (toSphereThree x) ≠ northPole := fun x hx e => by
    obtain ⟨-, h⟩ := hglue _ fun hm =>
      disjoint_right.1 hd hx (toSphereThree_injective.mem_set_image.1 hm)
    rw [e] at h
    exact (hR.notMem_graph hg).1 (h ▸ hR'.carried.image_eq.subset ⟨x, hx, rfl⟩)
  have hev : ∀ x ∈ G'.1.image, ∀ᶠ z in 𝓝 x,
      z ∈ P.link.toLink.imageᶜ ∧ P.glue (toSphereThree z) ≠ northPole := fun x hx =>
    (P.link.toLink.isCompact_image.isClosed.isOpen_compl.eventually_mem
      (disjoint_right.1 hd hx)).and
      ((P.gluing.isLocalDiffeomorphAt_comp_toSphereThree
        (disjoint_right.1 hd hx)).contMDiffAt.continuousAt.eventually_ne (hN x hx))
  have hF : ∀ x ∈ G'.1.image, MDifferentiableAt (𝓡 3) (𝓡 3)
      (ofSphereThree ∘ P.glue ∘ toSphereThree) x := fun x hx =>
    ((contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds
      (hN x hx))).mdifferentiableAt
      (by simp)).comp x ((P.gluing.isLocalDiffeomorphAt_comp_toSphereThree
        (disjoint_right.1 hd hx)).mdifferentiableAt (by simp))
  have hs : EmbeddedRibbonGraph.IsCarriedBy toSphereThree G.1 G.inSphere :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hc : EmbeddedRibbonGraph.IsCarriedBy (ofSphereThree ∘ P.glue ∘ toSphereThree) G'.1 G.1 :=
    .of_comp L.toLink.isCompact_image.isClosed.isOpen_compl hg.injOn_comp_toSphereThree
      (fun _ hx => hg.isLocalDiffeomorphAt_comp_toSphereThree hx) (disjoint_right.1 hR.disjoint)
      (fun x hx => ⟨hF x hx, (hev x hx).mono fun z ⟨hz, hzN⟩ => by
        obtain ⟨hzL, hzψ⟩ := hglue _ fun hm => hz (toSphereThree_injective.mem_set_image.1 hm)
        exact ⟨fun hm => hzL ⟨_, hm, toSphereThree_ofSphereThree hzN⟩,
          (congrArg ψ (toSphereThree_ofSphereThree hzN)).trans hzψ⟩⟩)
      hR'.carried hR.carried
  exact (hc.trans_of_contMDiffOn hF isOpen_univ (subset_univ _)
    contMDiff_toSphereThree.contMDiffOn (fun y _ => mfderiv_toSphereThree_injective y) hs).congr
    fun x hx => (hev x hx).mono fun z hz => (toSphereThree_ofSphereThree hz.2).symm

/-- The class takes on a new core the degree of its component, if the positive tube about the
component misses the graph. -/
private lemma omega_core (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hR : X.IsReadBy L ψ G g) (hpos : IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (sphereTube τ)) (i : Fin L.numComponents) (hτG : Disjoint (range (τ i)) G.1.image)
    (γ : C(Circle, ↥X.graph.imageᶜ))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) :
    X.omega (loopHomologyClass γ) = g i := by
  obtain ⟨μ, hμ, hμw⟩ := hg.tubes.exists_isMeridianLoop_union_of_isOrientedTube i (hpos.tube i) hτG
  obtain ⟨j, hj⟩ := exists_exteriorMap hg hR.disjoint hR.carried
  rw [hR.degree i μ (j.comp μ) hμ fun w => hj _]
  have hrad : ∀ (t : ℝ) (ρ : ℝ), 0 < ρ → σ i (t, (ρ : ℂ)) =
      ψ (toSphereThree (τ i (0, (ρ : ℂ) * unitPoint t))) := fun t ρ hρ => by
    rw [← hg.gluing i t 0 ρ hρ]
    simp [unitPoint]
  have hoff : ∀ (t : ℝ) (ρ : ℝ), 0 ≤ ρ → σ i (t, (ρ : ℂ)) ∉ X.graph.image := by
    intro t ρ hρ
    rcases hρ.eq_or_lt with rfl | hρ
    · simpa using (hR.notMem_graph hg).2 i t
    rw [hrad t ρ hρ, ← hR.carried.image_eq]
    rintro ⟨x, hx, e⟩
    have hm : τ i (0, (ρ : ℂ) * unitPoint t) ∈ (L.toLink.image)ᶜ := fun hm => by
      obtain ⟨d, u, e⟩ := mem_iUnion.1 hm
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)
        (hg.tubes.eq_imp i d _ _ (e.symm.trans (hg.tubes.core d u).symm)).2.1
    exact disjoint_left.1 hτG ⟨_, rfl⟩
      (hg.injOn_comp_toSphereThree (disjoint_right.1 hR.disjoint hx) hm e ▸ hx)
  have hexp : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = w := fun w =>
    ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  let S : Circle × ℂ → X.manifold.carrier := onSolidTorus (σ i)
  have hSoff : ∀ p : unitInterval × Circle, S (p.2, ((p.1 : ℝ) : ℂ)) ∉ X.graph.image := fun p => by
    obtain ⟨t, ht⟩ := hexp p.2
    rw [← ht]
    show onSolidTorus (σ i) (tubeCover (t, _)) ∉ _
    rw [onSolidTorus_tubeCover (hg.solid_periodic i)]
    exact hoff t _ p.1.2.1
  have hSc : Continuous S := continuous_onSolidTorus (hg.solid_periodic i)
    (continuous_iff_continuousAt.2 fun p =>
      (hg.solid_localDiffeomorph i p).contMDiffAt.continuousAt)
  have hS : ∀ (t : ℝ) (z : ℂ), S (Circle.exp (2 * π * t), z) = σ i (t, z) := fun t z =>
    onSolidTorus_tubeCover (hg.solid_periodic i) (t, z)
  have hH : γ.Homotopic (j.comp μ) := ⟨{
    toFun := fun p => ⟨S (p.2, ((p.1 : ℝ) : ℂ)), hSoff p⟩
    continuous_toFun := Continuous.subtype_mk (hSc.comp (continuous_snd.prodMk
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))) hSoff
    map_zero_left := fun w => Subtype.ext (by
      obtain ⟨t, rfl⟩ := hexp w
      simp [hS, hγ])
    map_one_left := fun w => Subtype.ext (by
      obtain ⟨t, rfl⟩ := hexp w
      show S (Circle.exp (2 * π * t), ((1 : ℝ) : ℂ)) = _
      rw [hS, hrad t 1 one_pos, ContinuousMap.comp_apply, hj, hμw]
      simp [unitPoint]) }⟩
  rw [loopHomologyClass_eq_map γ, loopHomologyClass_eq_map (j.comp μ),
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hH]

/-- Two readings of one triple give a surgery on the sphere by the second link and the moved
cores of the first, which takes the second graph to the first and the moved cores to the first
link. Values that differ by its normalisation and the deletion of these cores then have one
normalised value. -/
theorem exists_dualSurgery (hr : ¬ 4 ∣ r)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hτ' : L'.toLink.HasTubeFramings τ' L'.framingNumber)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (hR' : X.IsReadBy L' ψ' G' g') :
    ∃ (ψ₁ : SphereThree → X.manifold.carrier) (τ₁ : Fin L.numComponents → ℝ × ℂ → E3)
      (σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (P : SphereSurgery)
      (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents),
      L.toLink.HasTubeFramings τ₁ L.framingNumber ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ₁) ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁ ∧ X.IsReadBy L ψ₁ G g ∧
      (∀ i t, P.link.curve (e (.inl i)) t = L'.curve i t) ∧
      (∀ i, P.link.framingNumber (e (.inl i)) = L'.framingNumber i) ∧
      (∃ δ > 0, ∀ j p, P.core (e (.inr j)) p = toSphereThree (τ₁ j (p.1, squeeze δ p.2))) ∧
      (∀ i t, P.core (e (.inl i)) (t, 0) ∉ L.toLink.sphereImage ∧
        P.core (e (.inl i)) (t, 0) ≠ northPole) ∧
      (∀ q ∉ P.link.toLink.sphereImage, q ∉ L'.toLink.sphereImage ∧
        P.glue q ∉ L.toLink.sphereImage ∧ ψ₁ (P.glue q) = ψ' q) ∧
      Disjoint P.link.toLink.image G'.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere ∧
      (∀ j (γ : C(Circle, ↥X.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : X.manifold.carrier) =
          ψ' (toSphereThree (P.link.curve (e (.inr j)) t))) →
        X.omega (loopHomologyClass γ) = g j) ∧
      ∀ y y' : ℂ, (deltaPlus r * deltaMinus r) ^ L.numComponents * y' = P.normalisation r * y →
        L'.normalizedValue r y' = L.normalizedValue r y := by
  obtain ⟨τ₁, ψ₁, σ₁, hτ₁, hpos, g₁, hR₁, hτG, hcores, hpole⟩ := exists_position hτ hg hR hg'
  obtain ⟨T, e, τT, χ, σT, δ, δ₂, hδ, hδ₂, hτT, -, gT, hinl, hnum, hinr, hlin, hσr, hχ, hdet,
    s, hs⟩ := SpatialFramedLink.exists_dualPresentation hτ₁ g₁ hτ' hg' hcores
  have hcurve : ∀ i t, T.curve (e (.inl i)) t = L'.curve i t := fun i t => by
    rw [← hτT.1.core, hinl, squeeze_zero, hτ'.1.core]
  have hdual : ∀ j t, ψ' (toSphereThree (T.curve (e (.inr j)) t)) = σ₁ j (t, 0) := fun j t => by
    rw [← hτT.1.core, hinr, squeeze_zero]
  have hne : ∀ i t, σT (e (.inl i)) (t, 0) ≠ northPole := fun i t eN => by
    have h := glue_core_eq gT hg' hδ₂ (hinl i) (fun q hq => (hχ q hq).2.2) t
      (g₁.exterior_localDiffeomorph _ (hlin i _)).contMDiffAt.continuousAt
    rw [eN] at h
    exact hpole i t h.symm
  have hd : Disjoint T.toLink.image G'.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨c, u, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · exact disjoint_left.1 hR'.disjoint (mem_iUnion.2 ⟨i, u, (hcurve i u).symm⟩) hx'
    · exact (hR₁.notMem_graph g₁).2 j u
        (hdual j u ▸ hR'.carried.image_eq.subset ⟨_, hx', rfl⟩)
  let P : SphereSurgery := ⟨T, τT, χ, σT, hτT, gT⟩
  refine ⟨ψ₁, τ₁, σ₁, P, e, hτ₁, hpos, g₁, hR₁, hcurve, hnum, ⟨δ, hδ, hσr⟩,
    fun i t => ⟨hlin i _, hne i t⟩, hχ, hd,
    isCarriedBy_glue (P := P) g₁ hR₁ hR' hd fun q hq => (hχ q hq).2,
    fun j γ hγ => omega_core g₁ hR₁ hpos j (hτG j) γ fun t => (hγ t).trans (hdual j t),
    fun y y' h => SpatialFramedLink.normalizedValue_eq_of_dual hr e hdet (fun k l => ?_) s hs h⟩
  rcases eq_or_ne k l with rfl | hkl
  · simp [SpatialFramedLink.linkingMatrix, hnum]
  · simp [SpatialFramedLink.linkingMatrix, hkl, Link.linkingNumber, Canon.linkingNumber,
      funext (hcurve k), funext (hcurve l)]

end ColouredTriple

end Canon

end
