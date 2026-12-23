import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumPosition

/-!
# Pictures in the balls of a sum

The picture that a triple shows in a ball is that of a graph in space when the triple has a
projective strand off the ball, and the pictures of the two balls of a sum are, in the collar,
the change of chart of each other.

## Main results

* `Canon.Skein.RibbonPicture.restrict_image_of_subset`, `Canon.Skein.mem_image_iff_of_restrict`
* `Canon.ColouredTriple.IsSphereSum.turn_picture`
* `Canon.ColouredTriple.IsBallChart.exists_spaceGraph`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The change of chart in the collar is differentiable off the origin. -/
theorem mdifferentiableAt_sphereTurn {v : E3} (hv : v ≠ 0) :
    MDifferentiableAt (𝓡 3) (𝓡 3) sphereTurn v := by
  refine mdifferentiableAt_iff_differentiableAt.2 ?_
  show DifferentiableAt ℝ (fun w : E3 => (4 / ‖w‖ ^ 2) • ModifiedStrand.mirror w) v
  have hn : DifferentiableAt ℝ (fun w : E3 => (‖w‖ ^ 2)⁻¹) v :=
    DifferentiableAt.inv (((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero) v)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
  simp only [div_eq_mul_inv]
  exact (hn.const_mul 4).fun_smul ModifiedStrand.mirror.differentiableAt

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A picture that is the image of one in a region is the image of its part in a smaller one. -/
theorem RibbonPicture.restrict_image_of_subset {S : RibbonPicture κ Coupon I M}
    {P : RibbonPicture κ Coupon J N} {f : N → M} (hf : Injective f) {U V : Set N}
    (h : S.restrict (f '' U) = P.map f) (hV : V ⊆ U) :
    S.restrict (f '' V) = (P.restrict V).map f := by
  rw [← RibbonPicture.restrict_restrict S (image_mono hV), h, RibbonPicture.restrict_map,
    hf.preimage_image]

/-- A point of a picture in a region is one of its part in the region. -/
theorem RibbonPicture.mem_points_restrict {P : RibbonPicture κ Coupon I M} {U : Set M} {z : M}
    (hz : z ∈ P.points) (hU : z ∈ U) : z ∈ (P.restrict U).points := by
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact .inl ⟨d, ⟨hd, hU⟩, rfl⟩
  · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hz
    exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hU⟩, p, rfl⟩)

/-- A graph that shows the image of a picture in a region covers there the image of its points. -/
theorem mem_image_iff_of_restrict [IsManifold I ∞ M] {T : EmbeddedRibbonGraph κ Coupon I M}
    {P : RibbonPicture κ Coupon J N} {f : N → M} (hf : Injective f) {U : Set N}
    (h : (RibbonPicture.ofGraph T).restrict (f '' U) = (P.restrict U).map f) {v : N}
    (hv : v ∈ U) : f v ∈ T.image ↔ v ∈ P.points := by
  rw [← RibbonPicture.points_ofGraph]
  constructor
  · intro hm
    have := RibbonPicture.mem_points_restrict hm (mem_image_of_mem f hv)
    rw [h, RibbonPicture.points_map] at this
    exact RibbonPicture.points_restrict_subset _ _ (hf.mem_set_image.1 this)
  · intro hm
    have : f v ∈ ((RibbonPicture.ofGraph T).restrict (f '' U)).points := by
      rw [h, RibbonPicture.points_map]
      exact mem_image_of_mem f (RibbonPicture.mem_points_restrict hm hv)
    exact RibbonPicture.points_restrict_subset _ _ this

/-- If the coupons of a picture lie in the ball of radius `a`, its part in a region that holds
this ball lies in the region. -/
theorem points_restrict_subset_of_coupons {P : SpacePicture κ Coupon} {a : ℝ}
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < a) {U : Set E3} (hU : ball 0 a ⊆ U) :
    (P.restrict U).points ⊆ U := by
  rintro z (⟨d, hd, rfl⟩ | hz)
  · exact hd.2
  · obtain ⟨c, hcP, p, rfl⟩ := mem_iUnion₂.1 hz
    exact hU (mem_ball_zero_iff.2 (hc c hcP.1 p))

end Skein

namespace ColouredTriple

open Skein UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y Y₁ Y₂ : ColouredTriple r}

/-- The part of the picture in a region of the exterior goes onto the part in its image. -/
theorem IsExteriorMap.map_restrict_image {B : Set Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier} (h : IsExteriorMap X Y B e) (hinj : InjOn e Bᶜ)
    (hc : ∀ c ∈ (RibbonPicture.ofGraph Y.graph).coupons, (∃ p, c.1 p ∈ Bᶜ) → ∀ p, c.1 p ∈ Bᶜ)
    {S : Set Y.manifold.carrier} (hS : S ⊆ Bᶜ) :
    ((RibbonPicture.ofGraph Y.graph).restrict S).map e =
      (RibbonPicture.ofGraph X.graph).restrict (e '' S) := by
  rw [← RibbonPicture.restrict_restrict (RibbonPicture.ofGraph X.graph) (image_mono hS),
    ← h.picture, RibbonPicture.restrict_map]
  refine congrArg _ (Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
    (Set.ext fun c => ⟨fun hc' => ?_, fun hc' => ?_⟩))
  · exact ⟨⟨hd.1, hS hd.2⟩, mem_image_of_mem e hd.2⟩
  · exact ⟨hd.1.1, (hinj.mem_image_iff hS hd.1.2).1 hd.2⟩
  · obtain ⟨p, hp⟩ := hc'.2
    exact ⟨⟨hc'.1, p, hS hp⟩, p, mem_image_of_mem e hp⟩
  · obtain ⟨p, hp⟩ := hc'.2
    exact ⟨hc'.1.1, p, (hinj.mem_image_iff hS (hc c hc'.1.1 hc'.1.2 p)).1 hp⟩

variable {φ₁ : E3 → Y₁.manifold.carrier} {φ₂ : E3 → Y₂.manifold.carrier}
  {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- In the collar the picture in the second ball of a sum is that in the first with the chart
changed. -/
theorem IsSphereSum.turn_picture (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (φ₁ '' collarShell) = P₁.map φ₁)
    (hP₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (φ₂ '' collarShell) = P₂.map φ₂)
    (hs₁ : P₁.points ⊆ collarShell) (hs₂ : P₂.points ⊆ collarShell)
    (hd₁ : ∀ d ∈ P₁.ribbons, d.direction.proj = d.framed.proj)
    (hd₂ : ∀ d ∈ P₂.ribbons, d.direction.proj = d.framed.proj) :
    P₂ = P₁.map sphereTurn := by
  have hopen : IsOpen collarShell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hne : ∀ v ∈ collarShell, v ≠ (0 : E3) := fun v hv e => by
    have := hv.1
    rw [e, norm_zero] at this
    linarith
  have hsd : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) sphereTurn v := fun v hv =>
    mdifferentiableAt_sphereTurn (hne v hv)
  have hout₁ : ∀ v ∈ collarShell, φ₁ v ∈ (φ₁ '' closedBall 0 1)ᶜ := fun v hv =>
    h.chart₁.notMem_of_mem_collarShell hv
  have hout₂ : ∀ v ∈ collarShell, φ₂ v ∈ (φ₂ '' closedBall 0 1)ᶜ := fun v hv =>
    h.chart₂.notMem_of_mem_collarShell hv
  have hmd₂ : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) (e₂ ∘ φ₂) v := fun v hv =>
    ((h.exterior₂.isLocalDiffeomorphAt _ (hout₂ v hv)).mdifferentiableAt (by simp)).comp v
      ((h.chart₂.isLocalDiffeomorph v).mdifferentiableAt (by simp))
  -- both pictures go onto that of the sum in the collar
  have himage : (e₂ ∘ φ₂) '' collarShell = (e₁ ∘ φ₁) '' collarShell := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, sphereTurn_mem_collarShell hv, (h.turn _ (sphereTurn_mem_collarShell hv)).trans
        (congrArg (e₂ ∘ φ₂) (sphereTurn_sphereTurn v))⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, sphereTurn_mem_collarShell hv, (h.turn v hv).symm⟩
  have hX₁ : P₁.map (e₁ ∘ φ₁) =
      (RibbonPicture.ofGraph X.graph).restrict ((e₁ ∘ φ₁) '' collarShell) := by
    rw [image_comp, ← h.exterior₁.map_restrict_image h.injOn₁ h.coupon_mem_compl₁
      (image_subset_iff.2 hout₁), hP₁]
    exact (RibbonPicture.map_map_of_eventuallyEq hd₁ (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z _ => (h.chart₁.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      fun z hz => (h.exterior₁.isLocalDiffeomorphAt _ (hout₁ z (hs₁ hz))).mdifferentiableAt
        (by simp)).symm
  have hX₂ : P₂.map (e₂ ∘ φ₂) =
      (RibbonPicture.ofGraph X.graph).restrict ((e₂ ∘ φ₂) '' collarShell) := by
    rw [image_comp, ← h.exterior₂.map_restrict_image h.injOn₂ h.coupon_mem_compl₂
      (image_subset_iff.2 hout₂), hP₂]
    exact (RibbonPicture.map_map_of_eventuallyEq hd₂ (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z _ => (h.chart₂.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      fun z hz => (h.exterior₂.isLocalDiffeomorphAt _ (hout₂ z (hs₂ hz))).mdifferentiableAt
        (by simp)).symm
  have hturn : (P₁.map sphereTurn).map (e₂ ∘ φ₂) = P₁.map (e₁ ∘ φ₁) :=
    RibbonPicture.map_map_of_eventuallyEq hd₁
      (fun z hz => eventually_of_mem (hopen.mem_nhds (hs₁ hz)) fun v hv => (h.turn v hv).symm)
      (fun z hz => hsd z (hs₁ hz)) fun z hz => hmd₂ _ (sphereTurn_mem_collarShell (hs₁ hz))
  refine RibbonPicture.eq_of_map_eq (f := e₂ ∘ φ₂) (V := collarShell)
    (h.injOn₂.comp h.chart₂.injective.injOn fun v hv => hout₂ v hv) (fun v hv => ?_) hs₂ ?_ hd₂ ?_
    (hX₂.trans ((congrArg _ himage).trans (hX₁.symm.trans hturn.symm)))
  · rw [mfderiv_comp v
      ((h.exterior₂.isLocalDiffeomorphAt _ (hout₂ v hv)).mdifferentiableAt (by simp))
      ((h.chart₂.isLocalDiffeomorph v).mdifferentiableAt (by simp))]
    exact (bijective_differential (h.exterior₂.isLocalDiffeomorphAt _ (hout₂ v hv))
      (by simp)).injective.comp
        (bijective_differential (h.chart₂.isLocalDiffeomorph v) (by simp)).injective
  · rw [RibbonPicture.points_map]
    exact image_subset_iff.2 fun v hv => sphereTurn_mem_collarShell (hs₁ hv)
  · rintro _ ⟨d, hd, rfl⟩
    exact congrArg sphereTurn (hd₁ d hd)

/-- What a connected compatible triple with a projective strand off a ball shows in the ball is
shown by a graph in space, when the coupons there lie inside. -/
theorem IsBallChart.exists_spaceGraph {φ : E3 → Y.manifold.carrier} (hφ : Y.IsBallChart φ)
    (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hp : ∃ e, Projective (Y.graph.strandColour e) ∧
      ∃ s ∈ interior (Y.graph.domain e), Y.graph.curve e s ∉ φ '' closedBall 0 4)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph Y.graph).restrict (φ '' ball 0 4) = P.map φ)
    (hPs : P.points ⊆ ball 0 4) (hPd : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) :
    ∃ G : SpaceRibbonGraph r, (RibbonPicture.ofGraph G.1).restrict (ball 0 4) = P := by
  obtain ⟨Q, χ, hχ, hdχ⟩ := exists_isModificationBox_off (hφ.isClosed_image 4) hp
  have := hχ.projective
  obtain ⟨W, f, g, hfg, hW⟩ := exists_modificationCoupons (1 / 2 : ℂ) Q
  obtain ⟨G', θ, hm⟩ := hχ.exists_isModificationWith_of_weightDegree hY f g (fun n hn => by
    have h2 : (2 : ℂ) * n = 1 := by rw [← hn]; norm_num
    have h2' : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega) hfg hW
  obtain ⟨hG', hcomp⟩ := id hm.isCompatible
  have hd : Disjoint (φ '' closedBall 0 4) (χ '' modificationBox) :=
    hdχ.mono_right (image_subset_range _ _)
  have hφ' := hm.isBallChart hG' hφ hd
  obtain ⟨L, τ, ψ, σ, -, hg, hcore, hclass, hpole, hk, -⟩ :=
    exists_chartRead (fun X hc _ => X.exists_surgery_isReadBy hc) ⟨Y.manifold, G', hG', θ⟩ hc
      hcomp (isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm⟩).exists_omega_ne_int hφ'
  obtain ⟨G, gd, hR, -, hGP⟩ := exists_isReadBy_picture hg hcore hpole hclass
  refine ⟨G, ?_⟩
  set F := ψ ∘ toSphereThree with hF
  have hk' : ∀ v ∈ ball (0 : E3) 4, v ∈ L.toLink.imageᶜ ∧ F v = φ v := fun v hv =>
    ⟨fun hm => (hk v (ball_subset_closedBall hv)).1 (mem_image_of_mem _ hm),
      (hk v (ball_subset_closedBall hv)).2⟩
  have hGV : G.1.image ⊆ L.toLink.imageᶜ := fun z hz hm => disjoint_left.1 hR.disjoint hm hz
  have hball : (((RibbonPicture.ofGraph G.1).restrict (ball 0 4)).map F :
      RibbonPicture _ _ (𝓡 3) Y.manifold.carrier) = P.map φ := by
    rw [← hP, ← hm.restrict_eq_of_disjoint (hd.mono_left (image_mono ball_subset_closedBall))]
    show _ = RibbonPicture.restrict (RibbonPicture.ofGraph G') _
    rw [← hGP, RibbonPicture.restrict_map]
    refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
    rw [RibbonPicture.points_ofGraph] at hz
    refine ⟨fun hzb => ⟨z, hzb, (hk' z hzb).2.symm⟩, fun ⟨v, hv, e⟩ => ?_⟩
    rwa [hg.injOn_comp_toSphereThree (hGV hz) (hk' v hv).1 (e.symm.trans (hk' v hv).2.symm)]
  have hGd : ∀ d ∈ ((RibbonPicture.ofGraph G.1).restrict (ball 0 4)).ribbons,
      d.direction.proj = d.framed.proj := fun d hd => RibbonPicture.direction_proj G.1 d hd.1
  have hpts : ((RibbonPicture.ofGraph G.1).restrict (ball 0 4)).points ⊆ ball 0 4 := by
    intro z hz
    have hmem : F z ∈ φ '' P.points := by
      rw [← RibbonPicture.points_map (J := 𝓡 3), ← hball, RibbonPicture.points_map]
      exact mem_image_of_mem F hz
    obtain ⟨v, hv, e⟩ := hmem
    have hzV := hGV (RibbonPicture.points_ofGraph G.1 ▸
      RibbonPicture.points_restrict_subset _ _ hz)
    rw [hg.injOn_comp_toSphereThree hzV (hk' v (hPs hv)).1 ((e.symm).trans (hk' v (hPs hv)).2.symm)]
    exact hPs hv
  refine RibbonPicture.eq_of_map_eq (f := φ) (V := univ) hφ.injective.injOn
    (fun v _ => (bijective_differential (hφ.isLocalDiffeomorph v) (by simp)).injective)
    (subset_univ _) (subset_univ _) hGd hPd ?_
  rw [← hball]
  exact RibbonPicture.map_congr_germ hGd fun z hz =>
    eventually_of_mem (isOpen_ball.mem_nhds (hpts hz)) fun v hv => (hk' v hv).2.symm

end ColouredTriple

end Canon

end
