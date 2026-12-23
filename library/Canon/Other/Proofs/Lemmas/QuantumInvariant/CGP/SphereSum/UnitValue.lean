import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.DoubledGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SphereGraphValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StrandOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.UnitPiece
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Value

/-!
# The product form of cutting

The second piece of a sum is itself the sum of itself and the sphere with the graph of the two
balls. So, if the bundle across the sphere maps to the unit by the multiples of one morphism only,
the values of the pieces of a sum multiply to that of the sum times the value of that sphere.

## Main results

* `Canon.ColouredTriple.IsSphereSum.exists_unitGraph`
* `Canon.ColouredTriple.IsSphereSum.mul_eq_mul_value`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.ColouredTriple

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A strand with a parameter in an open set has an inner one there. -/
private lemma exists_interior_mem {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {M : Type} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)
    {e : T.Strand} {s : ℝ} (hs : s ∈ T.domain e) {O : Set M} (hO : IsOpen O)
    (hsO : T.curve e s ∈ O) : ∃ s' ∈ interior (T.domain e), T.curve e s' ∈ O := by
  have hc : ContinuousOn (T.curve e) (T.domain e) := by
    rcases e with i | i
    · exact (T.isFramedLinkBand.contMDiff_proj i).continuous.continuousOn
    · exact ((Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i)).continuousOn
  have hcl : s ∈ closure (interior (T.domain e)) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · change s ∈ closure (interior (Icc (0 : ℝ) 1))
      rw [interior_Icc, closure_Ioo zero_ne_one]
      exact hs
  obtain ⟨U, hU, hsub⟩ := (continuousOn_iff'.1 hc O hO)
  obtain ⟨s', hs'U, hs'⟩ := mem_closure_iff.1 hcl U hU (hsub.subset ⟨hsO, hs⟩).1
  exact ⟨s', hs', (hsub.superset ⟨hs'U, interior_subset hs'⟩).1⟩

/-- A ball chart shows in the open ball and in the box of the ball the parts of its picture. -/
private lemma restrict_ball {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    {S : RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) (𝓡 3) M}
    {φ : E3 → M} (hφ : Injective φ) (hφd : MDifferentiable (𝓡 3) (𝓡 3) φ)
    {P Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : S.restrict (φ '' ball 0 4) = (P.restrict (ball 0 4)).map φ)
    (hQ : P.restrict (ballBox '' closedBox) = Q.map ballBox) :
    S.restrict ((φ ∘ ballBox) '' closedBox) = Q.map (φ ∘ ballBox) := by
  obtain ⟨B, hB⟩ := exists_motion_ballBox
  have hsub : ballBox '' closedBox ⊆ ball (0 : E3) 4 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ballBox_mem_ball (hz 0)
      ⟨by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩ (hz 2)
  rw [image_comp, RibbonPicture.restrict_image_of_subset hφ hP hsub,
    RibbonPicture.restrict_restrict _ hsub, hQ]
  exact RibbonPicture.map_map Q
    ((hB ▸ (B.smooth_at 1).differentiable (by simp) : Differentiable ℝ ballBox).mdifferentiable) hφd

variable {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier} {ψ₂ : E3 → Y₂.manifold.carrier}
  {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}

/-- A ribbon of a picture that crosses the sphere of radius four gives a projective strand that
leaves the ball. -/
private lemma exists_projective_strand_off {Y : ColouredTriple r} {φ : E3 → Y.manifold.carrier}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hφ : Y.IsBallChart φ)
    (hP : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ)
    (hdir : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1)
    (hexit : ∃ q ∈ P.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
      ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0) :
    ∃ e, Projective (Y.graph.strandColour e) ∧
      ∃ s ∈ interior (Y.graph.domain e), Y.graph.curve e s ∉ φ '' closedBall 0 4 := by
  obtain ⟨q, hq, hpr, hn, hcr⟩ := hexit
  obtain ⟨e, he, hs⟩ := hφ.exists_strand_off hP
    (fun c hc' p => (hc c hc' p).trans (by norm_num)) hq (hdir q hq) hn hcr
  exact ⟨e, by rwa [he], hs⟩

variable (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
  (hd₂ : ∀ q ∈ P₂.ribbons, q.direction.proj = q.framed.proj)
  (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1) (hc₂ : ∀ c ∈ P₂.coupons, ∀ p, ‖c.1 p‖ < 1)
  (hexit₁ : ∃ q ∈ P₁.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
    ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0)
  (hexit₂ : ∃ q ∈ P₂.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
    ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0)

include hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂

/-- The two pieces of a sum give graphs in space with their pictures, which agree in the
collar. -/
private lemma IsSphereSum.exists_spaceGraphs (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (hA : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁)
    (hB : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂)
    (hcA : ConnectedSpace Y₁.manifold.carrier) (hYA : Y₁.IsCompatible)
    (hcB : ConnectedSpace Y₂.manifold.carrier) (hYB : Y₂.IsCompatible) :
    ∃ G₁ G₂ : SpaceRibbonGraph r,
      (RibbonPicture.ofGraph G₁.1).restrict (ball 0 4) = P₁.restrict (ball 0 4) ∧
      (RibbonPicture.ofGraph G₂.1).restrict (ball 0 4) = P₂.restrict (ball 0 4) ∧
      IsRadialRow ((RibbonPicture.ofGraph G₁.1).restrict collarShell) t x ∧
      (((RibbonPicture.ofGraph G₁.1).restrict collarShell).map toSphereThree :
          RibbonPicture _ _ (𝓡 3) SphereThree) =
        ((RibbonPicture.ofGraph G₂.1).restrict collarShell).map turnChart := by
  have hcb : ball (0 : E3) 4 ⊆ closedBall 0 4 := ball_subset_closedBall
  have hcs : collarShell ⊆ ball (0 : E3) 4 := fun v hv => mem_ball_zero_iff.2 hv.2
  have hlt : ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      (∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1) → ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 4 :=
    fun h c hc p => (h c hc p).trans (by norm_num)
  have hdr : ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
      {U : Set E3}, (∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj) →
      ∀ q ∈ (P.restrict U).ribbons, q.direction.proj = q.framed.proj := fun h q hq => h q hq.1
  -- the graphs in space
  obtain ⟨G₁, hG₁⟩ := h.chart₁.exists_spaceGraph hcA hYA
    (exists_projective_strand_off h.chart₁ hA hd₁ hc₁ hexit₁)
    (RibbonPicture.restrict_image_of_subset h.chart₁.injective hA hcb)
    (points_restrict_subset_of_coupons (hlt hc₁) subset_rfl) (hdr hd₁)
  obtain ⟨G₂, hG₂⟩ := h.chart₂.exists_spaceGraph hcB hYB
    (exists_projective_strand_off h.chart₂ hB hd₂ hc₂ hexit₂)
    (RibbonPicture.restrict_image_of_subset h.chart₂.injective hB hcb)
    (points_restrict_subset_of_coupons (hlt hc₂) subset_rfl) (hdr hd₂)
  have hG₁c : (RibbonPicture.ofGraph G₁.1).restrict collarShell = P₁.restrict collarShell := by
    rw [← RibbonPicture.restrict_restrict _ hcs, hG₁, RibbonPicture.restrict_restrict _ hcs]
  have hG₂c : (RibbonPicture.ofGraph G₂.1).restrict collarShell = P₂.restrict collarShell := by
    rw [← RibbonPicture.restrict_restrict _ hcs, hG₂, RibbonPicture.restrict_restrict _ hcs]
  have hcol : ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      (∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1) → (P.restrict collarShell).points ⊆ collarShell :=
    fun {P} hc => by
      rintro z (⟨q, hq, rfl⟩ | hz)
      · exact hq.2
      · obtain ⟨c, ⟨hc', p, hp⟩, -⟩ := mem_iUnion₂.1 hz
        linarith [hc c hc' p, hp.1]
  have hAc : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' collarShell) =
      (P₁.restrict collarShell).map ψ₁ :=
    RibbonPicture.restrict_image_of_subset h.chart₁.injective hA (hcs.trans hcb)
  have hrow : IsRadialRow ((RibbonPicture.ofGraph G₁.1).restrict collarShell) t x := by
    obtain ⟨R, hR, hRA⟩ := h.row
    rw [hG₁c]
    rwa [← RibbonPicture.eq_of_map_eq (f := ψ₁) (V := univ) h.chart₁.injective.injOn
      (fun v _ => (bijective_differential (h.chart₁.isLocalDiffeomorph v) (by simp)).injective)
      (subset_univ _) (subset_univ _) (fun q hq => ?_) (hdr hd₁) (hRA.symm.trans hAc)]
    obtain ⟨hq', -⟩ := (congrArg RibbonPicture.ribbons hRA).superset
      (show _ ∈ (R.map ψ₁).ribbons from ⟨q, hq, rfl⟩)
    exact h.chart₁.injective (RibbonPicture.direction_proj Y₁.graph _ hq')
  have hag : (((RibbonPicture.ofGraph G₁.1).restrict collarShell).map toSphereThree :
        RibbonPicture _ _ (𝓡 3) SphereThree) =
      ((RibbonPicture.ofGraph G₂.1).restrict collarShell).map turnChart := by
    have hopen : IsOpen collarShell := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    rw [hG₁c, hG₂c, h.turn_picture hAc
      (RibbonPicture.restrict_image_of_subset h.chart₂.injective hB (hcs.trans hcb))
      (hcol hc₁) (hcol hc₂) (hdr hd₁) (hdr hd₂)]
    refine (RibbonPicture.map_map_of_eventuallyEq (hdr hd₁) (fun z hz => ?_) (fun z hz => ?_)
      fun z _ => (isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp)).symm
    · exact eventually_of_mem (hopen.mem_nhds (hcol hc₁ hz)) fun v hv =>
        (toSphereThree_eq_turnChart hv.1.le).1.symm
    · exact mdifferentiableAt_sphereTurn fun h0 => by
        have := (hcol hc₁ hz).1
        rw [h0, norm_zero] at this
        linarith
  exact ⟨G₁, G₂, hG₁, hG₂, hrow, hag⟩

/-- The pictures of the balls of a sum make up a graph in the sphere, one about each pole. -/
theorem IsSphereSum.exists_unitGraph (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (hA : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁)
    (hB : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂)
    (hcA : ConnectedSpace Y₁.manifold.carrier) (hYA : Y₁.IsCompatible)
    (hcB : ConnectedSpace Y₂.manifold.carrier) (hYB : Y₂.IsCompatible) :
    ∃ T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) SphereThree, T.numEnds = 0 ∧
      (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
        (P₁.restrict (ball 0 4)).map toSphereThree ∧
      (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
        (P₂.restrict (ball 0 4)).map turnChart := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hrow, hag⟩ :=
    h.exists_spaceGraphs hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ hA hB hcA hYA hcB hYB
  obtain ⟨⟨T, hT⟩, hin, hout⟩ := exists_doubledGraph G₁ G₂ hrow hag
  exact ⟨T, hT, hG₁ ▸ hin, hG₂ ▸ hout⟩

omit hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ in
/-- A graph that shows about the pole a projective ribbon inside the unit sphere has a projective
strand, with an inner point off the standard ball. -/
theorem exists_unitGraph_strand
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree}
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      (P₂.restrict (ball 0 4)).map turnChart)
    (hin₂ : ∃ q ∈ P₂.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ < 1) :
    ∃ e, Projective (T.strandColour e) ∧
      ∃ s ∈ interior (T.domain e), T.curve e s ∉ toSphereThree '' closedBall (0 : E3) 4 := by
  obtain ⟨q₂, hq₂, hpr₂, hn₂⟩ := hin₂
  obtain ⟨⟨eT, sT, hsT, k, _, hband⟩, -⟩ := (congrArg RibbonPicture.ribbons hout).superset
    ⟨q₂, ⟨hq₂, mem_ball_zero_iff.2 (hn₂.trans (by norm_num))⟩, rfl⟩
  have hTe : turnChart q₂.framed.proj = T.curve eT sT :=
    congrArg (fun q => q.proj) (congrArg RibbonPoint.framed hband :)
  have hTc : Projective (T.strandColour eT) := by
    rw [← show q₂.colour = T.strandColour eT from congrArg RibbonPoint.colour hband]
    exact hpr₂
  obtain ⟨sU, hsU, hsUo⟩ := exists_interior_mem T hsT
    (isLocalDiffeomorph_turnChart.isOpenMap _ (isOpen_ball (x := (0 : E3)) (ε := 1)))
    (hTe ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hn₂))
  refine ⟨eT, hTc, sU, hsU, fun hm => ?_⟩
  obtain ⟨v, hv, hve⟩ := hsUo
  obtain ⟨w, hw, hwe⟩ := hm
  rcases eq_or_ne v 0 with rfl | hv0
  · exact toSphereThree_ne_northPole w (hwe.trans (hve.symm.trans turnChart_zero))
  · have := congrArg norm (toSphereThree_injective
      (hwe.trans (hve.symm.trans (turnChart_eq hv0))))
    rw [norm_sphereTurn] at this
    have h4 : (4 : ℝ) < 4 / ‖v‖ := by
      rw [lt_div_iff₀ (norm_pos_iff.2 hv0)]
      linarith [mem_ball_zero_iff.1 hv]
    linarith [mem_closedBall_zero_iff.1 hw]

/-- **The product form.** If a bundle with a projective end maps to the unit by the multiples of
`f` only and the picture in the first ball shows a drawing of `f`, then the invariants of the
pieces of a sum multiply to that of the sum times the value `u` of the sphere with the graph of
the two balls. The pictures have their coupons in the unit ball and a projective ribbon crossing
the sphere of radius four; the second runs along the radii from the unit sphere on and has a
projective ribbon inside it; the first rises in the unit ball from the height of its coupons. -/
theorem IsSphereSum.mul_eq_mul_value (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (h₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁)
    (h₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂)
    (ht : ∃ e ∈ t, Projective e.1)
    (hin₂ : ∃ q ∈ P₂.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ < 1)
    (hsat : ∀ v ∈ P₂.points, ‖v‖ = 1 → ∀ s ∈ Ioo (1 : ℝ) 4, s • v ∈ P₂.points)
    (hlow : ∃ h₀ : ℝ, ∀ q ∈ P₁.ribbons, ‖q.framed.proj‖ ≤ 1 → coord 1 q.direction ≠ 0 ∧
      ((∃ c ∈ P₁.coupons, q.framed.proj ∈ range c.1) → q.framed.proj 1 = h₀))
    {f : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))}
    (hf : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∃ z : ℂ, c = z • f)
    {Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t []}
    (hQ : IsDrawing Q d) (hbox : P₁.restrict (ballBox '' closedBox) = Q.map ballBox)
    (hdf : d.eval id (fun _ _ g => g) = f)
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      (P₁.restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      (P₂.restrict (ball 0 4)).map turnChart)
    {u : ℂ} (hu : ∀ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsCompatible ⟨GreatCircle.sphereManifold, T, hT, θ⟩ →
        IsCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ u)
    {v v₁ v₂ : ℂ} (hv : X.IsExtendedCGPInvariant v) (hv₁ : Y₁.IsExtendedCGPInvariant v₁)
    (hv₂ : Y₂.IsExtendedCGPInvariant v₂) : v₁ * v₂ = u * v := by
  have hcb : ball (0 : E3) 4 ⊆ closedBall 0 4 := ball_subset_closedBall
  obtain ⟨G₁, G₂, hG₁, hG₂, hrow, -⟩ := h.exists_spaceGraphs hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ h₁ h₂
    hv₁.1 hv₁.2.1.1 hv₂.1 hv₂.2.1.1
  obtain ⟨eT, hTc, hpU⟩ := exists_unitGraph_strand hout hin₂
  -- the points of the pictures
  have hid : ∀ {G : SpaceRibbonGraph r}
      {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
      (RibbonPicture.ofGraph G.1).restrict (ball 0 4) = P.restrict (ball 0 4) →
      ∀ v ∈ ball (0 : E3) 4, v ∈ G.1.image ↔ v ∈ P.points := fun {G P} hG v hv =>
    mem_image_iff_of_restrict (f := (id : E3 → E3)) injective_id
      (by rw [image_id, RibbonPicture.map_id_self, hG]) hv
  have hmem₁ : ∀ v ∈ ball (0 : E3) 4, ψ₁ v ∈ Y₁.graph.image ↔ v ∈ P₁.points := fun v hv =>
    mem_image_iff_of_restrict h.chart₁.injective
      (RibbonPicture.restrict_image_of_subset h.chart₁.injective h₁ hcb) hv
  have hcenter : (0 : E3) ∈ G₁.1.image := (hid hG₁ 0 (mem_ball_self four_pos)).2
    ((hmem₁ 0 (mem_ball_self four_pos)).1 h.chart₁.center_mem)
  have hstar : ∀ v ∈ ball (0 : E3) 4, v ∈ G₁.1.image → ∀ s ∈ Icc (0 : ℝ) 1,
      s • v ∈ G₁.1.image := fun v hv hm s hs => by
    have hsv : s • v ∈ ball (0 : E3) 4 := mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt (mem_ball_zero_iff.1 hv))
    exact (hid hG₁ _ hsv).2 ((hmem₁ _ hsv).1
      (h.chart₁.star v (hcb hv) ((hmem₁ v hv).2 ((hid hG₁ v hv).1 hm)) s hs))
  have hsat' : ∀ v ∈ G₂.1.image, ‖v‖ = 1 → ∀ s ∈ Ioo (1 : ℝ) 4, s • v ∈ G₂.1.image :=
    fun v hm h1 s hs => by
      have hv : v ∈ ball (0 : E3) 4 := mem_ball_zero_iff.2 (by linarith)
      have hsv : s • v ∈ ball (0 : E3) 4 := mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), h1, mul_one]
        exact hs.2)
      exact (hid hG₂ _ hsv).2 (hsat v ((hid hG₂ v hv).1 hm) h1 s hs)
  have hlow' : ∃ h₀ : ℝ, ∀ q ∈ (RibbonPicture.ofGraph G₁.1).ribbons, ‖q.framed.proj‖ ≤ 1 →
      coord 1 q.direction ≠ 0 ∧
        ((∃ c, q.framed.proj ∈ G₁.1.coupon c '' Icc 0 1) → q.framed.proj 1 = h₀) := by
    obtain ⟨c₀, hc₀⟩ := hlow
    refine ⟨c₀, fun q hq hn => ?_⟩
    have hqb : q.framed.proj ∈ ball (0 : E3) 4 := mem_ball_zero_iff.2 (by linarith)
    obtain ⟨hqP, -⟩ := (congrArg RibbonPicture.ribbons hG₁).subset ⟨hq, hqb⟩
    refine ⟨(hc₀ q hqP hn).1, fun ⟨c, p, hp, hpe⟩ => (hc₀ q hqP hn).2 ?_⟩
    exact ⟨_, ((congrArg RibbonPicture.coupons hG₁).subset
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, by simpa only [hpe] using hqb⟩).1, ⟨p, hp⟩, hpe⟩
  -- the second piece as a sum with the sphere
  obtain ⟨θ, hθ, hsU'⟩ := h.chart₂.exists_unitPiece hv₂.2.1.1 G₁ G₂ hrow hT
    (hG₁.symm ▸ hin) (hG₂.symm ▸ hout) hcenter hstar hsat' hlow'
    (hG₂.symm ▸ (RibbonPicture.restrict_image_of_subset h.chart₂.injective h₂ hcb).symm)
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have huU : IsExtendedCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ u :=
    ⟨inferInstanceAs (ConnectedSpace SphereThree),
      ⟨hθ, fun p => .inl ⟨eT, hTc, (PreconnectedSpace.connectedComponent_eq_univ
        (X := SphereThree) p).symm ▸ mem_univ _⟩⟩, .inl (hu θ hθ)⟩
  have hball₁ := RibbonPicture.restrict_image_of_subset h.chart₁.injective h₁ hcb
  have key := h.value_cut_of_projective hsU' hv₂.1 hv₂.2.1.1 ht
    (exists_projective_strand_off h.chart₁ h₁ hd₁ hc₁ hexit₁) ⟨eT, hTc, hpU⟩
    (exists_projective_strand_off h.chart₂ h₂ hd₂ hc₂ hexit₂) hf hQ
    (restrict_ball h.chart₁.injective
      (fun p => (h.chart₁.isLocalDiffeomorph p).mdifferentiableAt (by simp)) hball₁ hbox) hdf hQ
    (restrict_ball toSphereThree_injective
      (fun p => contMDiff_toSphereThree.mdifferentiableAt (by simp)) hin hbox) hdf
    hv hv₁ hv₂ huU
  linear_combination -key

end Canon.ColouredTriple

end
