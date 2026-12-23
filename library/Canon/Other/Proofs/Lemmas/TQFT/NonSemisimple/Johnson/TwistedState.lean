import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Side
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sublevel
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Splitting
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistedClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelDiffeomorphic

/-!
# Split triples twisted on the sublevel

A twist of the sublevel turns a split triple into one on the same manifold, split along the same
level, with the graph pushed forward and the glued class. The state of the new triple is the
relabelled one and the test the old one, glued with the old weight.

## Main results

* `Canon.ColouredTriple.IsSplitState.exists_twisted`
* `Canon.ColouredTriple.IsSublevelTwist.isSplit`
* `Canon.ColouredTriple.IsSublevelTwist.relabel_isDiffeomorphic`,
  `Canon.ColouredTriple.IsSublevelTwist.test_isDiffeomorphic`
* `Canon.ColouredTriple.IsSplitState.weight_eq_of_isGluing`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r) {S : DecoratedSurface r}
  (f : X.manifold.carrier → ℝ) (e : S.surface.carrier → X.manifold.carrier)

variable {X f e} {c : X.LevelClass S e} {W : DecoratedCobordism (DecoratedSurface.empty r) S}
  {N : DecoratedCobordism S (DecoratedSurface.empty r)}
  {jW : W.Carrier → X.manifold.carrier} {jN : N.Carrier → X.manifold.carrier}

variable {L : DecoratedSurface.Relabelling S S} {t : X.manifold.carrier → X.manifold.carrier}
  {V : Set X.manifold.carrier}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}

/-! ### The twisted triple -/

/-- A strand of the pushed graph at a point of the superlevel has there the colour, the framing
vector and, up to a positive factor, the velocity of the first. -/
lemma IsSublevelTwist.exists_strand {φ : S.surface.carrier → S.surface.carrier}
    (ht : X.IsSublevelTwist f e φ t V)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    {s : G.Strand} {u : ℝ} (hu : u ∈ G.domain s) :
    ∃ s₀, ∃ u₀ ∈ X.graph.domain s₀, X.graph.curve s₀ u₀ = G.curve s u ∧
      X.graph.strandColour s₀ = G.strandColour s ∧
      (0 ≤ f (G.curve s u) → ((G.band s u).2 : E3) = (X.graph.band s₀ u₀).2 ∧
        ∃ b : ℝ, 0 < b ∧ (G.velocity s u : E3) = b • (X.graph.velocity s₀ u₀ : E3)) := by
  obtain ⟨s₀, u₀, hu₀, -, hq⟩ := hst.subset
    ((G.mem_strandsAlong_id).2 ⟨s, u, hu, mem_univ _, rfl⟩)
  obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
  obtain ⟨hband, hray⟩ := Prod.mk.inj hq
  have hmem : X.graph.curve s₀ u₀ ∈ X.graph.image := Or.inl (mem_iUnion.2 ⟨s₀, u₀, hu₀, rfl⟩)
  have hpt : X.graph.curve s₀ u₀ = G.curve s u :=
    (ht.apply_of_mem_image _ hmem).symm.trans (congrArg Bundle.TotalSpace.proj hband :).symm
  refine ⟨s₀, u₀, hu₀, hpt, hcol.symm, fun h0 ↦ ?_⟩
  have h0' : 0 ≤ f (X.graph.curve s₀ u₀) := hpt.symm ▸ h0
  obtain ⟨b, hb, hbv⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  refine ⟨?_, b, hb, ?_⟩
  · exact (congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier ↦ (q.2 : E3)) hband).trans
      (ht.mfderiv_eq_id hmem h0' _)
  · have h := hbv.symm
    simp only [one_smul] at h
    exact h.trans (congrArg (fun v : E3 ↦ b • v) (ht.mfderiv_eq_id hmem h0' _))

/-- The twisted class gives every meridian of the pushed graph the degree of its strand: a
meridian is homologous to one on one side of the level. -/
theorem IsSublevelTwist.weightDegree_twistedClass (hs : X.IsSplit S f e)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    (ht : X.IsSublevelTwist f e L.toDiffeomorph t V)
    (him : G.image = X.graph.image) (hcar : EmbeddedRibbonGraph.IsCarriedBy t X.graph G)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hcW : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    (hcN : ∃ (k : C(N.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c' = N.omega)
    (s : G.Strand) (γ : C(Circle, ↥G.imageᶜ))
    (hγ : IsMeridianLoop X.manifold.orientation G.image (G.curve s) (G.domain s) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ)) (G.strandColour s) := by
  have hfin : (f ⁻¹' ({0} : Set ℝ) ∩ G.image).Finite := by
    rw [him, inter_comm, hs.image_inter]
    exact (finite_range _).image _
  obtain ⟨γ', φ, σ, hφ, hσ, hoff, hγ', hclass⟩ := hγ.exists_chart_off
    (isClosed_singleton.preimage hs.contMDiff_fun.continuous) hfin
  refine (congrArg (fun a ↦ UnrolledWeightModule.weightDegree
    (RelativeCohomologyOne.toHomologyHom c' a) (G.strandColour s)) hclass).mp ?_
  obtain ⟨u, hU, hu, hr, hmaps, hus, hul, hfix⟩ := ht.exists_inverse
  have hGV : ∀ y ∈ G.image, y ∈ t '' V := fun y hy ↦
    ⟨y, ht.image_subset (him ▸ hy), ht.apply_of_mem_image y (him ▸ hy)⟩
  obtain ⟨s₀, ρ, hρ, hρc, hρm, hcol, hcur⟩ :=
    (hcar.symm_of_leftInverse hU hGV hus
      (fun y hy ↦ (bijective_differential (hul y (hGV y hy)) (by simp)).injective)
      fun x hx ↦ ⟨(ht.isLocalDiffeomorphAt x (ht.image_subset hx)).mdifferentiableAt (by simp),
        Filter.eventually_of_mem (ht.isOpen.mem_nhds (ht.image_subset hx)) hu⟩).exists_strand s
  have haxis : ∀ z, X.graph.curve s₀ (ρ (σ z)) = φ !₂[0, 0, z] := fun z ↦ by
    have hp : φ !₂[0, 0, z] ∈ X.graph.image := him ▸ (hφ.mem_iff _).2 ⟨by simp, by simp⟩
    rw [← hcur _ (hσ z), ← hφ.axis z]
    exact hfix _ hp
  refine (congrArg (UnrolledWeightModule.weightDegree _) hcol).mp ?_
  have hconn : IsPreconnected (range φ) := isPreconnected_range hφ.continuous
  rcases le_or_gt (f (φ 0)) 0 with h0 | h0
  · have hneg : ∀ x, f (φ x) ≤ 0 := fun x ↦ by
      by_contra! hx
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hconn.intermediate_value ⟨0, rfl⟩ ⟨x, rfl⟩
        hs.contMDiff_fun.continuous.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨h0, hx.le⟩)
      exact hoff y hy
    have hmem : ∀ x, φ x ∈ t '' V := fun x ↦
      image_mono ht.sublevel_subset (ht.image_sublevel.superset (hneg x))
    let ψ := u ∘ φ
    have hψ : ∀ x, t (ψ x) = φ x := fun x ↦ hr _ (hmem x)
    have hψl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x ↦
      (hφ.localDiffeomorph x).comp (K := 𝓡 3) (P := X.manifold.carrier) (hul _ (hmem x))
    have hψK : ∀ x, ψ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x ↦ by
      rw [show ψ x ∈ X.graph.image ↔ t (ψ x) ∈ X.graph.image from
        (ht.apply_mem_image_iff (hmaps (hmem x))).symm, hψ, ← him]
      exact hφ.mem_iff x
    have hψn : ∀ x, f (ψ x) ≤ 0 := fun x ↦
      (ht.nonpos_iff (hmaps (hmem x))).1 ((congrArg f (hψ x)).trans_le (hneg x))
    let p : Circle → E3 := fun w ↦ !₂[(w : ℂ).re, (w : ℂ).im, 0]
    have hp : Continuous p := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ by fin_cases j <;> simp <;> fun_prop)
    let γ₁ : C(Circle, ↥X.graph.imageᶜ) := ⟨fun w ↦ ⟨ψ (p w), fun h ↦ by
        obtain ⟨a, b⟩ := (hψK _).1 h
        simp [p] at a b
        exact Circle.coe_ne_zero w (Complex.ext a b)⟩,
      ((continuous_iff_continuousAt.2 fun x ↦ (hψl x).contMDiffAt.continuousAt).comp
        hp).subtype_mk _⟩
    obtain ⟨γ₀, hγ₀⟩ := hW.exists_lift γ₁ fun w ↦ hψn _
    rw [hW.toHomologyHom_twistedClass hc hcW γ₀ γ₁ γ' (fun w ↦ (hγ₀ w).symm)
      fun w ↦ (hγ' w).trans ((hψ _).symm.trans (congrArg t (hγ₀ w).symm))]
    refine hs.isCompatible s₀ γ₁ ⟨ψ, hψl, fun x y h ↦ hφ.injective
      ((hψ x).symm.trans ((congrArg t h).trans (hψ y))), fun x ↦ ?_, hψK,
      ⟨ρ ∘ σ, hρ.comp hφ.strictMono, hρc.comp hφ.continuous_param,
        fun z ↦ ⟨hρm (hσ z), ?_⟩⟩, fun w ↦ rfl⟩
    · refine PreservesOrientationAt.of_comp_left (g := t)
        (ht.preservesOrientationAt _ (hmaps (hmem x))) ?_
        ((ht.isLocalDiffeomorphAt _ (hmaps (hmem x))).mdifferentiableAt (by simp))
        ((hψl x).mdifferentiableAt (by simp))
      rw [show t ∘ ψ = φ from funext hψ]
      exact hφ.oriented x
    · show u (φ _) = _
      rw [hfix _ (him ▸ (hφ.mem_iff _).2 ⟨by simp, by simp⟩)]
      exact (haxis z).symm
  · have hpos : ∀ x, 0 ≤ f (φ x) := fun x ↦ by
      by_contra! hx
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hconn.intermediate_value ⟨x, rfl⟩ ⟨0, rfl⟩
        hs.contMDiff_fun.continuous.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hx.le, h0.le⟩)
      exact hoff y hy
    let γ₁ : C(Circle, ↥X.graph.imageᶜ) := ⟨fun w ↦ ⟨(γ' w).1, him ▸ (γ' w).2⟩,
      (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
    rw [hN.toHomologyHom_twistedClass hc hcN γ₁ γ'
      (fun w ↦ by show 0 ≤ f (γ' w).1; rw [hγ']; exact hpos _) fun w ↦ rfl]
    exact hs.isCompatible s₀ γ₁ ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented,
      fun x ↦ him ▸ hφ.mem_iff x, ⟨ρ ∘ σ, hρ.comp hφ.strictMono, hρc.comp hφ.continuous_param,
        fun z ↦ ⟨hρm (hσ z), (haxis z).symm⟩⟩, hγ'⟩

/-- The pushed graph crosses the level as the first does. -/
theorem IsSublevelTwist.crossing_twisted {φ : S.surface.carrier → S.surface.carrier}
    (hs : X.IsSplit S f e) (ht : X.IsSublevelTwist f e φ t V)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    (i : Fin S.numPoints) (s : G.Strand) (u : ℝ) (hu : u ∈ G.domain s)
    (hp : G.curve s u = e (S.point i).proj) :
    G.strandColour s = S.colour i ∧
      0 < (if S.sign i then (-1 : ℝ) else 1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (S.point i).proj) (G.velocity s u) ∧
      ∃ a : ℝ, 0 < a ∧ ((G.band s u).2 : E3) =
        a • differential (𝓡 2) (𝓡 3) e (S.point i).proj
          ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2) := by
  obtain ⟨s₀, u₀, hu₀, hpt, hcol, hdir⟩ := ht.exists_strand hst hu
  obtain ⟨hcol', hvel, a, ha, hband⟩ := hs.crossing i s₀ u₀ hu₀ (hpt.trans hp)
  have h0 : f (G.curve s u) = 0 := by
    rw [hp]; exact hs.range_param.subset ⟨_, rfl⟩
  obtain ⟨hb, b, hb0, hv⟩ := hdir h0.ge
  refine ⟨hcol.symm.trans hcol', ?_, a, ha, hb.trans hband⟩
  rw [hv, map_smul, smul_eq_mul, mul_left_comm]
  exact mul_pos hb0 hvel

/-- The twisted triple is admissible on the sublevel. -/
theorem IsSublevelTwist.admissible_twistedClass (hs : X.IsSplit S f e)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (hW : X.IsSplitState S f e c W jW) (ht : X.IsSublevelTwist f e L.toDiffeomorph t V)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hcW : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    (x : X.manifold.carrier) (hx : f x ≤ 0) :
    (∃ s, Projective (G.strandColour s) ∧ ∃ u ∈ G.domain s,
      G.curve s u ∈ connectedComponentIn {p | f p ≤ 0} x) ∨
    ∃ γ : C(Circle, ↥G.imageᶜ),
      (∀ w, (γ w : X.manifold.carrier) ∈ connectedComponentIn {p | f p ≤ 0} x) ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom c' (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨z, hz, rfl⟩ := ht.image_sublevel.superset hx
  have hcont : ContinuousOn t {p | f p ≤ 0} := fun p hp ↦
    (ht.continuousAt (ht.sublevel_subset hp)).continuousWithinAt
  have hsub : t '' connectedComponentIn {p | f p ≤ 0} z ⊆
      connectedComponentIn {p | f p ≤ 0} (t z) :=
    (isPreconnected_connectedComponentIn.image t
      (hcont.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans ht.image_sublevel.subset)
  rcases hs.admissible z hz with ⟨s₀, hproj, u₀, hu₀, hmem⟩ | ⟨γ, hγ, hne⟩
  · obtain ⟨s, u, hu, -, hq⟩ := hst.superset ⟨s₀, u₀, hu₀, mem_univ _, rfl⟩
    obtain ⟨hcol, hband⟩ := Prod.mk.inj hq
    have hpt : G.curve s u = t (X.graph.curve s₀ u₀) :=
      (congrArg (fun q ↦ q.1.proj) hband :).symm
    exact Or.inl ⟨s, show Projective (G.strandColour s) from hcol ▸ hproj, u, hu,
      hsub ⟨_, hmem, hpt.symm⟩⟩
  · have hsl : ∀ w, f (γ w) ≤ 0 := fun w ↦ connectedComponentIn_subset {p | f p ≤ 0} z (hγ w)
    obtain ⟨γ₀, hγ₀⟩ := hW.exists_lift γ hsl
    obtain ⟨k, h, hk, -⟩ := id hcW
    refine Or.inr ⟨k.comp γ₀, fun w ↦ hsub ⟨_, hγ w, ?_⟩, fun m ↦ ?_⟩
    · exact (congrArg t (hγ₀ w).symm).trans (hk (γ₀ w)).symm
    · rw [hW.toHomologyHom_twistedClass hc hcW γ₀ γ (k.comp γ₀) (fun w ↦ (hγ₀ w).symm)
        fun w ↦ hk (γ₀ w)]
      exact hne m

/-- The twist turns a split triple into a split triple. -/
theorem IsSublevelTwist.isSplit (hs : X.IsSplit S f e)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    (ht : X.IsSublevelTwist f e L.toDiffeomorph t V) (hG : G.numEnds = 0)
    (him : G.image = X.graph.image) (hcar : EmbeddedRibbonGraph.IsCarriedBy t X.graph G)
    (hcp : G.couponsAlong id = X.graph.couponsAlong t)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    {c' : RelativeCohomologyOne ↥G.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (e '' range S.basePoint))}
    (hcW : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    (hcN : ∃ (k : C(N.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c' = N.omega) :
    (⟨X.manifold, G, hG, RelativeCohomologyOne.toHomologyHom c'⟩ : ColouredTriple r).IsSplit
      S f e where
  contMDiff_fun := hs.contMDiff_fun
  contMDiff_param := hs.contMDiff_param
  injective_param := hs.injective_param
  injective_differential := hs.injective_differential
  range_param := hs.range_param
  differential_ne_zero := hs.differential_ne_zero
  outward := hs.outward
  image_inter := (congrArg (· ∩ f ⁻¹' {0}) him).trans hs.image_inter
  coupon_ne_zero k q hq := by
    obtain ⟨k₀, hk₀⟩ := hcp.subset ⟨k, rfl⟩
    have h : t (X.graph.coupon k₀ q) = G.coupon k q :=
      congrFun (congrArg Prod.snd hk₀) ⟨q, hq⟩
    rw [ht.apply_of_mem_image _ (Or.inr (mem_iUnion.2 ⟨k₀, q, hq, rfl⟩))] at h
    exact h ▸ hs.coupon_ne_zero k₀ q hq
  crossing i s u hu hp := IsSublevelTwist.crossing_twisted (X := X) hs ht hst i s u hu hp
  isCompatible := ht.weightDegree_twistedClass hs hc hW hN him hcar hcW hcN
  omega_param j hj z := by
    obtain ⟨k, h, hk, he⟩ := hcN
    have hjk : j = k.comp N.inPunctured := ContinuousMap.ext fun y ↦ Subtype.ext
      ((hj y).trans ((hN.apply_inFace y).symm.trans (hk (N.inPunctured y)).symm))
    show RelativeCohomologyOne.toHomologyHom c' (singularHomologyMap 1 j z) = _
    rw [hjk, singularHomologyMap_comp, ← RelativeCohomologyOne.toHomologyHom_map k h, he,
      ← RelativeCohomologyOne.toHomologyHom_map N.inPunctured N.mapsTo_inPunctured,
      N.map_inPunctured_omega]
  admissible := ht.admissible_twistedClass hs hc hW hst hcW

/-! ### The halves of the twisted triple -/

/-- In a region the pushed graph covers what the first covers along the twist over that region. -/
lemma IsSublevelTwist.strandsAlong_eq {φ : S.surface.carrier → S.surface.carrier}
    (ht : X.IsSublevelTwist f e φ t V)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    (U : Set X.manifold.carrier) :
    G.strandsAlong (𝓡 3) id U = X.graph.strandsAlong (𝓡 3) t U := by
  have hfix : ∀ s, ∀ u ∈ X.graph.domain s, t (X.graph.curve s u) = X.graph.curve s u :=
    fun s u hu ↦ ht.apply_of_mem_image _ (Or.inl (mem_iUnion.2 ⟨s, u, hu, rfl⟩))
  ext q
  constructor
  · rintro ⟨s, u, hu, hU, rfl⟩
    obtain ⟨s₀, u₀, hu₀, -, hq⟩ := hst.subset ⟨s, u, hu, mem_univ _, rfl⟩
    refine ⟨s₀, u₀, hu₀, ?_, hq⟩
    have hp : G.curve s u = t (X.graph.curve s₀ u₀) := congrArg (fun d ↦ d.2.1.proj) hq
    rwa [← hfix s₀ u₀ hu₀, ← hp]
  · rintro ⟨s₀, u₀, hu₀, hU, rfl⟩
    obtain ⟨s, u, hu, -, hq⟩ := hst.superset ⟨s₀, u₀, hu₀, mem_univ _, rfl⟩
    have hp : t (X.graph.curve s₀ u₀) = G.curve s u := congrArg (fun d ↦ d.2.1.proj) hq
    exact ⟨s, u, hu, by rwa [← hp, hfix s₀ u₀ hu₀], hq⟩

/-- In the superlevel the pushed graph covers what the first covers. -/
lemma IsSublevelTwist.strandsAlong_superlevel {φ : S.surface.carrier → S.surface.carrier}
    (ht : X.IsSublevelTwist f e φ t V)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ) :
    G.strandsAlong (𝓡 3) id {x | 0 ≤ f x} = X.graph.strandsAlong (𝓡 3) id {x | 0 ≤ f x} := by
  rw [ht.strandsAlong_eq hst]
  have key : ∀ s, ∀ u ∈ X.graph.domain s, 0 ≤ f (X.graph.curve s u) →
      ((X.graph.strandColour s, ⟨t (X.graph.curve s u),
          differential (𝓡 3) (𝓡 3) t (X.graph.curve s u) (X.graph.band s u).2⟩,
          (fun a : ℝ ↦ a • differential (𝓡 3) (𝓡 3) t (X.graph.curve s u)
            (X.graph.velocity s u)) '' Ioi 0) :
          UnrolledWeightModule r × TangentBundle (𝓡 3) X.manifold.carrier × Set E3) =
        (X.graph.strandColour s, ⟨id (X.graph.curve s u),
          differential (𝓡 3) (𝓡 3) id (X.graph.curve s u) (X.graph.band s u).2⟩,
          (fun a : ℝ ↦ a • differential (𝓡 3) (𝓡 3) id (X.graph.curve s u)
            (X.graph.velocity s u)) '' Ioi 0) := fun s u hu h0 ↦ by
    have hm : X.graph.curve s u ∈ X.graph.image := Or.inl (mem_iUnion.2 ⟨s, u, hu, rfl⟩)
    have hd : ∀ v : E3, (differential (𝓡 3) (𝓡 3) t (X.graph.curve s u) v : E3) =
        differential (𝓡 3) (𝓡 3) id (X.graph.curve s u) v := fun v ↦ by
      rw [differential, (ht.eventuallyEq_id _ hm h0).mfderiv_eq, differential]
    exact Prod.ext rfl (Prod.ext
      (Bundle.TotalSpace.ext (ht.apply_of_mem_image _ hm) (heq_of_eq (hd _)))
      (image_congr fun a _ ↦ congrArg (fun v : E3 ↦ a • v) (hd _)))
  ext q
  constructor
  · rintro ⟨s, u, hu, hU, rfl⟩
    exact ⟨s, u, hu, hU, key s u hu hU⟩
  · rintro ⟨s, u, hu, hU, rfl⟩
    exact ⟨s, u, hu, hU, (key s u hu hU).symm⟩

/-- The pushed graph has the coupons of the first. -/
lemma IsSublevelTwist.couponsAlong_eq {φ : S.surface.carrier → S.surface.carrier}
    (ht : X.IsSublevelTwist f e φ t V) (hcp : G.couponsAlong id = X.graph.couponsAlong t) :
    G.couponsAlong id = X.graph.couponsAlong id :=
  hcp.trans <| congrArg range <| funext fun k ↦ Prod.ext rfl <| funext fun q ↦
    ht.apply_of_mem_image _ (Or.inr (mem_iUnion.2 ⟨k, q.1, q.2, rfl⟩))

variable {hG : G.numEnds = 0}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {c' : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).LevelClass S e}

/-- The state of the twisted triple is the relabelled state. -/
theorem IsSublevelTwist.relabel_isDiffeomorphic (ht : X.IsSublevelTwist f e L.toDiffeomorph t V)
    (hW : X.IsSplitState S f e c W jW) (him : G.image = X.graph.image)
    (hcp : G.couponsAlong id = X.graph.couponsAlong t)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    (hcW : ∃ (k : C(W.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = t (jW p.1)) ∧
        RelativeCohomologyOne.map k h c' = W.omega)
    {W₁ : DecoratedCobordism (DecoratedSurface.empty r) S}
    {j₁ : W₁.Carrier → X.manifold.carrier}
    (hW₁ : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplitState S f e c' W₁ j₁) :
    (W.relabel L).IsDiffeomorphic W₁ := by
  have hV : ∀ p, jW p ∈ V := fun p ↦ ht.sublevel_subset (hW.apply_nonpos p)
  have hl := fun p ↦ ht.isLocalDiffeomorphAt _ (hV p)
  have hjb : ∀ p, Bijective (mfderiv (collarModel 2) (𝓡 3) jW p) := fun p ↦
    (hW.isOrientationPreserving p).bijective
  have hjb₁ : ∀ p, Bijective (mfderiv (collarModel 2) (𝓡 3) j₁ p) := fun p ↦
    (hW₁.isOrientationPreserving p).bijective
  have hd : MDifferentiable (collarModel 2) (𝓡 3) jW := hW.contMDiff.mdifferentiable (by simp)
  have hd₁ : MDifferentiable (collarModel 2) (𝓡 3) j₁ := hW₁.contMDiff.mdifferentiable (by simp)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv (I := collarModel 2)
    (I' := collarModel 2) (j := t ∘ jW) (k := j₁)
    (fun p ↦ (hl p).contMDiffAt.comp p (hW.contMDiff p))
    (fun p q h ↦ hW.injective (ht.injOn (hV p) (hV q) h))
    (fun p ↦ by
      rw [mfderiv_comp p ((hl p).mdifferentiableAt (by simp)) (hd p)]
      exact (bijective_differential (hl p) (by simp)).comp (hjb p))
    hW₁.contMDiff hW₁.injective hjb₁
    (by erw [range_comp, hW.range_eq, ht.image_sublevel, hW₁.range_eq])
  have hface : ∀ y, Φ (W.bordism.outFace y) = W₁.bordism.outFace (L.toDiffeomorph y) := fun y ↦
    hW₁.injective <| (hΦ _).trans <| ((congrArg t (hW.apply_outFace y)).trans
      (ht.apply_param y)).trans (hW₁.apply_outFace _).symm
  have hmem : ∀ p, Φ p ∈ W₁.graph.image ↔ p ∈ W.graph.image := fun p ↦ by
    erw [← hW₁.apply_mem_image_iff, hΦ, him, ← hW.apply_mem_image_iff]
    exact ht.apply_mem_image_iff (hV p)
  let k : C(W.Complement, W₁.Complement) :=
    ⟨fun p ↦ ⟨Φ p.1, fun h ↦ p.2 ((hmem _).1 h)⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' W₁.basePoints) := by
    rintro p (⟨x, -, -⟩ | ⟨y, hy, hp⟩)
    · exact Empty.elim x
    · exact Or.inr ⟨_, L.range_basePoint.subset ⟨y, hy, rfl⟩,
        (hface y).symm.trans (congrArg Φ hp)⟩
  obtain ⟨k₁, h₁, hk₁, he₁⟩ := hW₁.exists_map_class
  obtain ⟨k', h', hk', he'⟩ := hcW
  refine DecoratedCobordism.relabel_isDiffeomorphic W W₁ L
    (hW.weight_eq.trans hW₁.weight_eq.symm) Φ (fun p ↦ ?_) hface ?_ k hk (fun _ ↦ rfl) ?_
  · refine PreservesOrientationAt.of_comp_left (g := j₁) (hW₁.isOrientationPreserving _) ?_
      (hd₁ _) (Φ.mdifferentiable (by simp) p)
    rw [show j₁ ∘ Φ = t ∘ jW from funext hΦ]
    exact (ht.preservesOrientationAt _ (hV p)).comp (hW.isOrientationPreserving p)
      ((hl p).mdifferentiableAt (by simp)) (hd p)
  · refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq Φ.contMDiff Φ.injective
      (fun p ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective)
      (EmbeddedRibbonGraph.strandsAlong_eq_of_comp (Φ.mdifferentiable (by simp))
        mdifferentiable_id hd₁ hW₁.injective (fun y ↦ (hjb₁ y).injective) ?_) ?_
    · rw [show j₁ ∘ Φ = t ∘ jW from funext hΦ, comp_id, EmbeddedRibbonGraph.strandsAlong_comp_congr
        (g := t) (fun s u _ _ ↦ ⟨hd _, (hl _).mdifferentiableAt (by simp)⟩)
        (fun s u hu _ ↦ ⟨mdifferentiableAt_id, (ht.isLocalDiffeomorphAt _
          (ht.image_subset (Or.inl (mem_iUnion.2 ⟨s, u, hu, rfl⟩)))).mdifferentiableAt (by simp)⟩)
        hW.strandsAlong_eq]
      exact (ht.strandsAlong_eq hst _).symm.trans hW₁.strandsAlong_eq.symm
    · refine Injective.image_injective (f := fun q ↦ (q.1, j₁ ∘ q.2)) ?_ ?_
      · exact injective_id.prodMap hW₁.injective.comp_left
      · rw [← W.graph.couponsAlong_comp Φ j₁, ← W₁.graph.couponsAlong_comp id j₁,
          show j₁ ∘ Φ = t ∘ jW from funext hΦ, comp_id]
        refine (congrArg range (funext fun i ↦ Prod.ext rfl (funext fun q ↦
          ht.apply_of_mem_image _ ((hW.apply_mem_image_iff _).2
            (Or.inr (mem_iUnion.2 ⟨i, q.1, q.2, rfl⟩))))) :
          W.graph.couponsAlong (t ∘ jW) = W.graph.couponsAlong jW).trans ?_
        refine hW.couponsAlong_eq.trans ?_
        erw [hW₁.couponsAlong_eq, ht.couponsAlong_eq hcp]
  · rw [← he₁, ← he', RelativeCohomologyOne.map_map]
    obtain rfl : k₁.comp k = k' := ContinuousMap.ext fun p ↦
      Subtype.ext ((hk₁ _).trans ((hΦ _).trans (hk' p).symm))
    rfl

/-- The test of the twisted triple is that of the first. -/
theorem IsSublevelTwist.test_isDiffeomorphic {φ : S.surface.carrier → S.surface.carrier}
    (ht : X.IsSublevelTwist f e φ t V)
    (hN : X.IsSplitTest S f e c N jN) (him : G.image = X.graph.image)
    (hcp : G.couponsAlong id = X.graph.couponsAlong t)
    (hst : G.strandsAlong (𝓡 3) id univ = X.graph.strandsAlong (𝓡 3) t univ)
    (hcN : ∃ (k : C(N.Complement, ↥G.imageᶜ))
      (h : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' (e '' range S.basePoint))),
      (∀ p, (k p : X.manifold.carrier) = jN p.1) ∧ RelativeCohomologyOne.map k h c' = N.omega)
    {N₁ : DecoratedCobordism S (DecoratedSurface.empty r)}
    {j₁ : N₁.Carrier → X.manifold.carrier}
    (hN₁ : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplitTest S f e c' N₁ j₁) :
    N.IsDiffeomorphic N₁ := by
  have hjb : ∀ p, Bijective (mfderiv (collarModel 2) (𝓡 3) jN p) := fun p ↦
    (hN.isOrientationPreserving p).bijective
  have hjb₁ : ∀ p, Bijective (mfderiv (collarModel 2) (𝓡 3) j₁ p) := fun p ↦
    (hN₁.isOrientationPreserving p).bijective
  have hd₁ : MDifferentiable (collarModel 2) (𝓡 3) j₁ := hN₁.contMDiff.mdifferentiable (by simp)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv (I := collarModel 2)
    (I' := collarModel 2) hN.contMDiff hN.injective hjb hN₁.contMDiff hN₁.injective hjb₁
    (hN.range_eq.trans hN₁.range_eq.symm)
  have hmem : ∀ p, Φ p ∈ N₁.graph.image ↔ p ∈ N.graph.image := fun p ↦ by
    erw [← hN₁.apply_mem_image_iff, hΦ, him, ← hN.apply_mem_image_iff]
  have hface : ∀ y, Φ (N.bordism.inFace y) = N₁.bordism.inFace y := fun y ↦
    hN₁.injective <| (hΦ _).trans <| (hN.apply_inFace y).trans (hN₁.apply_inFace y).symm
  let k : C(N.Complement, N₁.Complement) :=
    ⟨fun p ↦ ⟨Φ p.1, fun h ↦ p.2 ((hmem _).1 h)⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' N₁.basePoints) := by
    rintro p (⟨y, hy, hp⟩ | ⟨x, -, -⟩)
    · exact Or.inl ⟨y, hy, (hface y).symm.trans (congrArg Φ hp)⟩
    · exact Empty.elim x
  obtain ⟨k₁, h₁, hk₁, he₁⟩ := hN₁.exists_map_class
  obtain ⟨k', h', hk', he'⟩ := hcN
  refine ⟨hN.weight_eq.trans hN₁.weight_eq.symm, Φ, fun p ↦ ?_, hface,
    fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x, ?_,
    k, hk, fun _ ↦ rfl, ?_⟩
  · refine PreservesOrientationAt.of_comp_left (g := j₁) (hN₁.isOrientationPreserving _) ?_
      (hd₁ _) (Φ.mdifferentiable (by simp) p)
    rw [show j₁ ∘ Φ = jN from funext hΦ]
    exact hN.isOrientationPreserving p
  · refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq Φ.contMDiff Φ.injective
      (fun p ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective)
      (EmbeddedRibbonGraph.strandsAlong_eq_of_comp (Φ.mdifferentiable (by simp))
        mdifferentiable_id hd₁ hN₁.injective (fun y ↦ (hjb₁ y).injective) ?_) ?_
    · rw [show j₁ ∘ Φ = jN from funext hΦ, comp_id, hN.strandsAlong_eq]
      exact (ht.strandsAlong_superlevel hst).symm.trans hN₁.strandsAlong_eq.symm
    · refine Injective.image_injective (f := fun q ↦ (q.1, j₁ ∘ q.2)) ?_ ?_
      · exact injective_id.prodMap hN₁.injective.comp_left
      · rw [← N.graph.couponsAlong_comp Φ j₁, ← N₁.graph.couponsAlong_comp id j₁,
          show j₁ ∘ Φ = jN from funext hΦ, comp_id, hN.couponsAlong_eq]
        erw [hN₁.couponsAlong_eq, ht.couponsAlong_eq hcp]
  · rw [← he₁, ← he', RelativeCohomologyOne.map_map]
    obtain rfl : k₁.comp k = k' := ContinuousMap.ext fun p ↦
      Subtype.ext ((hk₁ _).trans ((hΦ _).trans (hk' p).symm))
    rfl

/-- Halves of two triples on one manifold split along one level glue with one weight. -/
theorem IsSplitState.weight_eq_of_isGluing (hW : X.IsSplitState S f e c W jW)
    (hN : X.IsSplitTest S f e c N jN)
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hgl : DecoratedCobordism.IsGluing W N C)
    {W₁ : DecoratedCobordism (DecoratedSurface.empty r) S}
    {N₁ : DecoratedCobordism S (DecoratedSurface.empty r)}
    {jW₁ : W₁.Carrier → X.manifold.carrier} {jN₁ : N₁.Carrier → X.manifold.carrier}
    (hW₁ : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplitState S f e c' W₁ jW₁)
    (hN₁ : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplitTest S f e c' N₁ jN₁)
    {C₁ : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hgl₁ : DecoratedCobordism.IsGluing W₁ N₁ C₁) : C₁.weight = C.weight := by
  obtain ⟨Φ, -, -, hΦ⟩ := hW.exists_diffeomorph hW₁
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv (I := collarModel 2)
    (I' := collarModel 2) hN.contMDiff hN.injective
    (fun p ↦ (hN.isOrientationPreserving p).bijective) hN₁.contMDiff hN₁.injective
    (fun p ↦ (hN₁.isOrientationPreserving p).bijective) (hN.range_eq.trans hN₁.range_eq.symm)
  rw [hgl.1, hgl₁.1, hW.weight_eq, hN.weight_eq, hW₁.weight_eq, hN₁.weight_eq,
    Bordism.pushLagrangian_eq_of_homeomorph (W' := W₁.bordism) Φ.toHomeomorph
      (fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x)
      (fun y ↦ hΦ y),
    Bordism.pullLagrangian_eq_of_homeomorph (W' := N₁.bordism) Ψ.toHomeomorph
      (fun y ↦ hN₁.injective ((hΨ _).trans
        ((hN.apply_inFace y).trans (hN₁.apply_inFace y).symm)))
      (fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x)]

/-- A split triple twisted on the sublevel along a relabelling: a triple on the same manifold,
split along the same level, whose graph is the image of the first, whose state is the relabelled
one and whose test is the old one, glued with the old weight. Its class takes the old values on
loops in the superlevel and on loops in the sublevel that the twist fixes; on a loop of an arc
above and a fixed arc below it changes by what the relabelling does to paths from the base points
to the two ends. -/
theorem IsSplitState.exists_twisted [ConnectedSpace X.manifold.carrier]
    [Nonempty S.surface.carrier] (hs : X.IsSplit S f e)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hgl : DecoratedCobordism.IsGluing W N C) (L : DecoratedSurface.Relabelling S S)
    (ht : X.IsSublevelTwist f e L.toDiffeomorph t V) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG : G.numEnds = 0)
      (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      G.image = X.graph.image ∧ EmbeddedRibbonGraph.IsCarriedBy t X.graph G ∧
      (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplit S f e ∧
      (∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥G.imageᶜ)),
        (∀ w, (γ' w : X.manifold.carrier) = γ w) →
        ((∀ w, 0 ≤ f (γ w)) ∨ ∀ w, f (γ w) ≤ 0 ∧ t (γ w) = γ w) →
          ω' (loopHomologyClass γ') = X.omega (loopHomologyClass γ)) ∧
      (∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥G.imageᶜ)),
        (∀ w, (γ' w : X.manifold.carrier) = γ w) →
        (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ f (γ w)) →
        (∀ w : Circle, (w : ℂ).im ≤ 0 → f (γ w) ≤ 0 ∧ t (γ w) = γ w) →
        ∀ (x₀ x₁ b₀ b₁ : S.Punctured) (h₀ : b₀ ∈ S.baseSet) (h₁ : b₁ ∈ S.baseSet),
          (γ 1 : X.manifold.carrier) = e x₀ →
          (γ (Circle.exp Real.pi) : X.manifold.carrier) = e x₁ →
          ∀ (δ₀ : Path b₀ x₀) (δ₁ : Path b₁ x₁) (k₀ : L.punctured x₀ = x₀)
            (k₁ : L.punctured x₁ = x₁),
            ω' (loopHomologyClass γ') = X.omega (loopHomologyClass γ) +
              (RelativeCohomologyOne.pathValue
                (((δ₁.map L.punctured.continuous).cast rfl k₁.symm).trans δ₁.symm)
                (L.mapsTo_punctured h₁) h₁ S.omega -
              RelativeCohomologyOne.pathValue
                (((δ₀.map L.punctured.continuous).cast rfl k₀.symm).trans δ₀.symm)
                (L.mapsTo_punctured h₀) h₀ S.omega)) ∧
      ∃ (W₁ : DecoratedCobordism (DecoratedSurface.empty r) S)
        (N₁ : DecoratedCobordism S (DecoratedSurface.empty r))
        (C₁ : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
        (ι : X.manifold.carrier → C₁.Carrier),
        (W.relabel L).IsDiffeomorphic W₁ ∧ N.IsDiffeomorphic N₁ ∧
          DecoratedCobordism.IsGluing W₁ N₁ C₁ ∧
          C₁.IsComponentDecomposition (n := 1) (fun _ ↦ ⟨X.manifold, G, hG, ω'⟩) (fun _ ↦ ι) ∧
          C₁.weight = C.weight := by
  obtain ⟨G, hG, him, hcar, hcp, hst⟩ := ht.exists_graph
  obtain ⟨c', hcW, hcN⟩ := hW.exists_twistedClass hs hN ht him
  have hs' := ht.isSplit hs hc hW hN hG him hcar hcp hst hcW hcN
  let X' : ColouredTriple r := ⟨X.manifold, G, hG, RelativeCohomologyOne.toHomologyHom c'⟩
  have : ConnectedSpace X'.manifold.carrier := ‹ConnectedSpace X.manifold.carrier›
  obtain ⟨W₁, N₁, C₁, j₁, j₂, hW₁, hN₁, hgl₁, ι, hdec⟩ :=
    hs'.exists_isGluing (X := X') (c := c') rfl
  refine ⟨G, hG, RelativeCohomologyOne.toHomologyHom c', him, hcar, hs', fun γ γ' hγ' hside ↦ ?_,
    fun γ γ' hγ' hup hdown x₀ x₁ b₀ b₁ h₀ h₁ hx₀ hx₁ δ₀ δ₁ k₀ k₁ ↦
      hW.toHomologyHom_twistedClass_arcs hN hc ht hcW hcN γ γ' hγ' hup hdown x₀ x₁ b₀ b₁ h₀ h₁
        hx₀ hx₁ δ₀ δ₁ k₀ k₁,
    W₁, N₁, C₁, ι, ht.relabel_isDiffeomorphic hW him hcp hst hcW hW₁,
    ht.test_isDiffeomorphic hN him hcp hst hcN hN₁, hgl₁, hdec,
    hW.weight_eq_of_isGluing hN hgl hW₁ hN₁ hgl₁⟩
  rcases hside with h | h
  · exact hN.toHomologyHom_twistedClass hc hcN γ γ' h hγ'
  · obtain ⟨γ₀, hγ₀⟩ := hW.exists_lift γ fun w ↦ (h w).1
    exact hW.toHomologyHom_twistedClass hc hcW γ₀ γ γ' (fun w ↦ (hγ₀ w).symm)
      fun w ↦ (hγ' w).trans ((h w).2.symm.trans (congrArg t (hγ₀ w).symm))

end Canon.ColouredTriple

end
