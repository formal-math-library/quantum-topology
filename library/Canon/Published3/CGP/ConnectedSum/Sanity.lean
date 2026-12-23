/-
Tests for connected sums of triples.
-/
import Canon.Lemmas.Links3.Knot.GreatCircleRibbon
import Canon.Lemmas.Links3.Knot.RoundLink
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Bordism.Monoidal
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold3.ConnectedSum.Sanity
import Canon.Published3.CGP.ConnectedSum

/-!
# Tests for connected sums of triples

* The manifold of a connected sum is a connected sum of manifolds, and without graphs and classes
  the two notions agree: `isConnectedSum_of_isSphereSum`, `isSphereSum_emptyTriple_iff`.
* A sum has ribbons only where the summands have some: `strands_eq_empty_of_isSphereSum`.
* The self-sum of a disjoint union, along a ball in each part, is the connected sum:
  `isSelfSum_emptyTriple_sum`; an example is `isSelfSum_sphere`.
* A ball that contains a whole unknot cannot be removed: `not_meetsBall_unknot`.
* The great circle meets the balls around its points in unknotted arcs, and the 3-sphere with this
  unknot is its own connected sum with itself along an edge: `meetsBall_roundGraph`,
  `isSphereSum_unknot`.
-/

namespace Published3.ConnectedSumSanity

open AlgebraicTopology CategoryTheory Metric RibbonGraphB Set BordismB
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open scoped Manifold ContDiff

variable {r : ℕ} [NeZero r] {e : Option (WeightModuleB r)} {X X₁ X₂ Y : ColouredTriple r}
  {M N P : ClosedOrientedManifold 3}

/-- The manifold of a connected sum of triples is a connected sum of their manifolds. -/
theorem isConnectedSum_of_isSphereSum (h : ColouredTriple.IsSphereSum e X₁ X₂ Y) :
    Manifold3.IsConnectedSum X₁.manifold.orientation X₂.manifold.orientation
      Y.manifold.orientation := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact Manifold3.isConnectedSum_of_mapsInto h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-- A connected sum of two triples without ribbons has no ribbons. -/
theorem strands_eq_empty_of_isSphereSum (h : ColouredTriple.IsSphereSum e X₁ X₂ Y)
    (h₁ : X₁.graph.strands = ∅) (h₂ : X₂.graph.strands = ∅) : Y.graph.strands = ∅ := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, -,
    ⟨hX₁, -⟩, ⟨hX₂, -⟩⟩ := h
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hL : z.1 ∉ j₁ '' (i₁ '' ball 0 1)ᶜ := fun hm => by
    obtain ⟨_, ⟨hw, -⟩, -⟩ := hX₁.subset ⟨hz, hm⟩
    exact h₁.subset hw
  have hR : z.1 ∉ j₂ '' (i₂ '' ball 0 1)ᶜ := fun hm => by
    obtain ⟨_, ⟨hw, -⟩, -⟩ := hX₂.subset ⟨hz, hm⟩
    exact h₂.subset hw
  have key : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, v ≠ 0 →
      EuclideanGeometry.inversion 0 1 v ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v hv hv0 hw => by
      rw [mem_ball, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow,
        div_lt_one (norm_pos_iff.2 hv0)] at hw
      exact hw.not_gt (mem_ball_zero_iff.1 hv)
  rcases h12.symm ▸ mem_univ z.1 with ⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩
  · by_cases hb : x ∈ i₁ '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hb
      have hv0 : v ≠ 0 := fun h => hx (congrArg i₁ h)
      exact hR ⟨_, fun ⟨w, hw, hwv⟩ => key v hv hv0 (h4 hwv ▸ hw), (h14 v hv0).symm.trans hxz⟩
    · exact hL ⟨x, hb, hxz⟩
  · by_cases hb : x ∈ i₂ '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hb
      have hv0 : v ≠ 0 := fun h => hx (congrArg i₂ h)
      have h := h14 _ (Manifold3.ConnectedSumTest.inversion_ne_zero hv0)
      rw [EuclideanGeometry.inversion_inversion _ one_ne_zero] at h
      exact hL ⟨_, fun ⟨w, hw, hwv⟩ => key v hv hv0 (h2 hwv ▸ hw), h.trans hxz⟩
    · exact hR ⟨x, hb, hxz⟩

variable (r) in
/-- The triple of a closed manifold with the empty graph and the zero class. -/
noncomputable def emptyTriple (M : ClosedOrientedManifold 3) : ColouredTriple r where
  manifold := M
  graph := InManifold.void M.orientation
  cohomologyClass := 0

/-- A continuous map of manifolds carries the empty graph to the empty graph. -/
theorem carriesPart_emptyTriple {K : Set M.carrier} {j : M.carrier → N.carrier}
    (hj : ContinuousOn j K) : (emptyTriple r M).CarriesPart (emptyTriple r N) K j := by
  have hN : (emptyTriple r N).graph.support = ∅ := InManifold.void_support N.orientation
  refine ⟨?_, ?_, ?_⟩
  · refine Set.ext fun z => ⟨fun h => h.1.elim, ?_⟩
    rintro ⟨_, ⟨h, -⟩, -⟩
    exact h.elim
  · refine Set.ext fun z => ⟨fun h => h.1.elim, ?_⟩
    rintro ⟨_, h, -⟩
    exact h.elim
  · have h : ∀ y, y ∉ (emptyTriple r N).graph.support := fun y hy => by rwa [hN] at hy
    refine ⟨⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨fun x => ⟨j x.1, h _⟩, ?_⟩, fun _ => rfl, fun _ => rfl,
      (map_zero _).trans (map_zero _).symm⟩
    exact (hj.comp_continuous continuous_subtype_val fun x => x.2.1).subtype_mk _

/-- The empty graph misses every ball. -/
theorem meetsBall_emptyTriple (i : EuclideanSpace ℝ (Fin 3) → M.carrier) :
    RibbonGraph.MeetsBall (emptyTriple r M).graph i none := by
  have hM : (emptyTriple r M).graph.support = ∅ := InManifold.void_support M.orientation
  show Disjoint _ _
  rw [hM]
  exact empty_disjoint _

/-- Without graphs and classes, the connected sums of triples are those of manifolds. -/
theorem isSphereSum_emptyTriple_iff :
    ColouredTriple.IsSphereSum none (emptyTriple r M) (emptyTriple r N) (emptyTriple r P) ↔
      Manifold3.IsConnectedSum M.orientation N.orientation P.orientation := by
  refine ⟨isConnectedSum_of_isSphereSum, fun h => ?_⟩
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    Manifold3.isConnectedSum_iff_mapsInto.1 h
  refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    meetsBall_emptyTriple i₁, meetsBall_emptyTriple i₂, ?_, ?_⟩
  · exact carriesPart_emptyTriple (h6.contMDiffOn.continuousOn.mono fun x hx h0 =>
      hx ⟨0, mem_ball_self one_pos, h0.symm⟩)
  · exact carriesPart_emptyTriple (h8.contMDiffOn.continuousOn.mono fun x hx h0 =>
      hx ⟨0, mem_ball_self one_pos, h0.symm⟩)

/-- The self-sum of a disjoint union, along a ball in each part, is the connected sum of the two
parts. -/
theorem isSelfSum_emptyTriple_sum
    (h : Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) :
    ColouredTriple.IsSelfSum none (emptyTriple r (M.sum N)) (emptyTriple r P) := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨o, h5, h5'⟩, h6, h7, h8, h9, h10, h11, h12, h13,
    h14⟩ := Manifold3.isConnectedSum_iff_mapsInto.1 h
  have hL : ∀ x : M.carrier, (Sum.inl x : M.carrier ⊕ N.carrier) ∉
      ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)} : Set (M.carrier ⊕ N.carrier)) ↔ x ≠ i₁ 0 := by simp
  have hR : ∀ x : N.carrier, (Sum.inr x : M.carrier ⊕ N.carrier) ∉
      ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)} : Set (M.carrier ⊕ N.carrier)) ↔ x ≠ i₂ 0 := by simp
  have hj : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (Sum.elim j₁ j₂)
      ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)} : Set (M.carrier ⊕ N.carrier))ᶜ := by
    rintro ⟨x | x, hx⟩
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (h6 ⟨x, (hL x).1 hx⟩)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (h8 ⟨x, (hR x).1 hx⟩)
  refine ⟨Sum.inl ∘ i₁, Sum.inr ∘ i₂, Sum.elim j₁ j₂,
    fun x => isLocalDiffeomorphAt_inl_comp_iff.2 (h1 x), Sum.inl_injective.comp h2,
    fun x => isLocalDiffeomorphAt_inr_comp_iff.2 (h3 x), Sum.inr_injective.comp h4, ?_,
    ⟨o, (Manifold.Orientation.preserves_inl_comp_iff _ _ _ i₁).2 h5, ?_⟩, hj, ?_, ?_, h14, ?_,
    meetsBall_emptyTriple _, meetsBall_emptyTriple _,
    carriesPart_emptyTriple (hj.contMDiffOn.continuousOn.mono ?_)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · have h := (Manifold.Orientation.preserves_inr_comp_iff (-M.orientation) (-N.orientation)
      (Manifold.Orientation.ofModel (𝓡 3) o) i₂).2 h5'
    rwa [← Manifold.Orientation.neg_sum] at h
  · rintro (x | x) hx
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (h10 x ((hL x).1 hx))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (h11 x ((hR x).1 hx))
  · refine eq_univ_of_forall fun y => ?_
    rcases h12.symm ▸ mem_univ y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨Sum.inl x, (hL x).2 hx, rfl⟩
    · exact ⟨Sum.inr x, (hR x).2 hx, rfl⟩
  · have key : ∀ x : M.carrier, x ≠ i₁ 0 → ∀ y : N.carrier, y ≠ i₂ 0 → j₁ x = j₂ y →
        ∃ v ≠ 0, x = i₁ v ∧ y = i₂ (EuclideanGeometry.inversion 0 1 v) := fun x hx y hy e => by
      obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := h13.subset ⟨⟨x, hx, rfl⟩, ⟨y, hy, e.symm⟩⟩
      have h' : i₁ v ≠ i₁ 0 := fun h0 => hv (h2 h0)
      obtain rfl := h7 hx h' h.symm
      refine ⟨v, hv, rfl, h9 hy (fun h0 => ?_) (e.symm.trans (h14 v hv))⟩
      exact Manifold3.ConnectedSumTest.inversion_ne_zero hv (h4 h0)
    rintro (x | x) hx (y | y) hy e
    · exact Or.inl (congrArg Sum.inl (h7 ((hL x).1 hx) ((hL y).1 hy) e))
    · obtain ⟨v, hv, rfl, rfl⟩ := key x ((hL x).1 hx) y ((hR y).1 hy) e
      exact Or.inr ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, rfl, rfl⟩ := key y ((hL y).1 hy) x ((hR x).1 hx) e.symm
      exact Or.inr ⟨v, hv, pair_comm _ _⟩
    · exact Or.inl (congrArg Sum.inr (h9 ((hR x).1 hx) ((hR y).1 hy) e))
  · rintro x hx (rfl | rfl)
    · exact hx (Or.inl ⟨0, mem_ball_self one_pos, rfl⟩)
    · exact hx (Or.inr ⟨0, mem_ball_self one_pos, rfl⟩)

/-- The 3-sphere is a self-sum of two disjoint 3-spheres. -/
theorem isSelfSum_sphere : ColouredTriple.IsSelfSum none
    (emptyTriple r ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3)))
    (emptyTriple r (ClosedOrientedManifold.sphere 3)) :=
  isSelfSum_emptyTriple_sum (Manifold3.ConnectedSumTest.isConnectedSum_sphere_three _)

/-- A ball that contains a whole unknot cannot be removed in a connected sum. -/
theorem not_meetsBall_unknot {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) (e : Option C) : ¬ RibbonGraph.MeetsBall (spaceGraph (RibbonGraph.unknot X))
      (fun y => (1 / 2 + y 0, 1 / 2 + y 1, 1 / 2 + y 2)) e := by
  have hsup : (spaceGraph (RibbonGraph.unknot X)).support = range roundStrand := by
    refine ((spaceDrawing (RibbonGraph.unknot X)).support_graph).trans ((image_id _).trans ?_)
    exact Diagram.roundAnnulus_support X true
  cases e with
  | none =>
    refine fun h => disjoint_left.1 h (hsup.superset ⟨0, rfl⟩)
      ⟨EuclideanSpace.single 0 (1 / 4), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, PiLp.norm_single]
      norm_num
    · simp [roundStrand]
  | some Y =>
    rintro ⟨p, -, w, h, -⟩
    obtain ⟨h0, -⟩ := h.superset ⟨0, by simp, rfl⟩
    rw [hsup] at h0
    obtain ⟨s, hs⟩ := h0
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp [roundStrand] at hs
    rw [hs.1, hs.2] at h1
    norm_num at h1

/-- The identity carries the part of a triple without coupons in a set onto itself. -/
theorem carriesPart_id (hX : X.graph.coupons = ∅) (K : Set X.manifold.carrier) :
    X.CarriesPart X K id := by
  refine ⟨?_, ?_, ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩,
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [image_id]
    refine (image_id _).symm.trans (image_congr fun z _ => ?_)
    simp only [mfderiv_id]
    rfl
  · refine Set.ext fun w => ⟨fun h => ?_, ?_⟩
    · exact (hX.subset h.1).elim
    · rintro ⟨w₀, h, -⟩
      exact (hX.subset h).elim

/-- Four-space has dimension 4. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The great circle meets the ball around one of its points in an unknotted arc: in the
stereographic charts it is a line through the origin with constant framing. -/
theorem meetsBall_roundGraph {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) {δ : ℝ} (hδ : δ ^ 2 = 1) {v : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1}
    (hv : v.1 = EuclideanSpace.single 0 1)
    {i : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1}
    (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (h : ∀ x, (i x : EuclideanSpace ℝ (Fin (3 + 1))) = (‖x‖ ^ 2 + 1)⁻¹ •
      ((2 : ℝ) • ((Manifold.stereoIso v).symm x).1 + (δ * (‖x‖ ^ 2 - 1)) • v.1)) :
    RibbonGraph.MeetsBall (roundGraph X true) i (some X) := by
  have hort : ∀ k : Fin 4, k ≠ 0 → ∀ a : ℝ,
      EuclideanSpace.single k a ∈ (Submodule.span ℝ {v.1})ᗮ := fun k hk a => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hv, EuclideanSpace.inner_single_left]
    simp [hk.symm]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin (3 + 1)), inner ℝ v.1 y = y 0 := fun y => by
    rw [hv, EuclideanSpace.inner_single_left]
    simp
  let L := Manifold.stereoIso (n := 3) v
  let p := L ⟨EuclideanSpace.single 1 (-δ), hort 1 (by decide) _⟩
  let w := L ⟨EuclideanSpace.single 2 1, hort 2 (by decide) _⟩
  have hp : (L.symm p).1 = EuclideanSpace.single 1 (-δ) := by
    rw [L.symm_apply_apply]
  have hw : (L.symm w).1 = EuclideanSpace.single 2 1 := by
    rw [L.symm_apply_apply]
  have hnorm : ∀ s t : ℝ, ‖s • p + t • w‖ ^ 2 = s ^ 2 + t ^ 2 := fun s t => by
    rw [← Manifold.norm_stereoIso_symm v, map_add, map_smul, map_smul, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, hp, hw, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four]
    simp [mul_pow, hδ]
  have hcoord : ∀ s t : ℝ, (i (s • p + t • w) : EuclideanSpace ℝ (Fin (3 + 1))) =
      !₂[δ * (s ^ 2 + t ^ 2 - 1) / (s ^ 2 + t ^ 2 + 1), -2 * δ * s / (s ^ 2 + t ^ 2 + 1),
        2 * t / (s ^ 2 + t ^ 2 + 1), 0] := fun s t => by
    rw [h, hnorm, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, hp, hw, hv]
    ext k
    fin_cases k <;> simp <;> ring
  have hnp : ‖p‖ = 1 := by
    have h1 := hnorm 1 0
    rw [one_smul, zero_smul, add_zero, one_pow, zero_pow two_ne_zero, add_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1 h1
  have hp' : ∀ s : ℝ, s • p = s • p + (0 : ℝ) • w := fun s => by rw [zero_smul, add_zero]
  have hcirc : ∀ s : ℝ, i (s • p) ∈ Sphere3.greatCircle := fun s => by
    show (i (s • p)).1 2 = 0 ∧ (i (s • p)).1 3 = 0
    rw [hp', hcoord]
    simp
  refine ⟨p, mem_sphere_zero_iff_norm.2 hnp, w, ?_, fun s _ => ?_⟩
  · rw [roundGraph_support]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨h2, h3⟩, x, hx, rfl⟩
      have hx0 : (L.symm x).1 0 = 0 :=
        (hinner _).symm.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (L.symm x).2)
      have hk : ∀ k : Fin 4, k ≠ 0 → (i x).1 k = 0 → (L.symm x).1 k = 0 := fun k hk hik => by
        have hvk : v.1 k = 0 := by
          rw [hv]
          simp [hk]
        have h5 : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
        rw [h] at hik
        simpa [hvk, h5] using hik
      have hx' : x = (-δ * (L.symm x).1 1) • p := by
        apply L.symm.injective
        apply Subtype.ext
        rw [map_smul, Submodule.coe_smul, hp]
        ext k
        fin_cases k
        · simpa using hx0
        · simp [← mul_assoc, mul_comm _ δ, ← sq, hδ]
        · simpa using hk 2 (by decide) h2
        · simpa using hk 3 (by decide) h3
      refine ⟨-δ * (L.symm x).1 1, ?_, congrArg i hx'.symm⟩
      rw [hx', mem_closedBall_zero_iff, norm_smul, hnp, mul_one] at hx
      exact abs_le.1 hx
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨hcirc s, _, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, hnp, mul_one]
      exact abs_le.2 hs
  · have hd : ∀ a b c n m : ℝ, m ≠ 0 → HasDerivAt (fun t : ℝ =>
        (a + b * t + c * t ^ 2) / (m + n * t + t ^ 2)) ((b * m - a * n) / m ^ 2) 0 :=
        fun a b c n m hm => by
      have h1 : ∀ a b c : ℝ, HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := fun a b c => by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).fun_add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
      simpa using (h1 a b c).fun_div (h1 m n 1) (by simpa using hm)
    have hD : ∀ u : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun t : ℝ => (i (s • p + t • u)).1)
        (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (i (s • p))
          (mfderiv (𝓡 3) (𝓡 3) i (s • p) u)) 0 := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => s • p + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (s • p)
      have h2 : DifferentiableAt ℝ (fun x => (i x).1) (s • p) :=
        mdifferentiableAt_iff_differentiableAt.1 ((((contMDiff_coe_sphere (n := 3) (m := 1))
          (i (s • p))).mdifferentiableAt one_ne_zero).comp _ (hi.mdifferentiableAt (by simp)))
      rw [← Manifold.fderiv_coe_sphere_comp_apply 3 (hi.mdifferentiableAt (by simp))]
      exact h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hs : (0 : ℝ) < s ^ 2 + 1 := by positivity
    refine mem_strands_roundGraph X (hcirc s) (κ := 2 / (s ^ 2 + 1)) (β := 2 / (s ^ 2 + 1))
      (by positivity) (by positivity) ((hD p).unique ?_) ((hD w).unique ?_)
    · have h3 : (fun t : ℝ => (i (s • p + t • p)).1) = fun t =>
          !₂[δ * ((s + t) ^ 2 - 1) / ((s + t) ^ 2 + 1), -2 * δ * (s + t) / ((s + t) ^ 2 + 1), 0,
            0] := funext fun t => by
        rw [← add_smul, hp', hcoord]
        simp
      rw [h3, hp', hcoord, Knot.hasDerivAt_euclidean_iff]
      intro k
      fin_cases k
      · refine ((hd (δ * (s ^ 2 - 1)) (2 * δ * s) δ (2 * s) _ hs.ne').congr_deriv
          ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
        · simp
          field_simp
          ring
        · simp
          ring
      · refine ((hd (-2 * δ * s) (-2 * δ) 0 (2 * s) _ hs.ne').congr_deriv
          ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
        · simp
          field_simp
          ring
        · simp
          ring
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · rw [funext (hcoord s), Knot.hasDerivAt_euclidean_iff]
      intro k
      fin_cases k
      · refine ((hd (δ * (s ^ 2 - 1)) 0 δ 0 _ hs.ne').congr_deriv
          (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
        simp
        ring
      · refine ((hd (-2 * δ * s) 0 0 0 _ hs.ne').congr_deriv
          (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
        simp
        ring
      · refine ((hd 0 2 0 0 _ hs.ne').congr_deriv ?_).congr_of_eventuallyEq
          (.of_forall fun t => ?_)
        · simp
          field_simp
        · simp
          ring
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The 3-sphere with the unknot is its own connected sum with itself along an edge: the great
circle is glued from its two halves. -/
theorem isSphereSum_unknot (V : WeightModuleB r)
    (w : singularCohomologyB ℤ ↥((roundGraph V true).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ColouredTriple.IsSphereSum (some V) ⟨ClosedOrientedManifold.sphere 3, roundGraph V true, w⟩
      ⟨ClosedOrientedManifold.sphere 3, roundGraph V true, w⟩
      ⟨ClosedOrientedManifold.sphere 3, roundGraph V true, w⟩ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Manifold3.ConnectedSumTest.nontrivial_euclideanSpace 3
  let v : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv := Manifold.isLocalDiffeomorph_sphereBall (n := 3) v
  have hv' := Manifold.isLocalDiffeomorph_sphereBall' (n := 3) v
  obtain ⟨oE, hoE⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hv
    (ClosedOrientedManifold.sphere 3).orientation
  have hrev := Manifold.Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp) hv hv'
    (fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx) hoE
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (id : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → _) :=
    (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph
  have hc : (roundGraph V true).coupons = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨_, ⟨c, -⟩, -⟩
    exact c.elim0
  refine ⟨Manifold.sphereBall v, Manifold.sphereBall' v, id, id, hv,
    Manifold.injective_sphereBall v, hv', Manifold.injective_sphereBall' v,
    ⟨oE, hoE, hrev⟩, hid.isLocalDiffeomorphOn _, Set.injOn_id _, hid.isLocalDiffeomorphOn _,
    Set.injOn_id _, fun x _ => Manifold.Orientation.preservesAt_id _ x,
    fun x _ => Manifold.Orientation.preservesAt_id _ x, ?_, ?_, fun x hx =>
      Manifold.sphereBall_eq_sphereBall'_inversion v hx, ?_, ?_, carriesPart_id hc _,
      carriesPart_id hc _⟩
  · rw [Set.image_id, Set.image_id]
    exact Manifold.compl_sphereBall_zero_union v
  · rw [Set.image_id, Set.image_id, Set.image_id]
    exact Manifold.compl_sphereBall_zero_inter v
  · exact meetsBall_roundGraph V (δ := 1) (by norm_num) rfl hv.contMDiff fun x => by
      rw [Manifold.sphereBall_coe, one_mul]
  · exact meetsBall_roundGraph V (δ := -1) (by norm_num) rfl hv'.contMDiff fun x => by
      rw [Manifold.sphereBall'_coe, neg_one_mul, neg_sub]

end Published3.ConnectedSumSanity
