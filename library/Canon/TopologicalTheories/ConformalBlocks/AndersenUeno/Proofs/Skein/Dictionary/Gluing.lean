/-
A glueing with families of discs as a gluing of surfaces with parametrised circles.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.GluingMap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleSpace
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoint

/-!
# The gluing of parametrised surfaces of a glueing

Let discs at all marked points of a surface be glueing discs at the two points of a glueing, the
others outside the discs of radius `2`, and let the discs of the glued surface lie over them.
Then the gluing map makes the parametrised surface of the second family the gluing of that of the
first: parameters are turned by `i`, so conjugation becomes the reflection `z ↦ -conj z`.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily G D D'`: the conditions on the discs.
* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.gluing`: the gluing.

## Main results

* `BordismB.MarkedSurface.Glueing.preservesOrientationAt_gluingMap`.
* `FarTopology.ConformalBlocks.span_lagrangian_glued`: the real span of the glued Lagrangian
  subgroup.
* `FarTopology.ConformalBlocks.Skein.exists_isGlueingFamily`: glueing discs have such families.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor
open Function Set Filter Metric
open Topology (IsOpenEmbedding)
open Surface.CircleDomain (planeEquiv)
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.MarkedSurface.Glueing

open FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {P Q : ℂ → S.surface.carrier} {G : S.Glueing p q c S'}

/-- The outside of the closed unit disc is connected. -/
theorem isPreconnected_one_lt_norm : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have he : {w : ℂ | 1 < ‖w‖} =
      (fun v : ℝ × ℝ => (v.1 : ℂ) * Complex.exp (v.2 * Complex.I)) '' (Ioi 1 ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (zero_le_one.trans (le_of_lt (mem_Ioi.1 hr)))]
      exact hr
  rw [he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- **Off the closed discs the gluing map preserves orientation.** -/
theorem preservesOrientationAt_gluingMap (h : IsGlueingDiscs c P Q) {φ : ℂ → S.surface.carrier}
    {z : ℂ} (hz : φ z ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1) (hc : ContinuousAt φ z)
    (hφ : Surface.PreservesOrientationAt S.surface.orientation φ z) :
    Surface.PreservesOrientationAt S'.surface.orientation (G.gluingMap P Q ∘ φ) z := by
  set K : Set S.surface.carrier := P '' closedBall 0 1 ∪ Q '' closedBall 0 1
  set F : Set S.surface.carrier := P '' closedBall 0 2 ∪ Q '' closedBall 0 2
  have hK : IsClosed K := (((isCompact_closedBall (0 : ℂ) 1).image h.1.continuous).union
    ((isCompact_closedBall (0 : ℂ) 1).image h.2.1.continuous)).isClosed
  have hF : IsClosed F := (((isCompact_closedBall (0 : ℂ) 2).image h.1.continuous).union
    ((isCompact_closedBall (0 : ℂ) 2).image h.2.1.continuous)).isClosed
  have hKF : K ⊆ F := union_subset_union (image_mono (closedBall_subset_closedBall (by norm_num)))
    (image_mono (closedBall_subset_closedBall (by norm_num)))
  -- on a plane far from the discs the map is a lift through the collapse
  have far : ∀ {x : S.surface.carrier} {U : Set S.surface.carrier}, IsOpen U → x ∈ U →
      Disjoint U F → ∃ D : ℂ → S.surface.carrier, IsOpenEmbedding D ∧ range D ⊆ U ∧ D 0 = x ∧
        Surface.PreservesOrientationAt S.surface.orientation D 0 ∧
        Surface.PreservesOrientationAt S'.surface.orientation (G.gluingMap P Q ∘ D) 0 := by
    intro x U hU hxU hd
    obtain ⟨E, hE, hE0, hEU, hEd, hEo⟩ := exists_positive_plane S.surface (hU.mem_nhds hxU)
    have hEK : ∀ v, E v ∉ K := fun v hv => disjoint_left.1 hd (hEU v) (hKF hv)
    have hcol : ∀ v, G.collapse (G.gluingMap P Q (E v)) = E v := fun v =>
      (gluingMap_spec h (hEK v)).2.trans (shrinkMap_of_far h.1.2.2.1 h.2.1.2.2.1 fun hv =>
        disjoint_left.1 hd (hEU v) (hv.imp (image_mono ball_subset_closedBall ·)
          (image_mono ball_subset_closedBall ·)))
    have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (G.gluingMap P Q ∘ E) 0 :=
      G.isLocalDiffeomorphAt_lift hEd (Eventually.of_forall fun v => (gluingMap_spec h (hEK v)).1)
        (Eventually.of_forall hcol)
    have hpres : (Manifold.Orientation.euclidean 2).PreservesAt S'.surface.orientation
        (G.gluingMap P Q ∘ E) 0 := by
      refine Manifold.Orientation.PreservesAt.of_comp_left
        (G.preservesAt_collapse _ (gluingMap_spec h (hEK 0)).1) ?_
        ((G.contMDiffAt_collapse (gluingMap_spec h (hEK 0)).1).mdifferentiableAt (by simp))
        (hloc.mdifferentiableAt (by simp))
      rw [show G.collapse ∘ (G.gluingMap P Q ∘ E) = E from funext hcol]
      exact hEo
    have hcont : Continuous (G.gluingMap P Q ∘ E) := continuous_iff_continuousAt.2 fun v =>
      (continuousAt_gluingMap h (hEK v)).comp hE.continuous.continuousAt
    refine ⟨E ∘ planeEquiv, hE.comp planeEquiv.toHomeomorph.isOpenEmbedding,
      range_subset_iff.2 fun v => hEU _, by simpa using hE0, ?_, ?_⟩
    · exact Surface.preservesOrientationAt_of_preservesAt hE.continuous
        ((map_zero planeEquiv).symm ▸ hEd.mdifferentiableAt (by simp))
        ((map_zero planeEquiv).symm ▸ hEo)
    · rw [← comp_assoc]
      exact Surface.preservesOrientationAt_of_preservesAt hcont
        ((map_zero planeEquiv).symm ▸ hloc.mdifferentiableAt (by simp))
        ((map_zero planeEquiv).symm ▸ hpres)
  have hmove : ∀ {A : Set S.surface.carrier} {D : ℂ → S.surface.carrier}, IsPreconnected A →
      A ⊆ Kᶜ → φ z ∈ A → IsOpenEmbedding D → D 0 ∈ A →
      Surface.PreservesOrientationAt S.surface.orientation D 0 →
      Surface.PreservesOrientationAt S'.surface.orientation (G.gluingMap P Q ∘ D) 0 →
      Surface.PreservesOrientationAt S'.surface.orientation (G.gluingMap P Q ∘ φ) z :=
    fun hA hAK hzA hD hD0 hDo hDp => preservesOrientationAt_comp_of_preconnected hK.isOpen_compl
      (fun _ hx => (continuousAt_gluingMap h hx).continuousWithinAt)
      (fun a ha b hb e => injOn_shrinkMap h.1.2.2.1 h.2.1.2.2.1 h.2.2.1 ha hb
        ((gluingMap_spec h ha).2.symm.trans ((congrArg G.collapse e).trans
           (gluingMap_spec h hb).2)))
      hA hAK hD hD0 hDo hDp hc hzA hφ
  -- every point is joined to one far from the discs
  have ring : ∀ {R : ℂ → S.surface.carrier}, IsOpenEmbedding R →
      (∀ w, 1 < ‖w‖ → R w ∉ K) → (∀ w, 2 < ‖w‖ → R w ∉ F) →
      φ z ∈ R '' {w | 1 < ‖w‖} →
      Surface.PreservesOrientationAt S'.surface.orientation (G.gluingMap P Q ∘ φ) z := by
    intro R hR hRK hRF hzR
    have hO : IsOpen {w : ℂ | 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    obtain ⟨D, hD, hDU, hD0, hDo, hDp⟩ := far (hR.isOpenMap _ hO)
      (mem_image_of_mem R (show (3 : ℂ) ∈ {w : ℂ | 2 < ‖w‖} by norm_num))
      (disjoint_left.2 fun y ⟨w, hw, e⟩ hy => hRF w hw (e ▸ hy))
    refine hmove (isPreconnected_one_lt_norm.image R hR.continuous.continuousOn)
      (fun y ⟨w, hw, e⟩ => e ▸ hRK w hw) hzR hD ?_ hDo hDp
    rw [hD0]
    exact mem_image_of_mem R (show (3 : ℂ) ∈ {w : ℂ | 1 < ‖w‖} by norm_num)
  have hsame : ∀ {R : ℂ → S.surface.carrier}, Injective R → ∀ {r : ℝ} {w : ℂ}, r < ‖w‖ →
      R w ∉ R '' closedBall 0 r := fun hR r w hw ⟨v, hv, e⟩ => by
    rw [hR e] at hv
    exact absurd (mem_closedBall_zero_iff.1 hv) (not_le.2 hw)
  have hcross : ∀ {r : ℝ} {w : ℂ}, P w ∉ Q '' closedBall 0 r ∧ Q w ∉ P '' closedBall 0 r :=
    fun {r w} => ⟨fun ⟨v, _, e⟩ => disjoint_left.1 h.2.2.1 ⟨w, rfl⟩ ⟨v, e⟩,
      fun ⟨v, _, e⟩ => disjoint_left.1 h.2.2.1 ⟨v, e⟩ ⟨w, rfl⟩⟩
  have hout : ∀ {R : ℂ → S.surface.carrier} {w}, φ z = R w → (∀ v ∈ closedBall (0 : ℂ) 1,
      R v ∈ K) → φ z ∈ R '' {v | 1 < ‖v‖} := fun {R w} e hR => ⟨w, not_le.1 fun hw =>
    hz (e ▸ hR w (mem_closedBall_zero_iff.2 hw)), e.symm⟩
  rcases shrinkMap_cases h.1.2.2.1 h.2.1.2.2.1 h.2.2.1 (φ z) with
    ⟨w, e, -⟩ | ⟨w, e, -⟩ | ⟨h1, h2, -⟩
  · exact ring h.1.isOpenEmbedding
      (fun v hv hm => hm.elim (hsame h.1.2.2.1 hv) hcross.1)
      (fun v hv hm => hm.elim (hsame h.1.2.2.1 hv) hcross.1)
      (hout e fun v hv => Or.inl (mem_image_of_mem P hv))
  · exact ring h.2.1.isOpenEmbedding
      (fun v hv hm => hm.elim hcross.2 (hsame h.2.1.2.2.1 hv))
      (fun v hv hm => hm.elim hcross.2 (hsame h.2.1.2.2.1 hv))
      (hout e fun v hv => Or.inr (mem_image_of_mem Q hv))
  · obtain ⟨D, hD, hDU, hD0, hDo, hDp⟩ := far hF.isOpen_compl (x := φ z)
      (fun hm => hm.elim (fun hm => h1 (image_subset_range _ _ hm))
        fun hm => h2 (image_subset_range _ _ hm)) disjoint_compl_left
    exact hmove (isPreconnected_range hD.continuous)
      (fun y hy hyK => hDU hy (hKF hyK)) ⟨0, hD0⟩ hD ⟨0, rfl⟩ hDo hDp

end BordismB.MarkedSurface.Glueing

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **The real span of the glued Lagrangian subgroup** is induced through the pinched surface. -/
theorem span_lagrangian_glued (G : S.Glueing p q c S') :
    Submodule.span ℝ (intClassMap S'.surface.carrier 1 '' S'.lagrangian) =
      ((Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)).comap
          (singularCohomologyB.map ℝ ℝ 1 (pinchMap (p : S.surface.carrier) q))).map
        (singularCohomologyB.map ℝ ℝ 1
          (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
            C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [G.lagrangian_eq] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    refine ⟨intClassMap _ 1 b, ?_, map_intClassMap _ b⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_intClassMap]
    exact Submodule.subset_span ⟨_, hb, rfl⟩
  · obtain ⟨W, P, Q, j, hj⟩ := exists_isHandleMap G
    obtain ⟨ρ, hin, hout⟩ := hj.exists_pinch
    rintro _ ⟨b, hb, rfl⟩
    rw [← hj.pushLagrangian_eq]
    refine ⟨singularCohomologyB.map ℝ ℝ 1 ρ b, ?_, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, ← LinearMap.comp_apply,
        ← singularCohomologyB.map_comp, singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hin]
      exact hb
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show ρ.comp W.outEnd = (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y),
          G.continuous_pinch⟩ : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) from
          ContinuousMap.ext hout]

namespace Skein

/-- The discs `D` of `S` and `D'` of the glued surface fit the glueing: `D` glues at the two
points, its other closed unit discs avoid those of radius `2` there, and `D'` lies over `D`. -/
structure IsGlueingFamily (G : S.Glueing p q c S') (D : DiscFamily S) (D' : DiscFamily S') :
    Prop where
  /-- The discs at the two points are glueing discs. -/
  discs : IsGlueingDiscs c (D.disc p) (D.disc q)
  /-- The other discs avoid the discs of radius `2` of the two points. -/
  far : ∀ x, x ≠ p → x ≠ q →
    Disjoint (D.disc x '' closedBall 0 1) (D.disc p '' ball 0 2 ∪ D.disc q '' ball 0 2)
  /-- The discs of the glued surface lie over those of the surface. -/
  lift : ∀ y z, G.collapse (D'.disc y z) = D.disc (G.keep y) z ∧ D'.disc y z ∉ range G.seam

/-- **Glueing discs have families which fit**, the other discs avoiding a given closed set. -/
theorem exists_isGlueingFamily (G : S.Glueing p q c S') {P Q : ℂ → S.surface.carrier}
    (h : IsGlueingDiscs c P Q) {K : Set S.surface.carrier} (hK : IsClosed K)
    (hKx : ∀ x : S.points, x ≠ p → x ≠ q → (x : S.surface.carrier) ∉ K) :
    ∃ D D', IsGlueingFamily G D D' ∧ D.disc p = P ∧ D.disc q = Q ∧
      ∀ x, x ≠ p → x ≠ q → Disjoint (range (D.disc x)) K := by
  obtain ⟨D, hp, hq, hd⟩ := exists_discFamily G.isGlueingMap.1 h.1 h.2.1 h.2.2.1
    (K := K ∪ (P '' closedBall 0 2 ∪ Q '' closedBall 0 2))
    (hK.union (((isCompact_closedBall _ _).image h.1.continuous).union
      ((isCompact_closedBall _ _).image h.2.1.continuous)).isClosed) fun x hxp hxq hm => by
      rcases hm with hm | ⟨z, -, hz⟩ | ⟨z, -, hz⟩
      · exact hKx x hxp hxq hm
      · exact hxp (h.1.2.2.2.2.2 x ⟨z, hz⟩)
      · exact hxq (h.2.1.2.2.2.2.2 x ⟨z, hz⟩)
  obtain ⟨D', hD'⟩ := exists_liftFamily G D
  refine ⟨D, D', ⟨hp ▸ hq ▸ h, fun x hxp hxq => ?_, hD'⟩, hp, hq,
    fun x hxp hxq => (hd x hxp hxq).mono_right subset_union_left⟩
  rw [hp, hq]
  exact (hd x hxp hxq).mono (image_subset_range _ _) ((union_subset_union
    (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall)).trans
      subset_union_right)

namespace DiscFamily

variable (D : DiscFamily S)

/-- The turned parameters give the same discs. -/
theorem image_parametrized_disc (x : S.points) {s : Set ℂ}
    (hs : ∀ z, Complex.I * z ∈ s ↔ z ∈ s) :
    D.parametrized.disc x '' s = D.disc x '' s := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ ((hs z).2 hz)
  · rintro _ ⟨z, hz, rfl⟩
    have e : Complex.I * (-Complex.I * z) = z := by linear_combination (-z) * Complex.I_sq
    exact ⟨-Complex.I * z, (hs _).1 (by rwa [e]), congrArg (D.disc x) e⟩

theorem image_parametrized_ball (x : S.points) :
    D.parametrized.disc x '' ball 0 1 = D.disc x '' ball 0 1 :=
  D.image_parametrized_disc x fun z => by simp

theorem image_parametrized_closedBall (x : S.points) :
    D.parametrized.disc x '' closedBall 0 1 = D.disc x '' closedBall 0 1 :=
  D.image_parametrized_disc x fun z => by simp

/-- A point of the surface is off every open disc. -/
theorem mem_body_iff {y : S.surface.carrier} :
    y ∈ D.parametrized.body ↔ ∀ x, y ∉ D.disc x '' ball 0 1 := by
  show (¬ y ∈ ⋃ x, D.parametrized.disc x '' ball 0 1) ↔ _
  refine ⟨fun h x hx => h (mem_iUnion.2 ⟨x, (D.image_parametrized_ball x).symm ▸ hx⟩),
    fun h hm => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hm
  exact h x (D.image_parametrized_ball x ▸ hx)

end DiscFamily

namespace IsGlueingFamily

variable {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}

/-- The marked points which stay are not the glued ones. -/
theorem keep_ne (y : S'.points) : G.keep y ≠ p ∧ G.keep y ≠ q := by
  have h : G.keep y ∈ ({p, q}ᶜ : Set S.points) := G.range_keep ▸ mem_range_self y
  exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

/-- A point of the surface is off the open unit discs of the two glued points. -/
theorem notMem_of_body {x : S.surface.carrier} (hx : x ∈ D.parametrized.body) :
    x ∉ D.disc p '' ball 0 1 ∪ D.disc q '' ball 0 1 := fun h =>
  h.elim (D.mem_body_iff.1 hx p) (D.mem_body_iff.1 hx q)

/-- The discs which stay are off those of the glued points. -/
theorem keep_notMem (y : S'.points) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    D.disc (G.keep y) z ∉ D.disc p '' closedBall 0 1 ∪ D.disc q '' closedBall 0 1 := by
  rintro (h | h)
  · exact disjoint_left.1 (D.disjoint (keep_ne (G := G) y).1) (mem_image_of_mem _ hz) h
  · exact disjoint_left.1 (D.disjoint (keep_ne (G := G) y).2) (mem_image_of_mem _ hz) h

variable (hD : IsGlueingFamily G D D')

include hD

/-- The discs which stay are not moved by the shrinking. -/
theorem shrinkMap_keep (y : S'.points) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    shrinkMap (D.disc p) (D.disc q) (D.disc (G.keep y) z) = D.disc (G.keep y) z :=
  shrinkMap_of_far (D.isMarkedDisc p).2.2.1 (D.isMarkedDisc q).2.2.1
    (disjoint_left.1 (hD.far _ (keep_ne (G := G) y).1 (keep_ne (G := G) y).2)
      (mem_image_of_mem _ hz))

/-- **The discs which stay** go to the discs over them. -/
theorem gluingMap_keep (y : S'.points) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    G.gluingMap (D.disc p) (D.disc q) (D.disc (G.keep y) z) = D'.disc y z :=
  Glueing.gluingMap_eq_of_collapse_eq hD.discs (keep_notMem (G := G) (D := D) y hz) (hD.lift y z).2
    ((hD.lift y z).1.trans (hD.shrinkMap_keep y hz).symm)

/-- The surface goes onto the glued surface. -/
theorem image_body :
    G.gluingMap (D.disc p) (D.disc q) '' D.parametrized.body = D'.parametrized.body := by
  have hsh : ∀ (x : S.surface.carrier) (y : S'.points), ∀ z ∈ ball (0 : ℂ) 1,
      x ∉ D.disc p '' ball 0 1 ∪ D.disc q '' ball 0 1 →
      G.gluingMap (D.disc p) (D.disc q) x = D'.disc y z → x = D.disc (G.keep y) z := by
    intro x y z hz hx e
    rw [← hD.gluingMap_keep y (ball_subset_closedBall hz)] at e
    have hk := keep_notMem (G := G) (D := D) y (ball_subset_closedBall hz)
    rcases (Glueing.gluingMap_eq_iff hD.discs hx fun h => hk (h.imp
        (image_mono ball_subset_closedBall ·) (image_mono ball_subset_closedBall ·))).1 e with
      e | ⟨w, hw, ⟨-, e⟩ | ⟨e, -⟩⟩
    · exact e
    · exact absurd (Or.inr ⟨_, sphere_subset_closedBall (Glueing.conj_mem_sphere hw), e.symm⟩) hk
    · exact absurd (Or.inl ⟨w, sphere_subset_closedBall hw, e.symm⟩) hk
  refine subset_antisymm ?_ fun y' hy' => ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine D'.mem_body_iff.2 fun y ⟨z, hz, e⟩ => ?_
    exact D.mem_body_iff.1 hx (G.keep y)
      ⟨z, hz, (hsh x y z hz (notMem_of_body hx) e.symm).symm⟩
  · obtain ⟨x, hx, rfl⟩ := Glueing.exists_gluingMap_eq (G := G) hD.discs y'
    refine ⟨x, D.mem_body_iff.2 fun r ⟨z, hz, e⟩ => ?_, rfl⟩
    by_cases hr : r ∈ ({p, q} : Set S.points)
    · rcases hr with rfl | rfl
      exacts [hx (Or.inl ⟨z, hz, e⟩), hx (Or.inr ⟨z, hz, e⟩)]
    · obtain ⟨y, rfl⟩ : r ∈ range G.keep := G.range_keep.ge hr
      exact D'.mem_body_iff.1 hy' y
        ⟨z, hz, (hD.gluingMap_keep y (ball_subset_closedBall hz)).symm.trans
        (congrArg _ e)⟩

/-- The pinched surface of the parametrised discs maps to the surface with the two points
identified. -/
def pinchShrink : C(D.parametrized.Pinched p q, Pinch (p : S.surface.carrier) q) :=
  ⟨Quot.lift (fun x => pinchMap (p : S.surface.carrier) q (shrinkMap (D.disc p) (D.disc q) x))
      fun x y hxy => by
        obtain ⟨hx, hy⟩ := hxy
        rw [DiscFamily.image_parametrized_closedBall,
          DiscFamily.image_parametrized_closedBall] at hx hy
        have hx' := (shrinkMap_mem_centers_iff hD.discs.1.2.2.1 hD.discs.2.1.2.2.1
          hD.discs.2.2.1).2 hx
        have hy' := (shrinkMap_mem_centers_iff hD.discs.1.2.2.1 hD.discs.2.1.2.2.1
          hD.discs.2.2.1).2 hy
        rw [hD.discs.1.1, hD.discs.2.1.1] at hx' hy'
        rcases hx' with e | e <;> rcases hy' with e' | e' <;> rw [e, e']
        exacts [pinchMap_left_eq_right _ _, (pinchMap_left_eq_right _ _).symm],
    continuous_quot_lift _ ((pinchMap (p : S.surface.carrier) q).continuous.comp
      (continuous_shrinkMap hD.discs.1.isOpenEmbedding hD.discs.2.1.isOpenEmbedding
        hD.discs.2.2.1))⟩

theorem bijective_pinchShrink : Bijective hD.pinchShrink := by
  have hP := hD.discs.1.2.2.1
  have hQ := hD.discs.2.1.2.2.1
  have hd := hD.discs.2.2.1
  refine ⟨fun a b => ?_, fun v => ?_⟩
  · induction a using Quot.ind with | _ x => ?_
    induction b using Quot.ind with | _ y => ?_
    intro e
    change pinchMap _ _ (shrinkMap _ _ x) = pinchMap _ _ (shrinkMap _ _ y) at e
    have cap : ∀ {u}, shrinkMap (D.disc p) (D.disc q) u ∈
        ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _) →
        u ∈ D.parametrized.disc p '' closedBall 0 1 ∪ D.parametrized.disc q '' closedBall 0 1 := by
      intro u hu
      rw [DiscFamily.image_parametrized_closedBall, DiscFamily.image_parametrized_closedBall]
      rw [← hD.discs.1.1, ← hD.discs.2.1.1] at hu
      exact (shrinkMap_mem_centers_iff hP hQ hd).1 hu
    rcases (pinchMap_eq_iff _ _ _ _).1 e with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · by_cases hx : shrinkMap (D.disc p) (D.disc q) x ∈
          ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)
      · exact Quot.sound ⟨cap hx, cap (e ▸ hx)⟩
      · refine congrArg _ (injOn_shrinkMap hP hQ hd ?_ ?_ e)
        · intro h
          rw [← hD.discs.1.1, ← hD.discs.2.1.1] at hx
          exact hx ((shrinkMap_mem_centers_iff hP hQ hd).2 h)
        · intro h
          rw [← hD.discs.1.1, ← hD.discs.2.1.1] at hx
          exact hx (Eq.mpr (congrArg (· ∈ ({D.disc p 0, D.disc q 0} : Set S.surface.carrier)) e)
            ((shrinkMap_mem_centers_iff hP hQ hd).2 h))
    · exact Quot.sound ⟨cap (Or.inl e), cap (Or.inr e')⟩
    · exact Quot.sound ⟨cap (Or.inr e), cap (Or.inl e')⟩
  · induction v using Quotient.ind with | _ u => ?_
    obtain ⟨x, rfl⟩ := surjective_shrinkMap hP hQ hd u
    exact ⟨Quot.mk _ x, rfl⟩

/-- The two pinched surfaces are one. -/
def pinchedHomeo : D.parametrized.Pinched p q ≃ₜ Pinch (p : S.surface.carrier) q :=
  haveI := CurveGlueing.t2Space_pinch (p : S.surface.carrier) q
  haveI : CompactSpace D.parametrized.surface.carrier :=
    inferInstanceAs (CompactSpace S.surface.carrier)
  haveI : CompactSpace (D.parametrized.Pinched p q) :=
    (Quot.mk_surjective).compactSpace continuous_quot_mk
  hD.pinchShrink.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hD.bijective_pinchShrink)

/-- The natural map to the surface with the two points identified is, up to homotopy, the
pinching of the caps. -/
theorem homotopic_pinch :
    ((hD.pinchedHomeo : C(D.parametrized.Pinched p q, Pinch (p : S.surface.carrier) q)).comp
      (D.parametrized.pinch p q)).Homotopic (pinchMap (p : S.surface.carrier) q) := by
  let sh : C(S.surface.carrier, S.surface.carrier) :=
    ⟨shrinkMap (D.disc p) (D.disc q), continuous_shrinkMap hD.discs.1.isOpenEmbedding
      hD.discs.2.1.isOpenEmbedding hD.discs.2.2.1⟩
  have H : (ContinuousMap.id S.surface.carrier).Homotopic sh :=
    ⟨⟨⟨shrinkDiscs (D.disc p) (D.disc q), continuous_shrinkDiscs hD.discs.1.isOpenEmbedding
        hD.discs.2.1.isOpenEmbedding hD.discs.2.2.1⟩,
      fun x => shrinkDiscs_zero hD.discs.1.2.2.1 hD.discs.2.1.2.2.1 x, fun x => rfl⟩⟩
  have H' := (ContinuousMap.Homotopic.refl (pinchMap (p : S.surface.carrier) q)).comp H
  rw [ContinuousMap.comp_id] at H'
  exact H'.symm

/-- **The gluing of the parametrised surfaces.** -/
def gluing : ParametrizedSurface.Gluing D.parametrized p q D'.parametrized where
  ne := G.isGlueingMap.1
  keep := G.keep
  injective_keep := G.injective_keep
  range_keep := G.range_keep
  toFun := G.gluingMap (D.disc p) (D.disc q)
  continuousOn_toFun :=
    (Glueing.continuousOn_gluingMap hD.discs).mono fun _ hx => notMem_of_body hx
  image_body := hD.image_body
  toFun_eq_iff x hx y hy := by
    refine (Glueing.gluingMap_eq_iff hD.discs (notMem_of_body hx)
      (notMem_of_body hy)).trans (or_congr Iff.rfl ?_)
    have key : ∀ u v, D.parametrized.Seam p q u v ↔
        ∃ w ∈ Metric.sphere (0 : ℂ) 1, u = D.disc p w ∧ v = D.disc q (starRingEnd ℂ w) := by
      intro u v
      constructor
      · rintro ⟨w, hw, rfl, rfl⟩
        refine ⟨Complex.I * w, by simpa using hw, rfl, congrArg (D.disc q) ?_⟩
        simp
      · rintro ⟨w, hw, rfl, rfl⟩
        have e : Complex.I * (-Complex.I * w) = w := by linear_combination (-w) * Complex.I_sq
        refine ⟨-Complex.I * w, by simpa using hw, congrArg (D.disc p) e.symm,
          congrArg (D.disc q) ?_⟩
        simp only [map_mul, map_neg, Complex.conj_I]
        linear_combination (starRingEnd ℂ w) * Complex.I_sq
    constructor
    · rintro ⟨w, hw, h | h⟩
      · exact Or.inl ((key x y).2 ⟨w, hw, h⟩)
      · exact Or.inr ((key y x).2 ⟨w, hw, h⟩)
    · rintro (h | h)
      · obtain ⟨w, hw, h⟩ := (key x y).1 h
        exact ⟨w, hw, Or.inl h⟩
      · obtain ⟨w, hw, h⟩ := (key y x).1 h
        exact ⟨w, hw, Or.inr h⟩
  toFun_disc y w hw := hD.gluingMap_keep y (z := Complex.I * w)
    (by simpa using sphere_subset_closedBall hw)
  preserves φ z hz hc hφ := by
    refine Glueing.preservesOrientationAt_gluingMap hD.discs (fun h => ?_) hc hφ
    rw [← D.image_parametrized_closedBall, ← D.image_parametrized_closedBall] at h
    exact hz (h.elim (fun h => mem_iUnion.2 ⟨p, h⟩) fun h => mem_iUnion.2 ⟨q, h⟩)
  collapse := (hD.pinchedHomeo.symm : C(Pinch (p : S.surface.carrier) q, _)).comp
    ⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩
  collapse_toFun x hx := by
    refine hD.pinchedHomeo.injective ((hD.pinchedHomeo.apply_symm_apply _).trans ?_)
    show pinchMap (p : S.surface.carrier) q _ = pinchMap (p : S.surface.carrier) q _
    rcases Glueing.gluingMap_cases (G := G) hD.discs (notMem_of_body hx) with
      ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx'
    · rw [e, Glueing.seamPoint, G.collapse_seam, shrinkMap_left hD.discs.1.2.2.1,
        shrinkFactor_of_le (mem_sphere_zero_iff_norm.1 hw).le, zero_smul, hD.discs.1.1]
    · rw [e, Glueing.seamPoint, G.collapse_seam,
        shrinkMap_right hD.discs.2.1.2.2.1 hD.discs.2.2.1,
        shrinkFactor_of_le (mem_sphere_zero_iff_norm.1 hw).le, zero_smul, hD.discs.2.1.1]
      exact pinchMap_left_eq_right _ _
    · rw [(Glueing.gluingMap_spec hD.discs hx').2]
  collapse_disc y z hz := by
    refine hD.pinchedHomeo.injective ((hD.pinchedHomeo.apply_symm_apply _).trans ?_)
    have hz' : Complex.I * z ∈ closedBall (0 : ℂ) 1 := by simpa using hz
    show pinchMap (p : S.surface.carrier) q (G.collapse (D'.disc y (Complex.I * z))) =
      pinchMap (p : S.surface.carrier) q
        (shrinkMap (D.disc p) (D.disc q) (D.disc (G.keep y) (Complex.I * z)))
    rw [(hD.lift y _).1, hD.shrinkMap_keep y hz']
  lagrangian_eq := by
    let nc : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
      ⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩
    let Φ := singularCohomologyB.map ℝ ℝ 1
      (hD.pinchedHomeo : C(D.parametrized.Pinched p q, Pinch (p : S.surface.carrier) q))
    let Ψ := singularCohomologyB.map ℝ ℝ 1
      (hD.pinchedHomeo.symm : C(Pinch (p : S.surface.carrier) q, D.parametrized.Pinched p q))
    let π := singularCohomologyB.map ℝ ℝ 1 (D.parametrized.pinch p q)
    have hpi : singularCohomologyB.map ℝ ℝ 1 (pinchMap (p : S.surface.carrier) q) = π ∘ₗ Φ :=
      (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hD.homotopic_pinch).symm.trans
        (singularCohomologyB.map_comp _ _ _ _ _)
    have hinv : ∀ v, Φ (Ψ v) = v := fun v => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      have e : (hD.pinchedHomeo.symm : C(Pinch (p : S.surface.carrier) q, _)).comp
          (hD.pinchedHomeo : C(D.parametrized.Pinched p q, _)) = ContinuousMap.id _ :=
        ContinuousMap.ext hD.pinchedHomeo.symm_apply_apply
      rw [e, singularCohomologyB.map_id]
      rfl
    have hinv' : ∀ v, Ψ (Φ v) = v := fun v => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      have e : (hD.pinchedHomeo : C(D.parametrized.Pinched p q, _)).comp
          (hD.pinchedHomeo.symm : C(Pinch (p : S.surface.carrier) q, _)) = ContinuousMap.id _ :=
        ContinuousMap.ext hD.pinchedHomeo.apply_symm_apply
      rw [e, singularCohomologyB.map_id]
      rfl
    show Submodule.span ℝ (intClassMap S'.surface.carrier 1 '' S'.lagrangian) = _
    refine (span_lagrangian_glued G).trans (le_antisymm ?_ ?_)
    · rintro _ ⟨b, hb, rfl⟩
      refine ⟨Φ b, ?_, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap]
        show π (Φ b) ∈ _
        rw [← LinearMap.comp_apply, ← hpi]
        exact hb
      · show singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.comp _ nc) (Φ b) = _
        rw [singularCohomologyB.map_comp, LinearMap.comp_apply]
        exact congrArg _ (hinv' b)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨Ψ v, ?_, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap, hpi]
        show π (Φ (Ψ v)) ∈ _
        rw [hinv]
        exact hv
      · rw [singularCohomologyB.map_comp, LinearMap.comp_apply]
        rfl

end IsGlueingFamily

end Skein

end FarTopology.ConformalBlocks

end
