/-
Homeomorphisms of the solid torus that fix the boundary are isotopic to the identity relative to it.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.Side
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Initial
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.NoDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimCircles
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Cylinder

/-!
# The solid torus is isotopically rigid

A homeomorphism of `S¹ × ℂ` that is the identity off the unit solid torus is isotopic to the
identity relative to the outside.

Route: seen in space, where smooth spheres bound balls, the image of a meridian disc is moved
relative to the edge into crossing position with the disc and loses the circles that bound discs,
hence all circles off the edge.  It then meets the disc only in the rim, and cutting along the disc
reduces the map to homeomorphisms of cylinders.

## Main results

* `SpineCalculus.isIsotopicToIdRel_of_closedPiece`
* `SpineCalculus.isIsotopicToIdRel_solidTorus`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace SpineCalculus

open Canon Canon.Chartwise Canon.CoreStraightening SolidTorusExtension

attribute [local instance] finrank_real_complex_fact'

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isotopy of a closed piece which keeps in place the points shared with a closed complement
extends by the identity. -/
theorem isIsotopicToIdRel_of_closedPiece {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ) {A : Set S}
    (hA : ∀ x : S, (x : X) ∈ T → x ∈ A) {g : S ≃ₜ S} (hg : IsIsotopicToIdRel A g) {f : X ≃ₜ X}
    (hf : ∀ x : S, f x = g x) (hfT : ∀ x ∈ T, f x = x) : IsIsotopicToIdRel T f := by
  classical
  obtain ⟨G, hG, hG0, hG1, hGA⟩ := hg
  have hGs : ∀ p, (G.symm p).1 = p.1 := fun p => by rw [← hG (G.symm p), G.apply_symm_apply]
  have hGA' : ∀ s, ∀ x ∈ A, G.symm (s, x) = (s, x) := fun s x hx =>
    G.symm_apply_eq.2 (hGA s x hx).symm
  let Φ : (I × S ≃ₜ I × S) → I × X → I × X := fun K p =>
    (p.1, if h : p.2 ∈ S then ((K (p.1, ⟨p.2, h⟩)).2 : X) else p.2)
  have hin : ∀ K s (x : S), Φ K (s, (x : X)) = (s, ((K (s, x)).2 : X)) :=
    fun K s x => Prod.ext rfl (dif_pos x.2)
  have hout : ∀ K s x, (∀ s, ∀ y ∈ A, K (s, y) = (s, y)) → x ∈ T → Φ K (s, x) = (s, x) :=
    fun K s x hK hx => by
    by_cases h : x ∈ S
    · exact (hin K s ⟨x, h⟩).trans (by rw [hK s ⟨x, h⟩ (hA ⟨x, h⟩ hx)])
    · exact Prod.ext rfl (dif_neg h)
  have hinv : ∀ K, (∀ p, (K p).1 = p.1) → LeftInverse (Φ K.symm) (Φ K) := fun K hK p => by
    obtain ⟨s, x⟩ := p
    by_cases h : x ∈ S
    · rw [hin K s ⟨x, h⟩, hin, show (s, (K (s, ⟨x, h⟩)).2) = K (s, ⟨x, h⟩) from
        Prod.ext (hK (s, ⟨x, h⟩)).symm rfl, K.symm_apply_apply]
    · simp [Φ, h]
  have hcont : ∀ K, (∀ s, ∀ y ∈ A, K (s, y) = (s, y)) → Continuous (Φ K) := fun K hK => by
    rw [← continuousOn_univ, show (univ : Set (I × X)) = univ ×ˢ S ∪ univ ×ˢ T by
      rw [← prod_union, hST, univ_prod_univ]]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun p hp =>
      hout K p.1 p.2 hK hp.2) (isClosed_univ.prod hS) (isClosed_univ.prod hT)
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (univ ×ˢ S : Set (I × X)) → I × S := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
    have hq : Continuous q := by fun_prop
    exact ((continuous_fst.comp hq).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (K.continuous.comp hq)))).congr
      fun p => (hin K p.1.1 ⟨p.1.2, p.2.2⟩).symm
  let F : I × X ≃ₜ I × X :=
    { toFun := Φ G
      invFun := Φ G.symm
      left_inv := hinv G hG
      right_inv := hinv G.symm hGs
      continuous_toFun := hcont G hGA
      continuous_invFun := hcont G.symm hGA' }
  refine ⟨F, fun p => rfl, fun x => ?_, fun x => ?_, fun s x hx => hout G s x hGA hx⟩
  · rcases (show x ∈ S ∨ x ∈ T from hST.superset (mem_univ x)) with h | h
    · exact (hin G 0 ⟨x, h⟩).trans (by rw [hG0])
    · exact hout G 0 x hGA h
  · rcases (show x ∈ S ∨ x ∈ T from hST.superset (mem_univ x)) with h | h
    · exact (hin G 1 ⟨x, h⟩).trans (by rw [hG1, hf ⟨x, h⟩])
    · exact (hout G 1 x hGA h).trans (by rw [hfT x h])

/-- The standard solid torus in space is a compact side. -/
theorem isCompactSide_height_axisTube : IsCompactSide (height axisTube) := by
  have hj := isOpenEmbedding_axisTube.injective
  have hjl := isLocalDiffeomorph_axisTube
  have hs := contMDiff_height hj hjl
  refine ⟨hs, fun x hx => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (setOf_height_eq_zero hj).subset hx
    have hp1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp.2
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => axisTube (p.1, t • p.2)) :=
      hjl.contMDiff.comp (contMDiff_const.prodMk (contDiff_id.smul contDiff_const).contMDiff)
    have h0 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2) 1 := by
      have := (hasDerivAt_pow 2 (1 : ℝ)).const_sub 1
      norm_num at this
      exact this
    have hev : (fun t : ℝ => height axisTube (axisTube (p.1, t • p.2))) =ᶠ[𝓝 1]
        fun t : ℝ => 1 - t ^ 2 := by
      have hI : ∀ᶠ t : ℝ in 𝓝 1, t ^ 2 ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
        ((continuous_pow 2).tendsto' 1 1 (one_pow 2)).eventually
          (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hI] with t ht
      rw [height_apply hj,
        show ‖(p.1, t • p.2).2‖ ^ 2 = t ^ 2 by
          rw [norm_smul, hp1, mul_one, Real.norm_eq_abs, sq_abs], profile_eq_sub ht]
    have := mfderiv_ne_zero_of_hasDerivAt (hs.mdifferentiableAt (by simp))
      ((hc 1).mdifferentiableAt (by simp)) (h0.congr_of_eventuallyEq hev) (by norm_num)
    rwa [one_smul] at this
  · rw [setOf_nonneg_height hj]
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).image continuous_axisTube

/-- The standard solid torus in space has spheres bounding balls in its interior. -/
theorem spheresBoundBalls_setOf_pos_height :
    SpheresBoundBalls {x | 0 < height axisTube x} := by
  have hj := isOpenEmbedding_axisTube.injective
  rw [setOf_pos_height hj]
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  -- an outer parallel of the core avoids the torus
  let c : C(Circle, Circle × ℂ) := ⟨fun z => (z, 2), by fun_prop⟩
  have hdisj : axisTube '' (univ ×ˢ ball (0 : ℂ) 1) \ range (fun z => axisTube (c z)) =
      axisTube '' (univ ×ˢ ball (0 : ℂ) 1) := by
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ ⟨z, hz⟩
    have h := mem_ball_zero_iff.1 hp.2
    rw [← hj hz] at h
    norm_num [c] at h
  rw [← hdisj]
  exact spheresBoundBalls_axisTube_diff
    (isPreconnected_range (continuous_axisTube.comp c.continuous))
    (ContinuousMap.Homotopic.refl _) fun z => mem_range_self z

/-- A homeomorphism of the standard solid torus in space that fixes the edge is isotopic relative to
the edge to one that carries the meridian disc at one off it inside. -/
theorem exists_meridian_clear (f : {x // 0 ≤ height axisTube x} ≃ₜ {x // 0 ≤ height axisTube x})
    (hf : ∀ x, height axisTube x.1 = 0 → f x = x) :
    ∃ φ : {x // 0 ≤ height axisTube x} ≃ₜ {x // 0 ≤ height axisTube x},
      IsIsotopicToIdRel {x | height axisTube x.1 = 0} φ ∧ ∀ x : {x // 0 ≤ height axisTube x},
        0 < height axisTube x.1 → (invFun axisTube x.1).1 = 1 →
          (invFun axisTube (φ (f x)).1).1 ≠ 1 := by
  classical
  have hj := isOpenEmbedding_axisTube.injective
  have hjl := isLocalDiffeomorph_axisTube
  have hinvj : ∀ p, invFun axisTube (axisTube p) = p := leftInverse_invFun hj
  have hh := isCompactSide_height_axisTube
  have hnn := setOf_nonneg_height (f := axisTube) hj
  have hb := spheresBoundBalls_setOf_pos_height
  obtain ⟨_, _, hval, hbd, hinv⟩ := hh.exists_sideManifold
  set X := {x // 0 ≤ height axisTube x}
  have : CompactSpace X := isCompact_iff_compactSpace.1 hh.isCompact
  have hcoord : ∀ x : X, ∃ p : Circle × ℂ, ‖p.2‖ ≤ 1 ∧ axisTube p = x.1 := fun x => by
    obtain ⟨p, hp, e⟩ := hnn.subset x.2
    exact ⟨p, mem_closedBall_zero_iff.1 hp.2, e⟩
  -- the meridian disc
  let d : C(closedBall (0 : ℂ) 1, X) := ⟨fun u => ⟨axisTube (1, u),
    hnn.superset (mem_image_of_mem _ ⟨mem_univ _, u.2⟩)⟩,
    (continuous_axisTube.comp (by fun_prop)).subtype_mk _⟩
  let w : X → ℂ := fun x => ((invFun axisTube x.1).1 : ℂ)
  have hws : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ w := fun x => by
    obtain ⟨p, -, hp⟩ := hcoord x
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun axisTube) x.1 :=
      hp ▸ contMDiffAt_tubeInverse hj hjl p
    exact (contMDiff_coe_sphere.contMDiffAt.comp x.1 h1.fst).comp x hval.contMDiffAt
  set U : Set X := {x | 0 < (w x).re}
  set S : Set X := {x ∈ U | (w x).im = 0}
  have hone : ∀ z : Circle, 0 < (z : ℂ).re → (z : ℂ).im = 0 → z = 1 := fun z h1 h2 => by
    have h := Circle.norm_coe z
    rw [← Complex.re_add_im (z : ℂ), h2] at h
    simp [abs_of_pos h1] at h
    exact Subtype.ext (Complex.ext (by simpa using h) (by simpa using h2))
  have hSd : S = range d := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, e⟩ := hcoord x
      have : p.1 = 1 := hone _ (by simpa [U, w, ← e, hinvj] using h1)
        (by simpa [w, ← e, hinvj] using h2)
      exact ⟨⟨p.2, mem_closedBall_zero_iff.2 hp⟩,
        Subtype.ext ((congrArg axisTube
          (show ((1 : Circle), p.2) = p from Prod.ext this.symm rfl)).trans e)⟩
    · rintro ⟨u, rfl⟩
      simp [S, U, w, d, hinvj]
  have hdi : Injective d := fun u v h => Subtype.ext
    (Prod.ext_iff.1 (hj (congrArg Subtype.val h))).2
  let eS : closedBall (0 : ℂ) 1 ≃ₜ S :=
    (d.continuous.isClosedEmbedding hdi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hSd.symm)
  have hSS : IsSmoothTwoSidedSurface S := by
    refine ⟨hSd ▸ (isCompact_range d.continuous).isClosed, U, fun x => (w x).im,
      isOpen_lt continuous_const (Complex.continuous_re.comp hws.continuous),
      (Complex.imCLM.contDiff.contMDiff.comp hws).contMDiffOn, rfl, fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := hSd.subset hx
    set r : E3 → X := fun y => if hy : 0 ≤ height axisTube y then ⟨y, hy⟩ else d u
    have hr : ∀ y : X, r y = y := fun y => dif_pos y.2
    set c : ℝ → X := fun t => r (axisTube (Circle.exp t, u))
    have hcs : ∀ t, 0 ≤ height axisTube (axisTube (Circle.exp t, (u : ℂ))) := fun t =>
      hnn.superset (mem_image_of_mem _ ⟨mem_univ _, u.2⟩)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
      (hinv r hr).comp_contMDiff (f := fun t => axisTube (Circle.exp t, (u : ℂ)))
        (hjl.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)) hcs
    have hc0 : c 0 = d u := by
      show r _ = _
      rw [Circle.exp_zero]
      exact hr (d u)
    have hwc : ∀ t, w (c t) = Circle.exp t := fun t => by
      show ((invFun axisTube (r (axisTube (Circle.exp t, (u : ℂ)))).1).1 : ℂ) = _
      rw [show r (axisTube (Circle.exp t, (u : ℂ))) = ⟨_, hcs t⟩ from dif_pos _, hinvj]
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ), fun hb => ?_, ?_⟩
    · have hmd := (hc 0).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hd : HasDerivAt (fun t => extChartAt (𝓡∂ 3) (c 0) (c t))
          (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) 0 := by
        have h1 := hmd.hasMFDerivAt.2
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id] at h1
        exact HasFDerivAt.hasDerivAt (f' := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ) (𝓡∂ 3) c 0)) (h1.hasFDerivAt univ_mem)
      have hl := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hd
      have h0 : (extChartAt (𝓡∂ 3) (c 0) (c 0)) 0 = 0 := by
        have hb' : (𝓡∂ 3).IsBoundaryPoint (c 0) := by
          rw [hc0]
          exact hb
        rw [ModelWithCorners.isBoundaryPoint_iff,
          frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
        exact hb'.symm
      have hmin : IsLocalMin (fun t => extChartAt (𝓡∂ 3) (c 0) (c t) 0) 0 :=
        Eventually.of_forall fun t => by
          show extChartAt (𝓡∂ 3) (c 0) (c 0) 0 ≤ _
          rw [h0]
          exact (chartAt (EuclideanHalfSpace 3) (c 0) (c t)).2
      exact hmin.hasDerivAt_eq_zero hl
    · intro h0
      have him : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => (w x).im :=
        Complex.imCLM.contDiff.contMDiff.comp hws
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun x => (w x).im) ∘ c) 0 _ :=
        ((him (c 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
          ((hc 0).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun x => (w x).im) ∘ c) 0 _ :=
        (show HasDerivAt ((fun x => (w x).im) ∘ c) 1 0 by
          have := (Real.hasDerivAt_sin 0)
          rw [Real.cos_zero] at this
          exact this.congr_of_eventuallyEq (.of_forall fun t => by
            simp [hwc, Complex.exp_ofReal_mul_I_im])).hasFDerivAt.hasMFDerivAt
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
      rw [hc0] at h3
      exact one_ne_zero (α := ℝ) ((one_smul ℝ (1 : ℝ)).symm.trans (h3.symm.trans h0))
  have hSinj : IsPi1Injective S := fun x => by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have := eS.symm.toHomotopyEquiv.simplyConnectedSpace
    exact injective_of_subsingleton _
  have hSmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 X).Nonempty :=
      fun x hx => by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    let one : closedBall (0 : ℂ) 1 := ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩
    refine ⟨d one, (hSd ▸ isPreconnected_range d.continuous).subset_connectedComponentIn hx
      subset_rfl (hSd.superset (mem_range_self _)), hbd.superset ?_⟩
    exact (setOf_height_eq_zero hj).superset
      (mem_image_of_mem _ ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (norm_one (α := ℂ))⟩)
  -- position, without circles off the edge
  obtain ⟨ψ, hψ, hpos⟩ := hh.exists_crossing_image hval hbd hinv hSS (f := f) hf
  rw [← image_comp ψ f] at hpos
  obtain ⟨χ, hχ, hpos', hinj⟩ := exists_isEdgePosition_isPi1Injective (standardOrientation 3)
    hh.contMDiff.continuous hbd hb hSS hSinj hSmeet (g := f.trans ψ)
    (fun x hx => (congrArg ψ (hf x hx)).trans (hψ.fixesPathClasses.apply_eq hx)) hpos
  refine ⟨ψ.trans χ, hψ.trans hχ, fun x hx hx1 hφ => ?_⟩
  obtain ⟨O, S', T', -, hsub, hS', hT', hY, -, hcirc, C, hC⟩ := hpos'
  have hS1 : ∀ y : X, (invFun axisTube y.1).1 = 1 → y ∈ S := fun y hy => by
    simp [S, U, w, hy]
  set y := χ (ψ (f x))
  set A : Set X := (S ∩ χ '' ((f.trans ψ) '' S)) \ {z | height axisTube z.1 = 0}
  have hy0 : height axisTube y.1 ≠ 0 := fun h => hx.ne' (by
    have h' : χ (ψ (f y)) = y := by
      exact (congrArg (fun z => χ (ψ z)) (hf y h)).trans
        ((congrArg χ (hψ.fixesPathClasses.apply_eq h : ψ y = y)).trans
          (hχ.fixesPathClasses.apply_eq h))
    exact (f.injective (ψ.injective (χ.injective h'))) ▸ h)
  have hyA : y ∈ A := ⟨⟨hS1 y hφ, ⟨_, ⟨x, hS1 x hx1, rfl⟩, rfl⟩⟩, hy0⟩
  obtain ⟨γ, hγ, ⟨z₀, hz₀⟩, hγr⟩ :=
    hcirc y.1 ⟨⟨hS'.ge hyA.1.1, hT'.ge hyA.1.2⟩, hsub y.2⟩
  let γP : C(Circle, ↥(S' ∩ T' ∩ O)) := ⟨fun z => ⟨γ z, hγr ⟨z, rfl⟩⟩, by fun_prop⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hpos0 : ∀ z, 0 < height axisTube (γ z) := fun z => (hC.nonneg (γP z)).lt_of_ne fun e =>
    hy0 ((congrArg (height axisTube) hz₀).symm.trans
      ((isPreconnected_range γP.continuous).subset_isClopen hC.isClopen_edge
        ⟨γP z, mem_range_self z, e.symm⟩ (mem_range_self z₀)))
  let γA : C(Circle, X) := ⟨fun z => ⟨γ z, (hpos0 z).le⟩, by fun_prop⟩
  have hγA : range γA ⊆ A := range_subset_iff.2 fun z =>
    ⟨⟨hS'.le (hγr ⟨z, rfl⟩).1.1, hT'.le (hγr ⟨z, rfl⟩).1.2⟩, (hpos0 z).ne'⟩
  refine hinj.not_nullhomotopic_circle (fun a b e => hγ (congrArg Subtype.val e)) hγA ?_ ?_
  · let k : A → ↥(S' ∩ T' ∩ O) := fun z =>
      ⟨z.1.1, ⟨hS'.ge z.2.1.1, hT'.ge z.2.1.2⟩, hsub z.1.2⟩
    convert (C.isClopen_of_mem_circlesIn hY (c := range γ) ⟨γ, hγ, rfl, hγr⟩).preimage
      (f := k) (((continuous_subtype_val (p := fun y : E3 => 0 ≤ height axisTube y)).comp
        (continuous_subtype_val (p := (· ∈ A)))).subtype_mk _) using 1
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  · let j : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let γS : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => eS.symm ⟨γA z, (hγA (mem_range_self z)).1.1⟩, by fun_prop⟩
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have h := ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left γS).comp_right
      (j.comp (eS : C(closedBall (0 : ℂ) 1, S)))
    convert h using 1
    ext z : 1
    simp [γS, j]

/-- **Rigidity of the solid torus.** A homeomorphism of `S¹ × ℂ` that is the identity off the open
unit solid torus is isotopic to the identity relative to the outside. -/
theorem isIsotopicToIdRel_solidTorus (φ : Circle × ℂ ≃ₜ Circle × ℂ)
    (hφ : ∀ p, 1 ≤ ‖p.2‖ → φ p = p) :
    IsIsotopicToIdRel {p : Circle × ℂ | 1 ≤ ‖p.2‖} φ := by
  have hj := isOpenEmbedding_axisTube.injective
  have hinvj : ∀ p, invFun axisTube (axisTube p) = p := leftInverse_invFun hj
  have hmem : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 ↔ ‖(φ p).2‖ ≤ 1 := fun p => by
    refine ⟨fun h => by_contra fun h' => h' ?_, fun h => by_contra fun h' => h' ?_⟩
    · rwa [φ.injective (hφ _ (not_le.1 h').le)]
    · rwa [hφ _ (not_le.1 h').le] at h
  set S : Set (Circle × ℂ) := {p | ‖p.2‖ ≤ 1}
  let g : S ≃ₜ S := φ.subtype hmem
  have : CompactSpace S := isCompact_iff_compactSpace.1 <| by
    have : S = univ ×ˢ closedBall (0 : ℂ) 1 := Set.ext fun p => by simp [S]
    rw [this]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  -- the coordinates of the product and of the side in space
  let u : S ≃ₜ Circle × closedBall (0 : ℂ) 1 :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, mem_closedBall_zero_iff.2 p.2⟩)
      invFun := fun q => ⟨(q.1, q.2), mem_closedBall_zero_iff.1 q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hnn := setOf_nonneg_height (f := axisTube) hj
  let e₀ : S → {x // 0 ≤ height axisTube x} := fun p => ⟨axisTube p.1,
    hnn.superset (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 p.2⟩)⟩
  have he₀ : Bijective e₀ := ⟨fun p q h => Subtype.ext (hj (congrArg Subtype.val h)), fun x => by
    obtain ⟨p, hp, hpx⟩ := hnn.subset x.2
    exact ⟨⟨p, mem_closedBall_zero_iff.1 hp.2⟩, Subtype.ext hpx⟩⟩
  let e : S ≃ₜ {x // 0 ≤ height axisTube x} :=
    (show Continuous (Equiv.ofBijective e₀ he₀) from
      (continuous_axisTube.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
  have he : ∀ p : S, (e p).1 = axisTube p.1 := fun p => rfl
  have hedge : ∀ p : S, height axisTube (e p).1 = 0 ↔ ‖p.1.2‖ = 1 := fun p => by
    have h := Set.ext_iff.1 (setOf_height_eq_zero (f := axisTube) hj) (axisTube p.1)
    rw [mem_ofPred_eq, hj.mem_set_image] at h
    exact h.trans (by simp)
  have hgfix : ∀ p : S, ‖p.1.2‖ = 1 → g p = p := fun p hp => Subtype.ext (hφ _ hp.ge)
  -- clear the disc, then cut along it
  obtain ⟨η, hη, hclear⟩ := exists_meridian_clear (e.symm.trans (g.trans e)) fun x hx => by
    show e (g (e.symm x)) = x
    rw [hgfix _ ((hedge _).1 (by rwa [e.apply_symm_apply])), e.apply_symm_apply]
  set η' : S ≃ₜ S := e.trans (η.trans e.symm)
  have hη' : IsIsotopicToIdRel {p : S | ‖p.1.2‖ = 1} η' := by
    refine IsIsotopicToIdRel.mono ?_ (hη.conj e.symm)
    exact fun p hp => ⟨e p, (hedge p).2 hp, e.symm_apply_apply p⟩
  set k := g.trans η'
  have hk := isIsotopicToIdRel_of_meridian_clear (u.symm.trans (k.trans u))
    (fun q hq => by
      show u (η' (g (u.symm q))) = q
      rw [hgfix (u.symm q) hq]
      exact (congrArg u (hη'.fixesPathClasses.apply_eq (x := u.symm q) hq :)).trans
        (u.apply_symm_apply q))
    fun v hv => by
      let p : S := u.symm (1, v)
      have hp0 : 0 < height axisTube (e p).1 :=
        (e p).2.lt_of_ne fun h => hv.ne ((hedge p).1 h.symm)
      have h := hclear (e p) hp0 (by rw [he, hinvj]; rfl)
      intro hv'
      refine h ?_
      show (invFun axisTube (η (e (g (e.symm (e p))))).1).1 = 1
      rw [e.symm_apply_apply, ← e.apply_symm_apply (η (e (g p))), he, hinvj]
      exact hv'
  have hg : IsIsotopicToIdRel {p : S | ‖p.1.2‖ = 1} g := by
    have h1 : IsIsotopicToIdRel {p : S | ‖p.1.2‖ = 1}
        (u.symm.symm.trans ((u.symm.trans (k.trans u)).trans u.symm)) := by
      refine IsIsotopicToIdRel.mono ?_ (hk.conj u.symm)
      exact fun p hp => ⟨u p, hp, u.symm_apply_apply p⟩
    convert h1.trans hη'.symm using 1
    exact Homeomorph.ext fun p => by simp [k]
  exact isIsotopicToIdRel_of_closedPiece (T := {p : Circle × ℂ | 1 ≤ ‖p.2‖})
    (isClosed_le continuous_snd.norm continuous_const)
    (isClosed_le continuous_const continuous_snd.norm)
    (eq_univ_of_forall fun p => le_total ‖p.2‖ 1) (fun x hx => le_antisymm x.2 hx) hg
    (fun _ => rfl) hφ

end SpineCalculus

end
