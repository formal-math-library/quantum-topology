/-
The vertical ribbons at the circles which are not glued, as a graph in a handle space.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.Operations.CoreFigure
import Canon.Lemmas.CGP.TubeChart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Tubes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The verticals of a handle space

Coordinates about lines between the two ends of a bordism, regular, disjoint and equal to the
collars over the discs at the ends, carry a graph of straight ribbons, drawn in straight tubes of
the cube.  So the vertical ribbons at the circles which are not glued form a graph of the handle
space, inside the small discs of these circles below the top.

## Main results

* `BordismPresentation.ModularFunctor.exists_tubeLineGraph`: lines over any circles of the bottom.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_keepGraph`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold
open CGP (tube tubeCentre)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- A point of a disc of a model determines the disc and the parameter. -/
theorem SmoothModel.disc_inj {i j : S.index} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : X.disc i z = X.disc j w) : i = j ∧ z = w :=
  disc_eq_disc_imp hz hw (X.homeo.injective h)

/-- Below the top the map of a handle space is injective. -/
theorem IsHandleMap.eq_of_apply_eq (hq : IsHandleMap G X Y B q r) {x y : X.surface.carrier}
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : s < 1 ∨ t < 1)
    (he : q (x, s) = q (y, t)) : x = y ∧ s = t := by
  rcases (hq.eq_iff (x, s) ⟨trivial, hs⟩ (y, t) ⟨trivial, ht⟩).1 he with e | ⟨e, e', -⟩
  · exact Prod.ext_iff.1 e
  · exact absurd h (by simp only at e e'; subst e e'; norm_num)

/-- The coordinate of a tube lies in the disc of radius `1/8`. -/
theorem tubePlace_mem_ball_eighth {n : ℕ} {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ tube n i) (m a : ℝ) :
    (tubePlace (1 / 8) (tubeCentre n i) m a p).1 ∈ ball (0 : ℂ) (1 / 8) := by
  have hw : CGP.tubeWidth n ≤ 1 / 2 := by
    rw [CGP.tubeWidth, div_le_iff₀ (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [mem_ball_zero_iff]
  show ‖((1 / 8 : ℝ) : ℂ) * (-Complex.I) * _‖ < 1 / 8
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)) ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 : |p.1 - (tubeCentre n i).1| < CGP.tubeWidth n := hp.1
  have h2 : |p.2.1 - (tubeCentre n i).2| < CGP.tubeWidth n := hp.2
  linarith

/-- The place of the coordinate map of a tube carries the framing of its axis to `-i`. -/
theorem hasFDerivAt_tubePlace (l : ℝ) (c : ℝ × ℝ) (m a : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (tubePlace l c m a)
      (fderiv ℝ (tubePlace l c m a) p) p ∧
      ∀ x y t : ℝ, fderiv ℝ (tubePlace l c m a) p (x, y, t) =
        ((l : ℝ) * (-Complex.I) * ((x : ℝ) + (y : ℝ) * Complex.I), m * t) := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => ((l : ℝ) * (-Complex.I) * ((v.1 : ℝ) + (v.2.1 : ℝ) * Complex.I), m * v.2.2)
      map_add' := fun v w => Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun k v => Prod.ext (by simp; ring) (by simp; ring) }
  have e : tubePlace l c m a = fun x => L x + (-(L (c.1, c.2, 0)).1, a) :=
    funext fun x => Prod.ext (by simp [tubePlace, L]; ring) (by simp [tubePlace, L])
  have h : HasFDerivAt (tubePlace l c m a) L p := e ▸ L.hasFDerivAt.add_const _
  exact ⟨h.differentiableAt.hasFDerivAt, fun x y t => by rw [h.fderiv]; rfl⟩

variable {C : Type u}

/-- The decorated surface of a model with the marks at some of the circles. -/
theorem image_mark_subset (X : SmoothModel S) (l : S.index → C) (K : Set S.index) :
    (fun i => X.mark i (l i)) '' K ⊆ (X.decorate l).marks :=
  image_subset_range _ _

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Lines between the ends as a graph**: coordinates about lines from some circles of the
bottom to the circles of the top carry straight ribbons, inside the small discs. -/
theorem exists_tubeLineGraph {W : BordismB X.surface Y.surface} {k : T.index → S.index}
    {ψ : T.index → ℂ × ℝ → W.carrier} {H : ℝ} (hH : 0 < H)
    (hreg : ∀ j, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo 0 H,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (ψ j) p)
    (hinj : ∀ i j, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo 0 H,
      ∀ p' ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo 0 H, ψ i p = ψ j p' → i = j ∧ p = p')
    (hends : ∃ d > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ s ∈ Ioo 0 d,
      ψ j (z, s) = W.inCollar (halfLineMk s, X.disc (k j) z) ∧
        ψ j (z, H - s) = W.outCollar (halfLineMk s, Y.disc j z))
    {lS : S.index → C} {l : T.index → C} (hl : ∀ j, lS (k j) = l j)
    {A : Set (MarkedPoint C X.surface)} {hA : A ⊆ (X.decorate lS).marks}
    (hA' : A = (fun i => X.mark i (lS i)) '' range k) :
    ∃ K : CobordismGraph (S := (X.decorate lS).withMarks A hA) (S' := Y.decorate l) W,
      K.figure = (⋃ j, rod (ψ j) (Ioo 0 H) (l j), ∅) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ j, ∃ w ∈ ball (0 : ℂ) (1 / 8) ×ˢ Ioo 0 H,
          K.chart h p = ψ j w := by
  classical
  obtain ⟨δ, hδ, hend⟩ := hends
  subst hA'
  set n := Nat.card T.index
  let e : Fin n ≃ T.index := (Finite.equivFin T.index).symm
  let P : MovingPoints (Fin n) C :=
    { pos := fun i _ => tubeCentre n i
      frame := fun _ _ => (8, 0)
      colour := fun i => l (e i)
      dir := fun _ => true
      pos_contDiff := fun _ => contDiff_const
      frame_contDiff := fun _ => contDiff_const
      pos_mem := fun i _ => CGP.tubeCentre_mem_openSquare n i
      frame_ne_zero := fun _ _ => by simp
      pos_injective := fun i j _ h =>
        CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i) (h ▸ CGP.tubeCentre_mem_tube n j)
      const_near := ⟨1, one_pos, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩ }
  let place : Fin n → ℝ × ℝ × ℝ → ℂ × ℝ := fun i => tubePlace (1 / 8) (tubeCentre n i) H 0
  let Φ := fun i : Fin n => tubeDiffeo (tubeCentre n i) 0 (by norm_num : (1 / 8 : ℝ) ≠ 0) hH.ne'
  let N : Set (ℝ × ℝ × ℝ) := {p | (∃ i, (p.1, p.2.1) ∈ tube n i) ∧ p.2.2 ∈ Ioo (0 : ℝ) 1}
  let φ : N.Nonempty → ℝ × ℝ × ℝ → W.carrier := fun h p =>
    if hp : ∃ i, (p.1, p.2.1) ∈ tube n i then ψ (e hp.choose) (place hp.choose p)
    else ψ (e h.choose_spec.1.choose) (0, 0)
  have hφ : ∀ h {i p}, ((p : ℝ × ℝ × ℝ).1, p.2.1) ∈ tube n i → φ h p = ψ (e i) (place i p) := by
    intro h i p hp
    have hp' : ∃ i, (p.1, p.2.1) ∈ tube n i := ⟨i, hp⟩
    simp only [φ, dif_pos hp']
    rw [CGP.eq_of_mem_tube hp'.choose_spec hp]
  have hev : ∀ h {i p}, ((p : ℝ × ℝ × ℝ).1, p.2.1) ∈ tube n i →
      φ h =ᶠ[𝓝 p] ψ (e i) ∘ place i := fun h i p hp => by
    filter_upwards [((CGP.isOpen_tube n i).preimage
      (show Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop)).mem_nhds hp] with x hx
    exact hφ h hx
  have hplace : ∀ i (w : ℝ × ℝ) (t : ℝ),
      place i (w.1, w.2, t) = ((place i (w.1, w.2, 0)).1, H * t) := fun i w t => by
    simp [place, tubePlace]
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 8) → z ∈ ball (0 : ℂ) (1 / 4) := fun hz =>
    ball_subset_ball (by norm_num) hz
  have hmem : ∀ {i} {p : ℝ × ℝ × ℝ}, (p.1, p.2.1) ∈ tube n i → p.2.2 ∈ Ioo (0 : ℝ) 1 →
      place i p ∈ ball (0 : ℂ) (1 / 8) ×ˢ Ioo 0 H := fun {i p} hi ht => by
    refine ⟨tubePlace_mem_ball_eighth hi H 0, ?_, ?_⟩ <;> simp [place, tubePlace, hH, ht.1, ht.2]
  have hloc : ∀ h, ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (φ h) p := by
    rintro h p ⟨⟨i, hi⟩, ht⟩
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier ((Φ i).isLocalDiffeomorph p)
        (hreg (e i) _ ⟨hball (hmem hi ht).1, (hmem hi ht).2⟩)) (hev h hi).symm
  have hne : ∀ i : Fin n, N.Nonempty := fun i =>
    ⟨((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2),
      ⟨i, CGP.tubeCentre_mem_tube n i⟩, by norm_num⟩
  -- the discs read in the tubes
  have hdisc : ∀ {F : ParametrizedSurface} (M : SmoothModel F) (j : F.index) (i : Fin n),
      let g : ℝ × ℝ → M.surface.carrier := fun w => M.disc j (place i (w.1, w.2, 0)).1
      g (tubeCentre n i) = M.disc j 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (tubeCentre n i) (8, 0) = M.framing j := by
    intro F M j i g
    let A : ℝ × ℝ → ℂ := fun w => (place i (w.1, w.2, 0)).1
    have hA0 : A (tubeCentre n i) = 0 := by simp [A, place, tubePlace]
    have hA : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ (place i) ((tubeCentre n i).1, (tubeCentre n i).2, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)))) (tubeCentre n i) := by
      refine (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp (tubeCentre n i)
        (HasFDerivAt.comp (tubeCentre n i) (hasFDerivAt_tubePlace _ _ _ _ _).1 ?_)
      exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (M.disc j) (A (tubeCentre n i)) := by
      rw [hA0]
      exact (M.smooth j 0 (mem_ball_self (by norm_num))).mdifferentiableAt (n := ∞) (by simp)
    refine ⟨congrArg (M.disc j) hA0, ?_⟩
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (M.disc j ∘ A) (tubeCentre n i) (8, 0) = _
    rw [mfderiv_comp (tubeCentre n i) hd hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hA.fderiv, hA0]
    show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (M.disc j) 0
      ((fderiv ℝ (place i) ((tubeCentre n i).1, (tubeCentre n i).2, 0) (8, 0, 0)).1) = _
    rw [(hasFDerivAt_tubePlace _ _ _ _ _).2]
    show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (M.disc j) 0 _ =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (M.disc j) 0 (-Complex.I)
    congr 1
    push_cast
    ring_nf
    rfl
  have hu : ∀ {u : ℝ}, u ∈ Ioo 0 (min δ H) → u < δ ∧ u / H ∈ Ioo (0 : ℝ) 1 := fun {u} hu =>
    ⟨hu.2.trans_le (min_le_left _ _), div_pos hu.1 hH,
      (div_lt_one hH).2 (hu.2.trans_le (min_le_right _ _))⟩
  have hk₀ : Tendsto (fun u : ℝ => u / H) (𝓝[>] 0) (𝓝 (level false)) := by
    simpa [level] using ((continuous_id.div_const H).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hk₁ : Tendsto (fun u : ℝ => 1 - u / H) (𝓝[>] 0) (𝓝 (level true)) := by
    simpa [level, Pi.sub_def] using ((continuous_const.sub (continuous_id.div_const H)).tendsto
      (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hbot : ∀ i, IsProductEnd W.inCollar N (φ (hne i)) false
      (tubeCentre n i, ((8 : ℝ), (0 : ℝ)), l (e i), true)
      (X.mark (k (e i)) (lS (k (e i)))) := fun i => by
    refine ⟨(hl (e i)).symm, rfl, fun w => X.disc (k (e i)) (place i (w.1, w.2, 0)).1,
      fun u => u / H, tube n i, min δ H, CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i,
      lt_min hδ hH, (continuous_id.div_const H).continuousOn, fun u h => (hu h).2, hk₀,
      (hdisc X _ i).1, (hdisc X _ i).2, fun w hw u h => ⟨⟨⟨i, hw⟩, (hu h).2⟩, ?_⟩⟩
    rw [hφ _ hw, hplace i w, mul_div_cancel₀ _ hH.ne']
    exact (hend _ _ (hball (tubePlace_mem_ball_eighth (p := (w.1, w.2, 0)) hw H 0)) u
      ⟨h.1, (hu h).1⟩).1
  have htop : ∀ i, IsProductEnd W.outCollar N (φ (hne i)) true
      (tubeCentre n i, ((8 : ℝ), (0 : ℝ)), l (e i), true) (Y.mark (e i) (l (e i))) := fun i => by
    refine ⟨rfl, rfl, fun w => Y.disc (e i) (place i (w.1, w.2, 0)).1, fun u => 1 - u / H,
      tube n i, min δ H, CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i, lt_min hδ hH,
      (continuous_const.sub (continuous_id.div_const H)).continuousOn, fun u h => ?_, hk₁,
      (hdisc Y _ i).1, (hdisc Y _ i).2, fun w hw u h => ⟨⟨⟨i, hw⟩, ?_⟩, ?_⟩⟩
    · exact ⟨by linarith [(hu h).2.2], by linarith [(hu h).2.1]⟩
    · exact ⟨by linarith [(hu h).2.2], by linarith [(hu h).2.1]⟩
    rw [hφ _ hw, hplace i w, mul_sub, mul_one, mul_div_cancel₀ _ hH.ne']
    exact (hend _ _ (hball (tubePlace_mem_ball_eighth (p := (w.1, w.2, 0)) hw H 0)) u
      ⟨h.1, (hu h).1⟩).2
  let K : CobordismGraph
      (S := (X.decorate lS).withMarks ((fun i => X.mark i (lS i)) '' range k) hA)
      (S' := Y.decorate l) W :=
    { bottom := P.boundary 0
      top := P.boundary 1
      diagram := P.diagram
      nhd := N
      chart := φ
      isOpen_nhd := by
        show IsOpen ({p : ℝ × ℝ × ℝ | ∃ i, (p.1, p.2.1) ∈ tube n i} ∩
          (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo (0 : ℝ) 1)
        refine IsOpen.inter ?_ (isOpen_Ioo.preimage (by fun_prop))
        simp only [ofPred_exists]
        exact isOpen_iUnion fun i => (CGP.isOpen_tube n i).preimage (by fun_prop)
      support_subset_nhd := by
        rintro p ⟨hp | hp, hcube⟩
        · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
          exact ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hcube.2⟩
        · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
          exact c.elim0
      contMDiffOn_chart := fun h p hp => (hloc h p hp).contMDiffAt.contMDiffWithinAt
      injOn_chart := by
        rintro h p ⟨⟨i, hi⟩, hp⟩ p' ⟨⟨j, hj⟩, hp'⟩ he
        rw [hφ h hi, hφ h hj] at he
        obtain ⟨e₁, e₂⟩ := hinj _ _ _ ⟨hball (hmem hi hp).1, (hmem hi hp).2⟩ _
          ⟨hball (hmem hj hp').1, (hmem hj hp').2⟩ he
        obtain rfl := e.injective e₁
        exact (Φ i).injective e₂
      preservesAt_chart := by
        rintro h p ⟨⟨i, hi⟩, hp⟩
        exact (preservesAt_tube (i := k (e i)) (r := 1 / 4) (top := H) (by norm_num) hH hδ
          (hreg (e i)) (fun z hz u hu => (hend (e i) z hz u hu).1) (by norm_num : (0 : ℝ) < 1 / 8)
          hH (tubeCentre n i) 0 ⟨hball (hmem hi hp).1, (hmem hi hp).2⟩)
          |>.congr_of_eventuallyEq (hev h hi).symm
      bottom_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, mem_image_of_mem _ (mem_range_self (e i)), hne i, hbot i⟩
      marks_bottom := by
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨_, ⟨i, rfl⟩, hne i, hbot i⟩
      top_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, mem_range_self (e i), hne i, htop i⟩
      marks_top := by
        rintro _ ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨_, ⟨i, rfl⟩, hne i, htop i⟩ }
  -- the ribbons of the axes
  have key : ∀ h (i : Fin n), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a b c : ℝ,
      pushPoint (φ h) (P.curve i t, (a * outward true) • P.velocity i t,
          b • P.normal i t + c • P.velocity i t, l (e i)) =
        ⟨ψ (e i) (0, H * t),
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (ψ (e i)) (0, H * t) ((0 : ℂ), H * a),
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (ψ (e i)) (0, H * t) (b • (-Complex.I : ℂ), H * c),
          l (e i)⟩ := by
    intro h i t ht a b c
    have hc : place i (P.curve i t) = (0, H * t) := by
      simp [place, tubePlace, MovingPoints.curve, P]
    have hi : ((P.curve i t).1, (P.curve i t).2.1) ∈ tube n i := CGP.tubeCentre_mem_tube n i
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (ψ (e i)) (place i (P.curve i t)) := by
      rw [hc]
      exact (hreg (e i) _ ⟨mem_ball_self (by norm_num), mul_pos hH ht.1,
        mul_lt_of_lt_one_right hH ht.2⟩).mdifferentiableAt (by simp)
    have hL : ∀ v : ℝ × ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (φ h) (P.curve i t) v :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (ψ (e i)) (0, H * t)
            (((1 / 8 : ℝ) : ℂ) * (-Complex.I) * ((v.1 : ℂ) + (v.2.1 : ℂ) * Complex.I),
              H * v.2.2) := fun v => by
      rw [(hev h hi).mfderiv_eq, mfderiv_comp (P.curve i t) hd
        (hasFDerivAt_tubePlace _ _ _ _ _).1.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (ψ (e i)) (place i (P.curve i t)) _ = _
      rw [hc]
      exact congrArg _ ((hasFDerivAt_tubePlace _ _ _ _ _).2 v.1 v.2.1 v.2.2)
    refine figurePoint_ext ((hφ h hi).trans (congrArg _ hc)) ((hL _).trans (congrArg _ ?_))
      ((hL _).trans (congrArg _ ?_)) _
    · simp [MovingPoints.velocity, P, outward]
    · simp [MovingPoints.velocity, MovingPoints.normal, P, Complex.real_smul]
      ring
  refine ⟨K, Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_),
    fun h p hp => ?_⟩
  · refine (K.mem_figure_fst_iff z).trans ?_
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      obtain ⟨i, t, -, a, ha, b, hb, c, rfl⟩ :=
        (congrArg Prod.fst (MovingPoints.figure_diagram P)).le hw
      refine mem_iUnion.2 ⟨e i, H * t, ⟨mul_pos hH hc.2.1, mul_lt_of_lt_one_right hH hc.2.2⟩,
        H * a, mul_pos hH ha, b, hb, H * c, key h i t hc.2 a b c⟩
    · intro hz
      obtain ⟨j, u, hu', a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨i, rfl⟩ := e.surjective j
      have ht : u / H ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu'.1 hH, (div_lt_one hH).2 hu'.2⟩
      refine ⟨hne i, _, (congrArg Prod.fst (MovingPoints.figure_diagram P)).ge
        ⟨i, u / H, Ioo_subset_Icc_self ht, a / H, div_pos ha hH, b, hb, c / H, rfl⟩,
        ⟨CGP.tubeCentre_mem_openSquare n i, ht⟩, (key (hne i) i _ ht _ b _).trans ?_⟩
      rw [mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hH.ne']
  · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (K.mem_figure_snd_iff z).1 hz
    exact c.elim0
  · obtain ⟨⟨i, hi⟩, ht⟩ := hp
    exact ⟨e i, _, hmem hi ht, hφ h hi⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Below the top the coordinates about the verticals are disjoint. -/
theorem IsHandleMap.keepCoord_inj (hq : IsHandleMap G X Y B q r) {i j : T.index} {p p' : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Ico (0 : ℝ) 1)
    (hp' : p' ∈ closedBall (0 : ℂ) 1 ×ˢ Ico (0 : ℝ) 1)
    (he : discCoord X (G.keep i) q p = discCoord X (G.keep j) q p') : i = j ∧ p = p' := by
  obtain ⟨e₁, e₂⟩ := hq.eq_of_apply_eq (Ico_subset_Icc_self hp.2) (Ico_subset_Icc_self hp'.2)
    (Or.inl hp.2.2) he
  obtain ⟨e₃, e₄⟩ := X.disc_inj hp.1 hp'.1 e₁
  exact ⟨G.injective_keep e₃, Prod.ext e₄ e₂⟩

/-- **The verticals as a graph**: in a handle space the vertical ribbons at the circles which are
not glued form a graph, lying in the small discs of these circles below the top. -/
theorem IsHandleMap.exists_keepGraph (hq : IsHandleMap G X Y B q (1 / 4)) (lS : S.index → C)
    (l : T.index → C) (hl : ∀ j, lS (G.keep j) = l j) :
    ∃ K : CobordismGraph
        (S := (X.decorate lS).withMarks ((fun i => X.mark i (lS i)) '' range G.keep)
          (image_mark_subset X lS _))
        (S' := (Y.decorate l).withMarks (Y.decorate l).marks subset_rfl) B,
      K.figure = verticalPart ((fun i => X.mark i (lS i)) '' range G.keep) (Ioo 0 1)
          (fun t x => q (x, t)) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
          K.chart h p = q (X.disc (G.keep j) z, t) := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  obtain ⟨η, hη, hout⟩ := hq.eq_outCollar
  have hm : ∀ {p : ℂ × ℝ}, p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1 →
      p ∈ closedBall (0 : ℂ) 1 ×ˢ Ico (0 : ℝ) 1 := fun hp =>
    ⟨ball_subset_closedBall (ball_subset_ball (by norm_num) hp.1), Ioo_subset_Ico_self hp.2⟩
  obtain ⟨K, hK, hK'⟩ := exists_tubeLineGraph (X := X) (Y := Y) (W := B) (k := G.keep)
    (ψ := fun j => discCoord X (G.keep j) q) one_pos hq.regular_keep
    (fun i j p hp p' hp' he => hq.keepCoord_inj (hm hp) (hm hp') he)
    ⟨min δ η, lt_min hδ hη, fun j z hz s hs =>
      ⟨hin _ z hz s ⟨hs.1.le, hs.2.trans_le (min_le_left _ _)⟩,
        hout j z hz s ⟨hs.1.le, hs.2.trans_le (min_le_right _ _)⟩⟩⟩
    hl (A := (fun i => X.mark i (lS i)) '' range G.keep) (hA := image_mark_subset X lS _) rfl
  refine ⟨K, hK.trans (Prod.ext ?_ rfl), fun h p hp => ?_⟩
  · rw [verticalPart_marks X q _ lS _ fun i hi t ht => by
      obtain ⟨j, rfl⟩ := hi
      exact (hq.regular_keep j _ ⟨mem_ball_self (by norm_num), ht⟩).mdifferentiableAt (by simp),
      biUnion_range]
    simp only [hl]
  · obtain ⟨j, w, hw, e⟩ := hK' h p hp
    exact ⟨j, w.1, ball_subset_closedBall (ball_subset_ball (by norm_num) hw.1), w.2, hw.2, e⟩

end BordismPresentation.ModularFunctor

end
