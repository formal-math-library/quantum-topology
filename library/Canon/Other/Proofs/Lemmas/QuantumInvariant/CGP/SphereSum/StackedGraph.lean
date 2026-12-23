import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Position
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ColumnPushes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.TurnChart

/-!
# The two balls stacked in the column

When the high push is applied to the standard ball of the sphere and the upper one to the ball
about the pole, the sphere that shows the pictures of the two balls becomes a graph in space
inside the column, with the second picture below the first, and of one value with every graph in
space that an orientation-preserving diffeomorphism carries onto such a sphere.

## Main results

* `Canon.ColouredTriple.ColumnPushes.exists_stackedGraph`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A picture moved by a motion that a chart carries into the manifold is seen in the chart as
moved in space. -/
private lemma restrict_moved {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    {P : SpacePicture κ Coupon} {φ : E3 → M} {H : M → M} {A : AmbientIsotopy} {a b : ℝ}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ)
    (hH : ContMDiff (𝓡 3) (𝓡 3) ∞ H) (hHi : Injective H) (hab : b < a) (ha : a ≤ 4)
    (hA : ∀ s v, b ≤ ‖v‖ → A.toFun s v = v)
    (hev : ∀ v, ‖v‖ < a → H ∘ φ =ᶠ[𝓝 v] φ ∘ A.toFun 1)
    (hT : (RibbonPicture.ofGraph T).restrict (φ '' ball 0 4) = (P.restrict (ball 0 4)).map φ)
    (hd : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < a) {V : Set E3} (hV : V ⊆ ball 0 a) :
    ((RibbonPicture.ofGraph T).map H : RibbonPicture κ Coupon (𝓡 3) M).restrict (φ '' V) =
      ((P.map (A.toFun 1) : SpacePicture κ Coupon).restrict V).map φ := by
  have hlt : ∀ v, ‖A.toFun 1 v‖ < a → ‖v‖ < a := fun v hv => by
    rcases le_or_gt b ‖v‖ with h | h
    · rwa [hA 1 v h] at hv
    · exact h.trans hab
  have hpre : H ⁻¹' (φ '' V) = φ '' (A.toFun 1 ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨u, hu, e⟩
      have h1 : ‖A.invFun 1 u‖ < a :=
        hlt _ (by rw [A.right_inv]; exact mem_ball_zero_iff.1 (hV hu))
      refine ⟨A.invFun 1 u, ?_, hHi ?_⟩
      · rw [mem_preimage, A.right_inv]
        exact hu
      · exact ((hev _ h1).self_of_nhds).trans ((congrArg φ (A.right_inv 1 u)).trans e)
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, hv, ((hev v (hlt v (mem_ball_zero_iff.1 (hV hv)))).self_of_nhds).symm⟩
  have hsub : A.toFun 1 ⁻¹' V ⊆ ball 0 4 := fun v hv =>
    mem_ball_zero_iff.2 ((hlt v (mem_ball_zero_iff.1 (hV hv))).trans_le ha)
  have hlt' : ∀ v ∈ (P.restrict (A.toFun 1 ⁻¹' V)).points, ‖v‖ < a := by
    rintro v (⟨d, hd', rfl⟩ | hv)
    · exact hlt _ (mem_ball_zero_iff.1 (hV hd'.2))
    · obtain ⟨c, hc', p, rfl⟩ := mem_iUnion₂.1 hv
      exact hc c hc'.1 p
  have hd' : ∀ d ∈ (P.restrict (A.toFun 1 ⁻¹' V)).ribbons, d.direction.proj = d.framed.proj :=
    fun d hd' => hd d hd'.1
  rw [RibbonPicture.restrict_map, hpre, ← RibbonPicture.restrict_restrict _ (image_mono hsub),
    hT, RibbonPicture.restrict_map, hi.preimage_image, RibbonPicture.restrict_restrict _ hsub,
    RibbonPicture.restrict_map (A.toFun 1) P,
    RibbonPicture.map_map_of_eventuallyEq hd' (k := φ ∘ A.toFun 1)
      (fun z hz => hev z (hlt' z hz)) (fun z _ => (hφ z).mdifferentiableAt (by simp))
      (fun z _ => hH.mdifferentiableAt (by simp)),
    RibbonPicture.map_map_of_eventuallyEq hd' (g := A.toFun 1) (f := φ) (k := φ ∘ A.toFun 1)
      (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z _ => ((A.smooth_at 1).differentiable (by simp) z).mdifferentiableAt)
      fun z _ => (hφ _).mdifferentiableAt (by simp)]

namespace ColouredTriple.ColumnPushes

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {f : ℝ → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- A point of the graph of a sphere that shows a picture in a ball, in this ball, is a point of
the picture. -/
private lemma mem_points_of_shown {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree}
    {φ : E3 → SphereThree} (hφ : Injective φ) {P : SpacePicture _ _}
    (hT : (RibbonPicture.ofGraph T).restrict (φ '' ball 0 4) = (P.restrict (ball 0 4)).map φ)
    {v : E3} (hv : ‖v‖ < 4) (hm : φ v ∈ T.image) : v ∈ P.points := by
  have hp := RibbonPicture.mem_points_restrict ((RibbonPicture.points_ofGraph T).symm ▸ hm)
    (mem_image_of_mem φ (mem_ball_zero_iff.2 hv))
  rw [hT, RibbonPicture.points_map, hφ.mem_set_image] at hp
  exact RibbonPicture.points_restrict_subset _ _ hp

/-- The picture of a ball holds points of the piece. -/
private lemma mem_image_of_mem_points {φ : E3 → Y.manifold.carrier} {P : SpacePicture _ _}
    (hY : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ) {v : E3}
    (hv : v ∈ P.points) : φ v ∈ Y.graph.image := by
  rw [← RibbonPicture.points_ofGraph]
  refine RibbonPicture.points_restrict_subset _ (φ '' closedBall 0 4) ?_
  rw [hY, RibbonPicture.points_map]
  exact mem_image_of_mem φ hv

/-- **The stacked graph.** The sphere that shows the two pictures becomes, by the high push of its
standard ball and the upper push of the ball about the pole, a graph in space inside the part of
the column between the heights `16 / 5` and `24 / 5`, which shows the first picture pushed high
above the height `37 / 10` and the second, pushed and turned, below `43 / 10`. Its value is that
of every graph in space carried by an orientation-preserving diffeomorphism onto such a
sphere. -/
theorem exists_stackedGraph (C : ColumnPushes Y φ₁ φ₂ f) (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hfx : ∀ j, f (Encircled.lane t.length j) = x j)
    (hY₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P₁.map φ₁)
    (hY₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) = P₂.map φ₂)
    (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
    (hd₂ : ∀ q ∈ P₂.ribbons, q.direction.proj = q.framed.proj)
    (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1) (hc₂ : ∀ c ∈ P₂.coupons, ∀ p, ‖c.1 p‖ < 1)
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      (P₁.restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      (P₂.restrict (ball 0 4)).map turnChart) :
    ∃ S₀ : SpaceRibbonGraph r,
      (∀ V : Set (EuclideanSpace ℝ (Fin 3)), V ⊆ ball 0 (columnRadius (37 / 10)) →
        (RibbonPicture.ofGraph S₀.1).restrict V =
          ((P₁.map (C.high.toFun 1) : SpacePicture _ _)).restrict V) ∧
      (∀ V : Set (EuclideanSpace ℝ (Fin 3)), (∀ v ∈ V, columnRadius (43 / 10) < ‖v‖) →
        (RibbonPicture.ofGraph S₀.1).restrict V =
          ((P₂.map (sphereTurn ∘ C.upper.toFun 1) : SpacePicture _ _)).restrict V) ∧
      S₀.1.image ⊆ openColumnImage f (16 / 5) (24 / 5) ∧
      ∀ (T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree),
        (RibbonPicture.ofGraph T').restrict (toSphereThree '' ball 0 4) =
          (P₁.restrict (ball 0 4)).map toSphereThree →
        (RibbonPicture.ofGraph T').restrict (turnChart '' ball 0 4) =
          (P₂.restrict (ball 0 4)).map turnChart →
        ∀ D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
          IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
            D →
          ∀ S : SpaceRibbonGraph r,
            (RibbonPicture.ofGraph S.1).map (D ∘ toSphereThree) = RibbonPicture.ofGraph T' →
              S.value = S₀.value := by
  have hρ := fun y => columnRadius_mem y
  have h43 : columnRadius (43 / 10) < columnRadius (17 / 4) :=
    strictAnti_columnRadius (by norm_num)
  have h4337 : columnRadius (43 / 10) < columnRadius (37 / 10) :=
    strictAnti_columnRadius (by norm_num)
  have h17 : columnRadius (17 / 4) < columnRadius (15 / 4) :=
    strictAnti_columnRadius (by norm_num)
  have h1537 : columnRadius (15 / 4) < columnRadius (37 / 10) :=
    strictAnti_columnRadius (by norm_num)
  have hb₂ : 4 / columnRadius (37 / 10) < 4 / columnRadius (15 / 4) :=
    div_lt_div_of_pos_left four_pos (by linarith [(hρ (15 / 4)).1]) h1537
  have hbb : 4 / columnRadius (37 / 10) < 4 / columnRadius (43 / 10) :=
    div_lt_div_of_pos_left four_pos (by linarith [(hρ (43 / 10)).1]) h4337
  have h44 : 4 / columnRadius (43 / 10) ≤ 4 :=
    div_le_self (by norm_num) (by linarith [(hρ (43 / 10)).1])
  have hts : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree := fun w =>
    isLocalDiffeomorphAt_toSphereThree w
  obtain ⟨H₁, hH₁, hH₁e⟩ :=
    AmbientIsotopy.exists_ballPush hts toSphereThree_injective C.high h43 C.high_rest
  obtain ⟨H₂, hH₂, hH₂e⟩ := AmbientIsotopy.exists_ballPush isLocalDiffeomorph_turnChart
    turnChart_injective C.upper hb₂ C.upper_rest
  have hfix₁ := fun y hy => hH₁.apply_of_notMem (x := y) hy
  have hfix₂ := fun y hy => hH₂.apply_of_notMem (x := y) hy
  have hpos₁ := (hH₁.isCompactlyIsotopicToId).isOrientationPreserving
    (o := ManifoldOrientation.sphere 3)
  have hpos₂ := (hH₂.isCompactlyIsotopicToId).isOrientationPreserving
    (o := ManifoldOrientation.sphere 3)
  obtain ⟨Φ₁, -, -, -, rfl, -⟩ := hH₁
  obtain ⟨Φ₂, -, -, -, rfl, -⟩ := hH₂
  set H := (Φ₁ 1).trans (Φ₂ 1) with hHdef
  have hHapp : ∀ y, H y = Φ₂ 1 (Φ₁ 1 y) := fun y => rfl
  have hne0 : ∀ {w : E3}, turnChart w ≠ SphereThree.northPole → w ≠ 0 := fun hw e =>
    hw (e ▸ turnChart_zero)
  -- the standard chart sees the high push inside radius `37 / 10`
  have hev₁ : ∀ v : E3, ‖v‖ < columnRadius (37 / 10) →
      H ∘ toSphereThree =ᶠ[𝓝 v] toSphereThree ∘ C.high.toFun 1 := fun v hv => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with u hu
    show Φ₂ 1 (Φ₁ 1 (toSphereThree u)) = toSphereThree (C.high.toFun 1 u)
    rw [hH₁e]
    set w := C.high.toFun 1 u
    have hw : ‖w‖ < columnRadius (37 / 10) := by
      rcases le_or_gt (columnRadius (43 / 10)) ‖u‖ with h' | h'
      · rwa [show w = u from C.high_rest 1 u h']
      · exact ((AmbientIsotopy.norm_le_iff le_rfl C.high_rest u).2 h'.le).trans_lt h4337
    by_cases hm : toSphereThree w ∈ range turnChart
    · obtain ⟨q, hq⟩ := hm
      have hq0 : q ≠ 0 := hne0 (hq ▸ toSphereThree_ne_northPole w)
      have hwq : sphereTurn q = w :=
        toSphereThree_injective ((turnChart_eq hq0).symm.trans hq)
      rw [← hq, hH₂e, C.upper_rest 1 q]
      rw [← sphereTurn_sphereTurn q, hwq, norm_sphereTurn]
      refine div_le_div_of_nonneg_left (by norm_num) ?_ hw.le
      rw [← hwq, norm_sphereTurn]
      exact div_pos four_pos (norm_pos_iff.2 hq0)
    · exact hfix₂ _ fun ⟨q, _, hq⟩ => hm ⟨q, hq⟩
  -- the chart about the pole sees the upper push inside radius `43 / 10`
  have hev₂ : ∀ w : E3, ‖w‖ < 4 / columnRadius (43 / 10) →
      H ∘ turnChart =ᶠ[𝓝 w] turnChart ∘ C.upper.toFun 1 := fun w hw => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
    show Φ₂ 1 (Φ₁ 1 (turnChart u)) = turnChart (C.upper.toFun 1 u)
    suffices e₁ : Φ₁ 1 (turnChart u) = turnChart u by rw [e₁, hH₂e]
    by_cases hm : turnChart u ∈ range toSphereThree
    · obtain ⟨q, hq⟩ := hm
      have hu0 : u ≠ 0 := hne0 (hq ▸ toSphereThree_ne_northPole q)
      have hqu : q = sphereTurn u := toSphereThree_injective (hq.trans (turnChart_eq hu0))
      rw [← hq, hH₁e, C.high_rest 1 q]
      rw [hqu, norm_sphereTurn, le_div_iff₀ (norm_pos_iff.2 hu0)]
      have := (lt_div_iff₀ (by linarith [(hρ (43 / 10)).1])).1 hu
      linarith
    · exact hfix₁ _ fun ⟨q, _, hq⟩ => hm ⟨q, hq⟩
  -- the moved graph and where it lies
  have himm : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) H y) := fun y =>
    (H.mfderivToContinuousLinearEquiv (by simp) y).injective
  set T₁ := T.map H.contMDiff H.injective himm
  have hT₁ : RibbonPicture.ofGraph T₁ = (RibbonPicture.ofGraph T).map H := T.ofGraph_map _ _ _
  have hpts : ∀ z ∈ T₁.image,
      ∃ v ∈ openColumnImage f (16 / 5) (24 / 5), toSphereThree v = z := by
    intro z hz
    rw [← RibbonPicture.points_ofGraph, hT₁, RibbonPicture.points_map,
      RibbonPicture.points_ofGraph] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hmono : ∀ {a b : ℝ}, 16 / 5 ≤ a → b ≤ 24 / 5 →
        openColumnImage f a b ⊆ openColumnImage f (16 / 5) (24 / 5) := fun ha hb =>
      image_mono fun q ⟨q0, q2, q1⟩ => ⟨q0, q2, Ioo_subset_Ioo ha hb q1⟩
    have hupper : ∀ w : E3, ‖w‖ ≤ 4 / columnRadius (37 / 10) → turnChart w ∈ T.image →
        ∃ v ∈ openColumnImage f (16 / 5) (24 / 5), toSphereThree v = H (turnChart w) := by
      intro w hw hm
      have hwP := mem_points_of_shown turnChart_injective hout
        (lt_of_le_of_lt hw (hbb.trans_le h44)) hm
      have hu := C.upper_mem w hw (mem_image_of_mem_points hY₂ hwP)
      refine ⟨_, hmono le_rfl (by norm_num) hu, ?_⟩
      have hne : C.upper.toFun 1 w ≠ 0 := fun e => by
        rw [e] at hu
        obtain ⟨q, -, hq⟩ := hu
        have := (norm_boxShell_windowColumn_mem f q).1
        rw [show boxShell (windowColumn f q) = _ from hq] at this
        norm_num [sphereTurn] at this
      rw [← turnChart_eq hne]
      exact ((hev₂ w (hw.trans_lt hbb)).self_of_nhds).symm
    rcases eq_or_ne y SphereThree.northPole with rfl | hyN
    · rw [← turnChart_zero] at hy ⊢
      exact hupper 0 (by rw [norm_zero]; exact (div_pos four_pos
        (by linarith [(hρ (37 / 10)).1])).le) hy
    obtain ⟨v, rfl⟩ : ∃ v, toSphereThree v = y := ⟨_, toSphereThree_ofSphereThree hyN⟩
    rcases le_or_gt (columnRadius (37 / 10)) ‖v‖ with hfar | hnear
    · have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by linarith [(hρ (37 / 10)).1]) hfar
      have hw0 : sphereTurn v ≠ 0 := norm_pos_iff.1 (norm_sphereTurn v ▸ div_pos four_pos hv0)
      have e : turnChart (sphereTurn v) = toSphereThree v := by
        rw [turnChart_eq hw0, sphereTurn_sphereTurn]
      rw [← e] at hy ⊢
      refine hupper _ ?_ hy
      rw [norm_sphereTurn]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [(hρ (37 / 10)).1]) hfar
    have hvP := mem_points_of_shown toSphereThree_injective hin
      (hnear.trans (by linarith [(hρ (37 / 10)).2])) hy
    have hvY := mem_image_of_mem_points hY₁ hvP
    refine ⟨C.high.toFun 1 v, ?_, ((hev₁ v hnear).self_of_nhds).symm⟩
    rcases le_or_gt ‖v‖ (columnRadius (43 / 10)) with h1 | h1
    · exact hmono (by norm_num) le_rfl (C.high_mem v h1 hvY)
    rw [C.high_rest 1 v h1.le]
    have hs : v ∈ collarShell :=
      ⟨by linarith [(hρ (43 / 10)).1], by linarith [(hρ (37 / 10)).2]⟩
    obtain ⟨j, k, hk, rfl⟩ := h.exists_ray₁ hs hvY
    obtain ⟨q, hq, he⟩ := exists_column_of_ray hfx j hk (by norm_num) ⟨h1.le, hnear.le⟩
    rw [he]
    refine ⟨_, ⟨?_, by simp, ?_⟩, rfl⟩
    · simp [Encircled.lane, abs_mul]
      linarith [abs_lanePlace_lt t.length j]
    · simp
      constructor <;> linarith [hq.1, hq.2]
  -- the graph in space
  let L : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  have hT₁n : T₁.numEnds = 0 := hT
  obtain ⟨S₀, -, -, hS₀⟩ := exists_isReadBy_picture_of_notMem
    (X := ⟨GreatCircle.sphereManifold, T₁, hT₁n, 0⟩) (L := L) (τ := fun i => i.elim0) (ψ := id)
    (σ := fun i => i.elim0) (Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _)
    (fun i => i.elim0) fun hm => by
      obtain ⟨v, -, hv⟩ := hpts _ hm
      exact toSphereThree_ne_northPole v hv
  replace hS₀ : (RibbonPicture.ofGraph S₀.1).map toSphereThree = RibbonPicture.ofGraph T₁ := hS₀
  have htd : ∀ v : E3, Injective (mfderiv (𝓡 3) (𝓡 3) toSphereThree v) := fun v =>
    (bijective_differential (hts v) (by simp)).injective
  have hpull : ∀ (V : Set E3) (Q : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))),
      (∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj) →
      ((RibbonPicture.ofGraph T).map H : RibbonPicture _ _ (𝓡 3) SphereThree).restrict
          (toSphereThree '' V) = (Q.restrict V).map toSphereThree →
        (RibbonPicture.ofGraph S₀.1).restrict V = Q.restrict V := by
    intro V Q hQ hVQ
    refine RibbonPicture.eq_of_map_eq (f := toSphereThree) (V := univ)
      toSphereThree_injective.injOn (fun v _ => htd v) (subset_univ _) (subset_univ _)
      (fun d hd => RibbonPicture.direction_proj S₀.1 d hd.1) (fun d hd => hQ d hd.1) ?_
    rw [← hVQ, ← hT₁, ← hS₀, RibbonPicture.restrict_map, toSphereThree_injective.preimage_image]
  refine ⟨S₀, fun V hV => ?_, fun V hV => ?_, fun z hz => ?_, fun T' hin' hout' D hD S hS => ?_⟩
  · refine hpull V _ (fun d hd => ?_) (restrict_moved hts toSphereThree_injective H.contMDiff
      H.injective h4337 (by linarith [(hρ (37 / 10)).2]) C.high_rest hev₁ hin hd₁
      (fun c hc p => (hc₁ c hc p).trans (by linarith [(hρ (37 / 10)).1])) hV)
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    exact congrArg (C.high.toFun 1) (hd₁ d₀ hd₀)
  · have hVne : ∀ v ∈ V, v ≠ 0 := fun v hv =>
      norm_pos_iff.1 (lt_trans (by linarith [(hρ (43 / 10)).1]) (hV v hv))
    have himg : toSphereThree '' V = turnChart '' (sphereTurn '' V) := by
      rw [image_image]
      refine image_congr fun v hv => ?_
      have hw0 : sphereTurn v ≠ 0 :=
        norm_pos_iff.1 (norm_sphereTurn v ▸ div_pos four_pos (norm_pos_iff.2 (hVne v hv)))
      rw [turnChart_eq hw0, sphereTurn_sphereTurn]
    refine hpull V _ (fun d hd => ?_) ?_
    · obtain ⟨d₀, hd₀, rfl⟩ := hd
      exact congrArg (sphereTurn ∘ C.upper.toFun 1) (hd₂ d₀ hd₀)
    rw [himg, restrict_moved isLocalDiffeomorph_turnChart turnChart_injective H.contMDiff
      H.injective hbb h44 C.upper_rest hev₂ hout hd₂
      (fun c hc p => (hc₂ c hc p).trans (by
        rw [lt_div_iff₀ (by linarith [(hρ (43 / 10)).1])]; linarith [(hρ (43 / 10)).2]))]
    swap
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff, norm_sphereTurn]
      exact div_lt_div_of_pos_left four_pos (by linarith [(hρ (43 / 10)).1]) (hV v hv)
    have hpre : (sphereTurn ∘ C.upper.toFun 1) ⁻¹' V = C.upper.toFun 1 ⁻¹' (sphereTurn '' V) := by
      rw [preimage_comp, image_eq_preimage_of_inverse sphereTurn_sphereTurn sphereTurn_sphereTurn]
    rw [RibbonPicture.restrict_map (sphereTurn ∘ C.upper.toFun 1) P₂ V, hpre,
      RibbonPicture.restrict_map (C.upper.toFun 1) P₂]
    have hA : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) (C.upper.toFun 1) z := fun z =>
      ((C.upper.smooth_at 1).differentiable (by simp) z).mdifferentiableAt
    have hd' : ∀ d ∈ (P₂.restrict (C.upper.toFun 1 ⁻¹' (sphereTurn '' V))).ribbons,
        d.direction.proj = d.framed.proj := fun d hd => hd₂ d hd.1
    have hne : ∀ w ∈ (P₂.restrict (C.upper.toFun 1 ⁻¹' (sphereTurn '' V))).points,
        C.upper.toFun 1 w ≠ 0 := by
      rintro w (⟨d, hd, rfl⟩ | hw)
      · obtain ⟨v, hv, e'⟩ := hd.2
        rw [← e']
        exact norm_pos_iff.1 (norm_sphereTurn v ▸ div_pos four_pos (norm_pos_iff.2 (hVne v hv)))
      · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hw
        intro e
        obtain ⟨q, -, hq⟩ := C.upper_mem _ ((hc₂ c hc.1 p).le.trans (by
            rw [le_div_iff₀ (by linarith [(hρ (37 / 10)).1])]; linarith [(hρ (37 / 10)).2]))
          (mem_image_of_mem_points hY₂ (.inr (mem_iUnion₂.2 ⟨c, hc.1, p, rfl⟩)))
        have := (norm_boxShell_windowColumn_mem f q).1
        rw [show boxShell (windowColumn f q) = _ from hq, e] at this
        norm_num [sphereTurn] at this
    rw [RibbonPicture.map_map_of_eventuallyEq hd' (g := C.upper.toFun 1) (f := turnChart)
        (fun z _ => Eventually.of_forall fun _ => rfl) (fun z _ => hA z)
        fun z _ => (isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp),
      RibbonPicture.map_map_of_eventuallyEq hd' (g := sphereTurn ∘ C.upper.toFun 1)
        (f := toSphereThree) (k := turnChart ∘ C.upper.toFun 1) (fun z hz => ?_)
        (fun z hz => (mdifferentiableAt_sphereTurn (hne z hz)).comp z (hA z))
        fun z _ => (hts _).mdifferentiableAt (by simp)]
    filter_upwards [(hA z).continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (hne z hz))] with u hu
    exact (turnChart_eq hu).symm
  · obtain ⟨v, hv, e'⟩ := hpts (toSphereThree z) (by
      rw [← RibbonPicture.points_ofGraph, ← hS₀, RibbonPicture.points_map,
        RibbonPicture.points_ofGraph]
      exact mem_image_of_mem _ hz)
    exact toSphereThree_injective e' ▸ hv
  · -- the two balls cover the sphere
    have hcov : ∀ y, y ∈ toSphereThree '' ball 0 4 ∪ turnChart '' ball 0 4 := fun y => by
      rcases eq_or_ne y SphereThree.northPole with rfl | hy
      · exact .inr ⟨0, mem_ball_self four_pos, turnChart_zero⟩
      obtain ⟨v, rfl⟩ : ∃ v, toSphereThree v = y := ⟨_, toSphereThree_ofSphereThree hy⟩
      rcases lt_or_ge ‖v‖ 4 with hv | hv
      · exact .inl ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
      have hw : ‖sphereTurn v‖ = 4 / ‖v‖ := norm_sphereTurn v
      refine .inr ⟨sphereTurn v, mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [hw, div_lt_iff₀ (by linarith)]
        linarith
      · rw [turnChart_eq (norm_pos_iff.1 (hw ▸ div_pos four_pos (by linarith))),
          sphereTurn_sphereTurn]
    have key : ∀ {A B : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree},
        (RibbonPicture.ofGraph A).restrict (toSphereThree '' ball 0 4) =
          (RibbonPicture.ofGraph B).restrict (toSphereThree '' ball 0 4) →
        (RibbonPicture.ofGraph A).restrict (turnChart '' ball 0 4) =
          (RibbonPicture.ofGraph B).restrict (turnChart '' ball 0 4) →
        RibbonPicture.ofGraph A = RibbonPicture.ofGraph B := fun {A B} h₁ h₂ => by
      refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
      · rcases hcov d.framed.proj with hm | hm
        · exact ⟨fun hd => ((congrArg RibbonPicture.ribbons h₁).subset ⟨hd, hm⟩).1,
            fun hd => ((congrArg RibbonPicture.ribbons h₁).superset ⟨hd, hm⟩).1⟩
        · exact ⟨fun hd => ((congrArg RibbonPicture.ribbons h₂).subset ⟨hd, hm⟩).1,
            fun hd => ((congrArg RibbonPicture.ribbons h₂).superset ⟨hd, hm⟩).1⟩
      · set p₀ : Icc (0 : ℝ × ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
        rcases hcov (c.1 p₀) with hm | hm
        · exact ⟨fun hc => ((congrArg RibbonPicture.coupons h₁).subset ⟨hc, p₀, hm⟩).1,
            fun hc => ((congrArg RibbonPicture.coupons h₁).superset ⟨hc, p₀, hm⟩).1⟩
        · exact ⟨fun hc => ((congrArg RibbonPicture.coupons h₂).subset ⟨hc, p₀, hm⟩).1,
            fun hc => ((congrArg RibbonPicture.coupons h₂).superset ⟨hc, p₀, hm⟩).1⟩
    rw [key (hin'.trans hin.symm) (hout'.trans hout.symm)] at hS
    have htm : MDifferentiable (𝓡 3) (𝓡 3) toSphereThree :=
      contMDiff_toSphereThree.mdifferentiable (by simp)
    refine SpaceRibbonGraph.value_eq_value_of_isIsotopic
      (SpaceRibbonGraph.isIsotopic_of_map_sphere_eq (D := D.trans H)
        (D' := Diffeomorph.refl (𝓡 3) SphereThree ∞) ?_ (isOrientationPreserving_id _) ?_)
    · exact (hpos₂.comp hpos₁ ((Φ₂ 1).mdifferentiable (by simp))
        ((Φ₁ 1).mdifferentiable (by simp))).comp hD (H.mdifferentiable (by simp))
        (D.mdifferentiable (by simp))
    · show _ = (RibbonPicture.ofGraph S₀.1).map toSphereThree
      rw [hS₀, hT₁, ← hS, RibbonPicture.map_map _ ((D.mdifferentiable (by simp)).comp htm)
          (H.mdifferentiable (by simp))]
      rfl

end ColouredTriple.ColumnPushes

end Canon

end
