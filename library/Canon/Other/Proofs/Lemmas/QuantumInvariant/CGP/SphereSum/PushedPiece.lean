import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ColumnPushes
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStars
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed

/-!
# The pushed piece in a self-sum

When what the piece shows in its balls is pushed into the column, the exterior map carries the
pushed picture onto that of the self-sum off a cube of the column, onto the low push of the first
ball below the middle of the column and onto the push of the second ball, seen through the turn,
above it.

## Main results

* `Canon.ColouredTriple.ColumnPushes.pushed_cases`
* `Canon.ColouredTriple.ColumnPushes.restrict_below`,
  `Canon.ColouredTriple.ColumnPushes.restrict_above`
* `Canon.ColouredTriple.ColumnPushes.restrict_compl`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple.ColumnPushes

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {f : ℝ → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- The picture of the piece after the push. -/
def pushed (C : ColumnPushes Y φ₁ φ₂ f) :
    RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) (𝓡 3)
      Y.manifold.carrier :=
  (RibbonPicture.ofGraph Y.graph).map C.push

/-- The radii of the thresholds lie in the collar. -/
private lemma radii (y : ℝ) : 2 < columnRadius y ∧ columnRadius y < 3 ∧
    1 < 4 / columnRadius y ∧ 4 / columnRadius y < 2 := by
  obtain ⟨h2, h3⟩ := columnRadius_mem y
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

private lemma mem_collar_of_radius {v : E3} {a b : ℝ} (ha : columnRadius a ≤ ‖v‖)
    (hb : ‖v‖ ≤ columnRadius b) : v ∈ collarShell :=
  ⟨by linarith [(radii a).1], by linarith [(radii b).2.1]⟩

/-- The points of an open part of the column have the radii of its heights. -/
private lemma norm_mem_of_openColumnImage {v : E3} {a b : ℝ} (hv : v ∈ openColumnImage f a b) :
    columnRadius b < ‖v‖ ∧ ‖v‖ < columnRadius a := by
  obtain ⟨z, ⟨-, -, hz⟩, rfl⟩ := hv
  rw [comp_apply, norm_boxShell_windowColumn]
  exact ⟨strictAnti_columnRadius hz.2, strictAnti_columnRadius hz.1⟩

variable (C : ColumnPushes Y φ₁ φ₂ f) (h : X.IsSelfSum Y φ₁ φ₂ e t x)
  (hfx : ∀ j, f (Encircled.lane t.length j) = x j)

include h hfx

/-- A point of the pushed piece is in the low part of the column, in the middle one, or is a point
of the piece away from both pushes. -/
theorem pushed_cases {z : Y.manifold.carrier} (hz : z ∈ C.pushed.points) :
    z ∈ φ₁ '' openColumnImage f 2 (14 / 5) ∨
      z ∈ φ₂ '' (sphereTurn '' openColumnImage f (16 / 5) (15 / 4)) ∨
      (z ∈ Y.graph.image ∧ z ∉ φ₁ '' closedBall 0 (columnRadius (203 / 100)) ∧
        z ∉ φ₂ '' closedBall 0 (4 / columnRadius (37 / 10))) := by
  rw [pushed, RibbonPicture.points_map, RibbonPicture.points_ofGraph] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  by_cases h₁ : y ∈ φ₁ '' closedBall 0 (columnRadius (203 / 100))
  · obtain ⟨v, hv, rfl⟩ := h₁
    rw [mem_closedBall_zero_iff] at hv
    refine .inl ⟨_, C.low_mem h hfx hv hy, Eq.symm (C.push_left v ?_).self_of_nhds⟩
    exact mem_closedBall_zero_iff.2 (by linarith [(radii (203 / 100)).2.1])
  by_cases h₂ : y ∈ φ₂ '' closedBall 0 (4 / columnRadius (37 / 10))
  · obtain ⟨w, hw, rfl⟩ := h₂
    rw [mem_closedBall_zero_iff] at hw
    refine .inr (.inl ⟨C.upper.toFun 1 w, ⟨_, C.upper_mem w hw hy, sphereTurn_sphereTurn _⟩,
      Eq.symm (C.push_right w ?_).self_of_nhds⟩)
    exact mem_closedBall_zero_iff.2 (by linarith [(radii (37 / 10)).2.2.2])
  · rw [show C.push y = y from (C.push_rest y h₁ h₂).self_of_nhds]
    exact .inr (.inr ⟨hy, h₁, h₂⟩)

/-- The pushed piece lies off the deleted balls. -/
theorem pushed_notMem {z : Y.manifold.carrier} (hz : z ∈ C.pushed.points) :
    z ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  have hsub : ∀ {φ : E3 → Y.manifold.carrier} {b : ℝ}, 1 ≤ b →
      φ '' closedBall 0 1 ⊆ φ '' closedBall 0 b :=
    fun hb => image_mono (closedBall_subset_closedBall hb)
  rcases C.pushed_cases h hfx hz with ⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨-, h₁, h₂⟩
  · obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage hv
    exact h.collar₁ (mem_collar_of_radius hlo.le hhi.le)
  · obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage hv
    have hm := sphereTurn_mem_collarShell (mem_collar_of_radius hlo.le hhi.le)
    rintro (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
    · exact disjoint_left.1 h.disjoint ⟨w, closedBall_subset_closedBall (by norm_num) hw, rfl⟩
        (e' ▸ image_collarShell_subset φ₂ ⟨_, hm, rfl⟩)
    · exact absurd (mem_closedBall_zero_iff.1 (h.chart₂.injective e' ▸ hw)) hm.1.not_ge
  · rintro (hm | hm)
    · exact h₁ (hsub (by linarith [(radii (203 / 100)).1]) hm)
    · exact h₂ (hsub (radii (37 / 10)).2.2.1.le hm)

omit h hfx in
/-- A picture that is seen in a ball seen after a push as the picture pushed in space. -/
private lemma restrict_ball {φ : E3 → Y.manifold.carrier} (hφ : Y.IsBallChart φ)
    {A : AmbientIsotopy} {a : ℝ} (ha : a ≤ 4) (hA : ∀ s v, a ≤ ‖v‖ → A.toFun s v = v)
    (hev : ∀ v ∈ closedBall (0 : E3) 4, C.push ∘ φ =ᶠ[𝓝 v] φ ∘ A.toFun 1)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hY : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ)
    (hd : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1) :
    C.pushed.restrict (φ '' closedBall 0 4) =
      ((P.map (A.toFun 1) : SpacePicture _ _).map φ) := by
  have hP : ∀ v ∈ P.points, v ∈ closedBall (0 : E3) 4 := by
    rintro v (⟨d, hd', rfl⟩ | hv)
    · exact hφ.injective.mem_set_image.1
        ((congrArg RibbonPicture.ribbons hY).superset ⟨d, hd', rfl⟩).2
    · obtain ⟨c, hc', p, rfl⟩ := mem_iUnion₂.1 hv
      exact mem_closedBall_zero_iff.2 (by linarith [hc c hc' p])
  have hpre : C.push ⁻¹' (φ '' closedBall 0 4) = φ '' closedBall 0 4 := by
    ext y
    constructor
    · rintro ⟨v, hv, e'⟩
      refine ⟨A.invFun 1 v, ?_, C.push.injective ?_⟩
      · rw [mem_closedBall_zero_iff] at hv ⊢
        rwa [← AmbientIsotopy.norm_le_iff ha hA, A.right_inv]
      · have hm : A.invFun 1 v ∈ closedBall (0 : E3) 4 := by
          rw [mem_closedBall_zero_iff] at hv ⊢
          rwa [← AmbientIsotopy.norm_le_iff ha hA, A.right_inv]
        exact ((hev _ hm).self_of_nhds).trans ((congrArg φ (A.right_inv 1 v)).trans e')
    · rintro ⟨v, hv, rfl⟩
      refine ⟨A.toFun 1 v, ?_, ((hev v hv).self_of_nhds).symm⟩
      rw [mem_closedBall_zero_iff] at hv ⊢
      exact (AmbientIsotopy.norm_le_iff ha hA v).2 hv
  rw [pushed, RibbonPicture.restrict_map, hpre, hY,
    RibbonPicture.map_map_of_eventuallyEq hd (fun z hz => hev z (hP z hz))
      (fun z _ => (hφ.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      fun z _ => C.push.contMDiff.mdifferentiableAt (by simp),
    RibbonPicture.map_map_of_eventuallyEq hd (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z _ => ((A.smooth_at 1).contMDiff.mdifferentiable (by simp)) z)
      fun z _ => (hφ.isLocalDiffeomorph _).mdifferentiableAt (by simp)]

variable (hY₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P₁.map φ₁)
  (hY₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) = P₂.map φ₂)
  (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
  (hd₂ : ∀ q ∈ P₂.ribbons, q.direction.proj = q.framed.proj)
  (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1) (hc₂ : ∀ c ∈ P₂.coupons, ∀ p, ‖c.1 p‖ < 1)

omit h hfx in
/-- The points of the moved pictures of the balls are points of the pushed piece. -/
private lemma mem_pushed {φ : E3 → Y.manifold.carrier} {Q : SpacePicture _ _}
    (hQ : C.pushed.restrict (φ '' closedBall 0 4) = Q.map φ) {v : E3} (hv : v ∈ Q.points) :
    φ v ∈ C.pushed.points := by
  refine RibbonPicture.points_restrict_subset _ (φ '' closedBall 0 4) ?_
  rw [hQ, RibbonPicture.points_map]
  exact mem_image_of_mem φ hv

include hY₁ hd₁ hc₁ in
/-- Below the middle of the column the self-sum with the pushed piece shows the low push of the
first ball. -/
theorem restrict_below {V : Set E3}
    (hV : ∀ v ∈ V, columnRadius 3 ≤ ‖v‖ ∧ ‖v‖ ≤ columnRadius 1) :
    ((C.pushed.map e : RibbonPicture _ _ (𝓡 3) X.manifold.carrier)).restrict (e '' (φ₁ '' V)) =
      ((P₁.map (C.low.toFun 1) : SpacePicture _ _).restrict V).map (e ∘ φ₁) := by
  have hball := C.restrict_ball h.chart₁ (by linarith [(radii (203 / 100)).2.1]) C.low_rest
    C.push_left hY₁ hd₁ hc₁
  have hVs : ∀ v ∈ V, v ∈ collarShell := fun v hv => mem_collar_of_radius (hV v hv).1 (hV v hv).2
  rw [RibbonPicture.restrict_map, C.pushed.restrict_eq_restrict_of_subset
    (subset_preimage_image e (φ₁ '' V))]
  swap
  · rintro z ⟨hz, _, ⟨v, hv, rfl⟩, he⟩
    rcases h.eq_iff z (C.pushed_notMem h hfx hz) _ (h.collar₁ (hVs v hv)) he.symm with
      rfl | ⟨u, hu, ⟨-, e₂⟩ | ⟨e₁, rfl⟩⟩
    · exact mem_image_of_mem φ₁ hv
    · exact (disjoint_left.1 h.disjoint (image_collarShell_subset φ₁ ⟨v, hVs v hv, rfl⟩)
        (e₂ ▸ image_collarShell_subset φ₂ ⟨_, sphereTurn_mem_collarShell hu, rfl⟩)).elim
    obtain rfl := h.chart₁.injective e₁
    exfalso
    rcases C.pushed_cases h hfx hz with ⟨w, hw, e'⟩ | ⟨_, ⟨w, hw, rfl⟩, e'⟩ | ⟨-, -, h₂⟩
    · obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage hw
      exact disjoint_left.1 h.disjoint
        (image_collarShell_subset φ₁ ⟨w, mem_collar_of_radius hlo.le hhi.le, rfl⟩)
        (e' ▸ image_collarShell_subset φ₂ ⟨_, sphereTurn_mem_collarShell (hVs v hv), rfl⟩)
    · have e'' := congrArg sphereTurn (h.chart₂.injective e')
      rw [sphereTurn_sphereTurn, sphereTurn_sphereTurn] at e''
      subst e''
      linarith [(norm_mem_of_openColumnImage hw).2, (hV w hv).1,
        strictAnti_columnRadius (show (3 : ℝ) < 16 / 5 by norm_num)]
    · refine h₂ (mem_image_of_mem φ₂ (mem_closedBall_zero_iff.2 ?_))
      rw [norm_sphereTurn]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [(radii (37 / 10)).1])
        ((strictAnti_columnRadius (show (3 : ℝ) < 37 / 10 by norm_num)).le.trans (hV v hv).1)
  rw [RibbonPicture.restrict_image_of_subset h.chart₁.injective hball
    fun v hv => mem_closedBall_zero_iff.2 (by linarith [(hVs v hv).2])]
  refine RibbonPicture.map_map_of_eventuallyEq
    (fun d hd => ?_) (fun z _ => Eventually.of_forall fun _ => rfl)
    (fun z _ => (h.chart₁.isLocalDiffeomorph z).mdifferentiableAt (by simp))
    fun z hz => (h.exterior.isLocalDiffeomorphAt _ (C.pushed_notMem h hfx
      (C.mem_pushed hball (RibbonPicture.points_restrict_subset _ _ hz)))).mdifferentiableAt
        (by simp)
  obtain ⟨d₀, hd₀, rfl⟩ := hd.1
  exact congrArg (C.low.toFun 1) (hd₁ d₀ hd₀)

include hY₂ hd₂ hc₂ in
/-- Above the middle of the column the self-sum with the pushed piece shows the push of the
second ball seen through the turn. -/
theorem restrict_above {V : Set E3}
    (hV : ∀ v ∈ V, columnRadius 5 ≤ ‖v‖ ∧ ‖v‖ ≤ columnRadius 3) :
    ((C.pushed.map e : RibbonPicture _ _ (𝓡 3) X.manifold.carrier)).restrict (e '' (φ₁ '' V)) =
      ((P₂.map (sphereTurn ∘ C.upper.toFun 1) : SpacePicture _ _).restrict V).map (e ∘ φ₁) := by
  have hball := C.restrict_ball h.chart₂ (by linarith [(radii (37 / 10)).2.2.2]) C.upper_rest
    C.push_right hY₂ hd₂ hc₂
  have hVs : ∀ v ∈ V, v ∈ collarShell := fun v hv => mem_collar_of_radius (hV v hv).1 (hV v hv).2
  have hA : MDifferentiable (𝓡 3) (𝓡 3) (C.upper.toFun 1) :=
    (C.upper.smooth_at 1).contMDiff.mdifferentiable (by simp)
  have hsub : φ₂ '' (sphereTurn '' V) ⊆ e ⁻¹' (e '' (φ₁ '' V)) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨φ₁ v, mem_image_of_mem φ₁ hv, h.turn v (hVs v hv)⟩
  rw [RibbonPicture.restrict_map, C.pushed.restrict_eq_restrict_of_subset hsub]
  swap
  · rintro z ⟨hz, _, ⟨v, hv, rfl⟩, he⟩
    rcases h.eq_iff z (C.pushed_notMem h hfx hz) _ (h.collar₁ (hVs v hv)) he.symm with
      rfl | ⟨u, hu, ⟨-, e₂⟩ | ⟨e₁, rfl⟩⟩
    · exfalso
      rcases C.pushed_cases h hfx hz with ⟨w, hw, e'⟩ | ⟨_, ⟨w, hw, rfl⟩, e'⟩ | ⟨-, h₁, -⟩
      · obtain rfl := h.chart₁.injective e'
        linarith [(norm_mem_of_openColumnImage hw).1, (hV w hv).2,
          strictAnti_columnRadius (show (14 / 5 : ℝ) < 3 by norm_num)]
      · obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage hw
        exact disjoint_left.1 h.disjoint
          (image_collarShell_subset φ₁ ⟨v, hVs v hv, rfl⟩) (e' ▸ image_collarShell_subset φ₂
            ⟨_, sphereTurn_mem_collarShell (mem_collar_of_radius hlo.le hhi.le), rfl⟩)
      · exact h₁ (mem_image_of_mem φ₁ (mem_closedBall_zero_iff.2 ((hV v hv).2.trans
          (strictAnti_columnRadius (show (203 / 100 : ℝ) < 3 by norm_num)).le)))
    · exact (disjoint_left.1 h.disjoint (image_collarShell_subset φ₁ ⟨v, hVs v hv, rfl⟩)
        (e₂ ▸ image_collarShell_subset φ₂ ⟨_, sphereTurn_mem_collarShell hu, rfl⟩)).elim
    · obtain rfl := h.chart₁.injective e₁
      exact mem_image_of_mem φ₂ (mem_image_of_mem sphereTurn hv)
  rw [RibbonPicture.restrict_image_of_subset h.chart₂.injective hball]
  swap
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell (hVs v hv)).2.le
  have hpre : (sphereTurn ∘ C.upper.toFun 1) ⁻¹' V = C.upper.toFun 1 ⁻¹' (sphereTurn '' V) := by
    rw [preimage_comp, image_eq_preimage_of_inverse sphereTurn_sphereTurn sphereTurn_sphereTurn]
  rw [RibbonPicture.restrict_map (sphereTurn ∘ C.upper.toFun 1) P₂ V, hpre,
    RibbonPicture.restrict_map (C.upper.toFun 1) P₂]
  set W := P₂.restrict (C.upper.toFun 1 ⁻¹' (sphereTurn '' V))
  have hd' : ∀ d ∈ W.ribbons, d.direction.proj = d.framed.proj := fun d hd => hd₂ d hd.1
  -- the pushed points that show there are in the collar
  have hcol : ∀ w ∈ W.points, C.upper.toFun 1 w ∈ collarShell := by
    rintro w (⟨d, hd, rfl⟩ | hw)
    · obtain ⟨v, hv, e'⟩ := hd.2
      rw [← e']
      exact sphereTurn_mem_collarShell (hVs v hv)
    · obtain ⟨c, ⟨hc, -⟩, p, rfl⟩ := mem_iUnion₂.1 hw
      have hm : φ₂ (c.1 p) ∈ Y.graph.image := by
        rw [← RibbonPicture.points_ofGraph]
        refine RibbonPicture.points_restrict_subset _ (φ₂ '' closedBall 0 4) ?_
        rw [hY₂, RibbonPicture.points_map]
        exact mem_image_of_mem φ₂ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))
      obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage (C.upper_mem _
        ((hc₂ c hc p).le.trans (radii (37 / 10)).2.2.1.le) hm)
      rw [← sphereTurn_sphereTurn (C.upper.toFun 1 (c.1 p))]
      exact sphereTurn_mem_collarShell (mem_collar_of_radius hlo.le hhi.le)
  have hed : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ φ₁) v := fun v hv =>
    ((h.exterior.isLocalDiffeomorphAt _ (h.collar₁ hv)).mdifferentiableAt (by simp)).comp v
      ((h.chart₁.isLocalDiffeomorph v).mdifferentiableAt (by simp))
  have hne : ∀ {v : E3}, v ∈ collarShell → v ≠ 0 :=
    fun hv => norm_pos_iff.1 (zero_lt_one.trans hv.1)
  have hopen : IsOpen collarShell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [RibbonPicture.map_map_of_eventuallyEq hd' (g := C.upper.toFun 1) (f := φ₂)
      (fun z _ => Eventually.of_forall fun _ => rfl) (fun z _ => hA z)
      fun z _ => (h.chart₂.isLocalDiffeomorph _).mdifferentiableAt (by simp),
    RibbonPicture.map_map_of_eventuallyEq hd'
      (k := (e ∘ φ₁) ∘ sphereTurn ∘ C.upper.toFun 1)
      (fun z hz => ?_) (fun z _ => ((h.chart₂.isLocalDiffeomorph _).mdifferentiableAt
        (by simp)).comp z (hA z)) (fun z hz => ?_),
    RibbonPicture.map_map_of_eventuallyEq hd' (g := sphereTurn ∘ C.upper.toFun 1) (f := e ∘ φ₁)
      (fun z _ => Eventually.of_forall fun _ => rfl)
      (fun z hz => (mdifferentiableAt_sphereTurn (hne (hcol z hz))).comp z (hA z))
      fun z hz => hed _ (sphereTurn_mem_collarShell (hcol z hz))]
  · filter_upwards [(hA z).continuousAt.preimage_mem_nhds (hopen.mem_nhds (hcol z hz))] with u hu
    show e (φ₂ _) = e (φ₁ (sphereTurn _))
    rw [h.turn _ (sphereTurn_mem_collarShell hu), sphereTurn_sphereTurn]
  · refine (h.exterior.isLocalDiffeomorphAt _ ?_).mdifferentiableAt (by simp)
    refine C.pushed_notMem h hfx (C.mem_pushed hball ?_)
    rw [RibbonPicture.points_map]
    exact mem_image_of_mem _ (RibbonPicture.points_restrict_subset _ _ hz)

/-- The exterior map carries the pushed piece onto the self-sum off the cube of the column. -/
theorem restrict_compl :
    ((C.pushed.map e : RibbonPicture _ _ (𝓡 3) X.manifold.carrier)).restrict
        (e '' (φ₁ '' ((boxShell ∘ windowColumn f) '' columnBox 2 4)))ᶜ =
      (RibbonPicture.ofGraph X.graph).restrict
        (e '' (φ₁ '' ((boxShell ∘ windowColumn f) '' columnBox 2 4)))ᶜ := by
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set K := e '' (φ₁ '' ((boxShell ∘ windowColumn f) '' columnBox 2 4))
  have hcube : ∀ {a b : ℝ}, 2 ≤ a → b ≤ 4 → ∀ {v}, v ∈ openColumnImage f a b → e (φ₁ v) ∈ K := by
    rintro a b ha hb _ ⟨z, ⟨z0, z2, z1⟩, rfl⟩
    exact mem_image_of_mem e (mem_image_of_mem φ₁
      ⟨z, ⟨z0.le, z2.le, by linarith [z1.1], by linarith [z1.2]⟩, rfl⟩)
  have hrow : ∀ (j : Fin t.length) (k : ℝ), 0 < k →
      ‖k • (!₂[x j, -1, 0] : E3)‖ ∈ Icc (columnRadius (37 / 10)) (columnRadius (203 / 100)) →
      e (φ₁ (k • (!₂[x j, -1, 0] : E3))) ∈ K := fun j k hk hn => by
    obtain ⟨y, hy, he⟩ := exists_column_of_ray hfx j hk (by norm_num) hn
    rw [he]
    refine mem_image_of_mem e (mem_image_of_mem φ₁ ⟨_, ⟨?_, by simp, ?_⟩, rfl⟩)
    · simp [Encircled.lane, abs_mul]
      linarith [abs_lanePlace_lt t.length j]
    · simp
      constructor <;> linarith [hy.1, hy.2]
  -- away from both pushes nothing moves
  have hout : ∀ {z : Y.manifold.carrier}, z ∈ C.pushed.points → e z ∉ K → C.push =ᶠ[𝓝 z] id := by
    intro z hz hK
    rcases C.pushed_cases h hfx hz with ⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨-, h₁, h₂⟩
    · exact (hK (hcube le_rfl (by norm_num) hv)).elim
    · obtain ⟨hlo, hhi⟩ := norm_mem_of_openColumnImage hv
      rw [← h.turn v (mem_collar_of_radius hlo.le hhi.le)] at hK
      exact (hK (hcube (by norm_num) (by norm_num) hv)).elim
    · exact C.push_rest z h₁ h₂
  have hid : ∀ {y : Y.manifold.carrier}, C.push =ᶠ[𝓝 y] id →
      ∀ v : TangentBundle (𝓡 3) Y.manifold.carrier, v.proj = y →
        tangentMap (𝓡 3) (𝓡 3) C.push v = v := by
    rintro _ hy v rfl
    refine Bundle.TotalSpace.ext hy.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) C.push v.proj v.2 = v.2
    rw [hy.mfderiv_eq, mfderiv_id]
    rfl
  have hback : ∀ {y : Y.manifold.carrier}, y ∈ Y.graph.image → e (C.push y) ∉ K →
      C.push y = y ∧ C.push =ᶠ[𝓝 y] id := fun {y} hy hK => by
    have hz : C.push y ∈ C.pushed.points := by
      rw [pushed, RibbonPicture.points_map, RibbonPicture.points_ofGraph]
      exact mem_image_of_mem _ hy
    have h0 := hout hz hK
    have hyy : C.push y = y := C.push.injective h0.self_of_nhds
    exact ⟨hyy, hyy ▸ h0⟩
  have hribY : ∀ {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) Y.manifold.carrier},
      d ∈ (RibbonPicture.ofGraph Y.graph).ribbons →
      d.framed.proj ∈ Y.graph.image ∧ d.direction.proj = d.framed.proj := fun {d} hd => by
    refine ⟨?_, RibbonPicture.direction_proj Y.graph d hd⟩
    rw [← RibbonPicture.points_ofGraph]
    exact .inl ⟨d, hd, rfl⟩
  have hfixed : ∀ {y : Y.manifold.carrier}, y ∈ Y.graph.image → y ∉ B → e y ∉ K →
      C.push =ᶠ[𝓝 y] id ∨
        ∃ v ∈ collarShell, (y = φ₁ v ∧ C.push =ᶠ[𝓝 (φ₂ (sphereTurn v))] id) ∨
          (y = φ₂ (sphereTurn v) ∧ C.push =ᶠ[𝓝 (φ₁ v)] id) := by
    intro y hy hB hK
    by_cases h₁ : y ∈ φ₁ '' closedBall 0 (columnRadius (203 / 100))
    · obtain ⟨v, hv, rfl⟩ := h₁
      rw [mem_closedBall_zero_iff] at hv
      have h1 : 1 < ‖v‖ := not_le.1 fun h1 =>
        hB (.inl (mem_image_of_mem φ₁ (mem_closedBall_zero_iff.2 h1)))
      have hvs : v ∈ collarShell := ⟨h1, by linarith [(radii (203 / 100)).2.1]⟩
      obtain ⟨j, k, hk, rfl⟩ := h.exists_ray₁ hvs hy
      have hlow : ‖k • (!₂[x j, -1, 0] : E3)‖ < columnRadius (37 / 10) :=
        not_le.1 fun hle => hK (hrow j k hk ⟨hle, hv⟩)
      refine .inr ⟨_, hvs, .inl ⟨rfl, C.push_rest _ (fun hm => ?_) ?_⟩⟩
      · obtain ⟨w, hw, e'⟩ := hm
        exact disjoint_left.1 h.disjoint
          ⟨w, closedBall_subset_closedBall (by linarith [(radii (203 / 100)).2.1]) hw, rfl⟩
          (e' ▸ image_collarShell_subset φ₂ ⟨_, sphereTurn_mem_collarShell hvs, rfl⟩)
      · rw [h.chart₂.injective.mem_set_image, mem_closedBall_zero_iff, norm_sphereTurn, not_le]
        exact div_lt_div_of_pos_left four_pos (by linarith) hlow
    by_cases h₂ : y ∈ φ₂ '' closedBall 0 (4 / columnRadius (37 / 10))
    · obtain ⟨w, hw, rfl⟩ := h₂
      rw [mem_closedBall_zero_iff] at hw
      have h1 : 1 < ‖w‖ := not_le.1 fun h1 =>
        hB (.inr (mem_image_of_mem φ₂ (mem_closedBall_zero_iff.2 h1)))
      have hws : w ∈ collarShell := ⟨h1, by linarith [(radii (37 / 10)).2.2.2]⟩
      have hvs := sphereTurn_mem_collarShell hws
      have hlo : columnRadius (37 / 10) ≤ ‖sphereTurn w‖ := by
        rw [norm_sphereTurn, le_div_iff₀ (by linarith)]
        have := (le_div_iff₀ (by linarith [(radii (37 / 10)).1])).1 hw
        linarith
      refine .inr ⟨sphereTurn w, hvs, .inr ⟨by rw [sphereTurn_sphereTurn],
        C.push_rest _ (fun hm => ?_) fun hm => ?_⟩⟩
      · rw [h.chart₁.injective.mem_set_image, mem_closedBall_zero_iff] at hm
        have hX : φ₁ (sphereTurn w) ∈ Y.graph.image := by
          rw [← h.exterior.mem_image_iff (h.collar₁ hvs), h.turn _ hvs, sphereTurn_sphereTurn,
            h.exterior.mem_image_iff hB]
          exact hy
        obtain ⟨j, k, hk, he⟩ := h.exists_ray₁ hvs hX
        refine hK ?_
        rw [← sphereTurn_sphereTurn w, ← h.turn _ hvs, he]
        exact hrow j k hk (he ▸ ⟨hlo, hm⟩)
      · obtain ⟨u, hu, e'⟩ := hm
        exact disjoint_left.1 h.disjoint (image_collarShell_subset φ₁ ⟨_, hvs, rfl⟩)
          (e' ▸ ⟨u, closedBall_subset_closedBall (by linarith [(radii (37 / 10)).2.2.2]) hu, rfl⟩)
    exact .inl (C.push_rest y h₁ h₂)
  have hX : ∀ {y : Y.manifold.carrier}, e y ∈ e '' Bᶜ := fun {y} => by
    rw [h.surjective]; trivial
  have hcoupon : ∀ k (p : Icc (0 : ℝ × ℝ) 1), Y.graph.coupon k p ∉ B →
      ∀ q : Icc (0 : ℝ × ℝ) 1, Y.graph.coupon k q ∉ B ∧
        C.push (Y.graph.coupon k q) = Y.graph.coupon k q := fun k p hB q => by
    have hq : Y.graph.coupon k q ∉ B := fun hm => hB <| hm.imp
      (h.chart₁.coupon_mem h.row.disjoint_coupon q.2 p.2)
      (h.chart₂.coupon_mem h.disjoint_coupon₂ q.2 p.2)
    refine ⟨hq, (C.push_rest _ ?_ ?_).self_of_nhds⟩
    · rintro ⟨v, hv, e'⟩
      rw [mem_closedBall_zero_iff] at hv
      exact disjoint_left.1 (h.row.disjoint_coupon k) ⟨q, q.2, rfl⟩ ⟨v, ⟨not_le.1 fun h1 =>
        hq (.inl ⟨v, mem_closedBall_zero_iff.2 h1, e'⟩),
        by linarith [(radii (203 / 100)).2.1]⟩, e'⟩
    · rintro ⟨v, hv, e'⟩
      rw [mem_closedBall_zero_iff] at hv
      exact disjoint_left.1 (h.disjoint_coupon₂ k) ⟨q, q.2, rfl⟩ ⟨v, ⟨not_le.1 fun h1 =>
        hq (.inr ⟨v, mem_closedBall_zero_iff.2 h1, e'⟩),
        by linarith [(radii (37 / 10)).2.2.2]⟩, e'⟩
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) (Set.ext fun c => ⟨?_, fun hc => ?_⟩)
  · rintro ⟨⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩, hK⟩
    obtain ⟨hy, hdir⟩ := hribY hd₀
    obtain ⟨hyy, hev⟩ := hback hy hK
    have hB : d₀.framed.proj ∉ B := by
      rw [← hyy]
      refine C.pushed_notMem h hfx (.inl ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩)
    refine ⟨((congrArg RibbonPicture.ribbons h.exterior.picture).subset
      ⟨d₀, ⟨hd₀, hB⟩, ?_⟩).1, hK⟩
    dsimp only [RibbonPoint.framed, RibbonPoint.direction] at hdir ⊢
    rw [hid hev _ rfl, hid hev _ hdir]
  · obtain ⟨d₀, ⟨hd₀, hB⟩, rfl⟩ := (congrArg RibbonPicture.ribbons h.exterior.picture).superset
      (show d ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).ribbons from
        ⟨hd.1, by rw [h.surjective]; trivial⟩)
    have key : ∀ {d₁ : RibbonPoint (UnrolledWeightModule r) (𝓡 3) Y.manifold.carrier},
        d₁ ∈ (RibbonPicture.ofGraph Y.graph).ribbons → C.push =ᶠ[𝓝 d₁.framed.proj] id →
        (tangentMap (𝓡 3) (𝓡 3) e d₁.framed, tangentMap (𝓡 3) (𝓡 3) e d₁.direction, d₁.colour) =
          (tangentMap (𝓡 3) (𝓡 3) e d₀.framed, tangentMap (𝓡 3) (𝓡 3) e d₀.direction,
            d₀.colour) →
        (tangentMap (𝓡 3) (𝓡 3) e d₀.framed, tangentMap (𝓡 3) (𝓡 3) e d₀.direction,
            d₀.colour) ∈ ((C.pushed.map e : RibbonPicture _ _ (𝓡 3)
              X.manifold.carrier).restrict Kᶜ).ribbons := fun {d₁} hd₁ hev he => by
      refine ⟨⟨d₁, ⟨d₁, hd₁, ?_⟩, he⟩, hd.2⟩
      have hdir := (hribY hd₁).2
      dsimp only [RibbonPoint.framed, RibbonPoint.direction] at hdir ⊢
      rw [hid hev _ rfl, hid hev _ hdir]
    rcases hfixed (hribY hd₀).1 hB hd.2 with hev | ⟨v, hv, ⟨e₁, hev⟩ | ⟨e₁, hev⟩⟩
    · exact key hd₀ hev rfl
    · -- the same piece in the other collar
      obtain ⟨d₁, ⟨hd₁, hp⟩, he⟩ := (congrArg RibbonPicture.ribbons (h.restrict_collars
        (A := {φ₂ (sphereTurn v)}) (singleton_subset_iff.2
          (.inr ⟨_, sphereTurn_mem_collarShell hv, rfl⟩)))).subset
        ⟨hd.1, _, rfl, (h.turn v hv).symm.trans (congrArg e e₁).symm⟩
      exact key hd₁ (by rwa [show d₁.framed.proj = φ₂ (sphereTurn v) from hp]) he
    · obtain ⟨d₁, ⟨hd₁, hp⟩, he⟩ := (congrArg RibbonPicture.ribbons (h.restrict_collars
        (A := {φ₁ v}) (singleton_subset_iff.2 (.inl ⟨v, hv, rfl⟩)))).subset
        ⟨hd.1, _, rfl, (h.turn v hv).trans (congrArg e e₁).symm⟩
      exact key hd₁ (by rwa [show d₁.framed.proj = φ₁ v from hp]) he
  · rintro ⟨⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩, p, hp⟩
    obtain ⟨k, rfl⟩ := hc₀
    have hy : ∀ q : Icc (0 : ℝ × ℝ) 1, Y.graph.coupon k q.1 ∈ Y.graph.image := fun q =>
      Y.graph.coupon_mem_image k q.2
    obtain ⟨hyy, -⟩ := hback (hy p) hp
    have hB : Y.graph.coupon k p ∉ B := by
      rw [← hyy]
      refine C.pushed_notMem h hfx ?_
      rw [pushed, RibbonPicture.points_map, RibbonPicture.points_ofGraph]
      exact mem_image_of_mem _ (hy p)
    have hall := hcoupon k p hB
    refine ⟨((congrArg RibbonPicture.coupons h.exterior.picture).subset
      ⟨_, ⟨⟨k, rfl⟩, p, hB⟩, ?_⟩).1, p, hp⟩
    exact Prod.ext (funext fun q => congrArg e (hall q).2.symm) rfl
  · obtain ⟨c₀, ⟨⟨k, rfl⟩, q, hq⟩, hce⟩ :=
      (congrArg RibbonPicture.coupons h.exterior.picture).superset
        (show c ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons from
          ⟨hc.1, hc.2.imp fun _ _ => by rw [h.surjective]; trivial⟩)
    have hrest := fun p => (hcoupon k q hq p).2
    refine ⟨⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, ?_⟩, hc.2⟩
    rw [← hce]
    exact Prod.ext (funext fun p => congrArg e (hrest p)) rfl

end Canon.ColouredTriple.ColumnPushes

end
