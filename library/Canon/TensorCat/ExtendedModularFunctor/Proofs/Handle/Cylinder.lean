/-
The cylinder over a smooth model as a parameter space of a handle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Place
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Shrink
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Exists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.OrientationSigns

/-!
# The cylinder over a model and the region of a handle

The planes that continue the discs of a smooth model give the feet of a handle at two circles.
Pushing a slice `X × {s}` to the height `-1 + s (1 + top)`, after shrinking the two glued discs
into the feet, is a bijection of the cylinder onto the region over the surface of which the space
of the handle is a quotient.

## Main definitions

* `BordismPresentation.ModularFunctor.DiscPlanes`: planes continuing the discs of a model.
* `DiscPlanes.site`, `DiscPlanes.moved`, `DiscPlanes.cylinder`, `DiscPlanes.toAmbient`.

## Main results

* `DiscPlanes.toAmbient_eq_iff`, `DiscPlanes.image_toAmbient`,
  `DiscPlanes.level_toAmbient_eq_zero_iff`.
-/

open scoped Manifold ContDiff ComplexConjugate unitInterval
open Set Function Filter Metric Topology BordismB BordismB.ParametrizedSurface
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface} {X : SmoothModel S}

/-- The reflection of the plane in complex coordinates. -/
theorem flip_planeEquiv (z : ℂ) : flip (planeEquiv z) = planeEquiv (seamReflection z) :=
  congrArg (fun w => Complex.orthonormalBasisOneI.repr (-conj w))
    (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)

/-- The coordinates keep the norm. -/
theorem norm_planeEquiv (z : ℂ) : ‖planeEquiv z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

/-- Planes in a smooth model which continue its discs and have disjoint images. -/
structure DiscPlanes (X : SmoothModel S) where
  /-- The planes. -/
  plane : S.index → ℂ → X.surface.carrier
  /-- They are open embeddings. -/
  isOpenEmbedding_plane : ∀ i, IsOpenEmbedding (plane i)
  /-- They continue the discs. -/
  plane_eq : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, plane i z = X.disc i z
  /-- Their images are disjoint. -/
  disjoint_plane : Pairwise fun i j => Disjoint (range (plane i)) (range (plane j))

/-- Every model has such planes. -/
theorem nonempty_discPlanes (X : SmoothModel S) : Nonempty (DiscPlanes X) := by
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  refine ⟨⟨fun i => X.homeo ∘ D i, fun i => X.homeo.isOpenEmbedding.comp (hD i),
    fun i z hz => congrArg X.homeo (hDe i hz), fun i j hij => ?_⟩⟩
  show Disjoint (range (X.homeo ∘ D i)) (range (X.homeo ∘ D j))
  rw [range_comp, range_comp]
  exact disjoint_image_of_injective X.homeo.injective (hDd hij)

namespace DiscPlanes

variable (P : DiscPlanes X) {a b : S.index}

/-- Two equal points of planes are one point of one plane. -/
theorem plane_eq_plane_iff {i j : S.index} {z w : ℂ} :
    P.plane i z = P.plane j w ↔ i = j ∧ z = w := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain rfl : i = j := by
    by_contra hij
    exact (P.disjoint_plane hij).ne_of_mem (mem_range_self z) (mem_range_self w) h
  exact ⟨rfl, (P.isOpenEmbedding_plane i).injective h⟩

/-- Near the centre a plane is smooth. -/
theorem smooth_plane (i : S.index) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (P.plane i) z :=
  IsLocalDiffeomorphAt.congr_of_eventuallyEq (X.smooth i z hz)
    (eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw =>
      P.plane_eq i _ (ball_subset_closedBall (ball_subset_ball (by norm_num) hw)))

/-- Over the disc a plane preserves orientation. -/
theorem preservesOrientationAt_plane (i : S.index) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Surface.PreservesOrientationAt X.surface.orientation (P.plane i) z := by
  refine ((S.preserves_disc i z hz).comp_homeomorph
    ((S.continuousOn_disc i).continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)) X.preserves).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (P.plane_eq i w (ball_subset_closedBall hw)).symm

variable (hab : a ≠ b)

/-- The feet at the circles `a` and `b`. -/
def site : HandleSite where
  surface := X.surface
  disc c := P.plane (if c then b else a) ∘ planeEquiv.symm
  isOpenEmbedding_disc _ :=
    (P.isOpenEmbedding_plane _).comp planeEquiv.symm.toHomeomorph.isOpenEmbedding
  disjoint_range := (P.disjoint_plane hab).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)
  smooth c v hv := by
    have hz : planeEquiv.symm v ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, ← norm_planeEquiv, planeEquiv.apply_symm_apply]
      simpa using hv
    exact IsLocalDiffeomorphAt.comp (𝓡 2) X.surface.carrier
      (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph v) (P.smooth_plane _ hz)
  preserves c v hv := by
    set i := if c then b else a
    have hz : planeEquiv.symm v ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, ← norm_planeEquiv, planeEquiv.apply_symm_apply]
      simpa using hv
    have h := preservesAt_of_preservesOrientationAt (z := planeEquiv.symm v)
      (f := P.plane i ∘ planeEquiv.symm) (o := X.surface.orientation)
      ((P.isOpenEmbedding_plane i).continuous.comp planeEquiv.symm.continuous) (by
        rw [planeEquiv.apply_symm_apply]
        exact IsLocalDiffeomorphAt.comp (𝓡 2) X.surface.carrier
          (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph v) (P.smooth_plane _ hz))
      ((P.preservesOrientationAt_plane i (ball_subset_ball (by norm_num) hz)).congr
        (Eventually.of_forall fun w => congrArg (P.plane i) (planeEquiv.symm_apply_apply w).symm))
    rwa [planeEquiv.apply_symm_apply] at h

/-- The first foot in complex coordinates. -/
theorem site_disc_false (z : ℂ) : (P.site hab).disc false (planeEquiv z) = P.plane a z :=
  congrArg (P.plane a) (planeEquiv.symm_apply_apply z)

/-- The second foot in complex coordinates. -/
theorem site_disc_true (z : ℂ) : (P.site hab).disc true (planeEquiv z) = P.plane b z :=
  congrArg (P.plane b) (planeEquiv.symm_apply_apply z)

/-- The squared radius at a point of the plane of a glued circle. -/
theorem footSq_plane {i : S.index} (hi : i = a ∨ i = b) (z : ℂ) :
    (P.site hab).footSq (P.plane i z) = ‖z‖ ^ 2 := by
  rcases hi with rfl | rfl
  · rw [← P.site_disc_false hab, HandleSite.footSq_disc, norm_planeEquiv]
  · rw [← P.site_disc_true hab, HandleSite.footSq_disc, norm_planeEquiv]

/-- Away from the two planes the squared radius is `1`. -/
theorem footSq_of_notMem {x : X.surface.carrier} (ha : x ∉ range (P.plane a))
    (hb : x ∉ range (P.plane b)) : (P.site hab).footSq x = 1 :=
  (P.site hab).footSq_of_notMem fun c ⟨v, hv⟩ => by
    cases c
    · exact ha ⟨_, hv⟩
    · exact hb ⟨_, hv⟩

/-- On the other planes the squared radius is `1`. -/
theorem footSq_plane_of_ne {i : S.index} (ha : i ≠ a) (hb : i ≠ b) (z : ℂ) :
    (P.site hab).footSq (P.plane i z) = 1 :=
  P.footSq_of_notMem hab (fun ⟨_, h⟩ => ha ((P.plane_eq_plane_iff.1 h).1.symm))
    fun ⟨_, h⟩ => hb ((P.plane_eq_plane_iff.1 h).1.symm)

open Classical in
private theorem exists_shrinkMotion (a b : S.index) :
    ∃ F : I → X.surface.carrier ≃ₜ X.surface.carrier,
    Continuous (fun p : I × X.surface.carrier => F p.1 p.2) ∧ F 0 = 1 ∧
      ∀ t i z, F t (P.plane i z) =
        P.plane i (if i = a ∨ i = b then shrink t z else z) := by
  obtain ⟨F, hF, hF0, hFD⟩ := exists_motion_of_planes P.isOpenEmbedding_plane P.disjoint_plane
    (τ := fun i t z => if i = a ∨ i = b then shrink t z else z) fun i => by
      by_cases h : i = a ∨ i = b
      · simpa only [if_pos h] using isPlaneMotion_shrink
      · simpa only [if_neg h] using Canon.IsPlaneMotion.id univ
  exact ⟨F, hF, hF0, hFD⟩

/-- The shrinking of the glued discs. -/
def moved (a b : S.index) : I → X.surface.carrier ≃ₜ X.surface.carrier :=
  (P.exists_shrinkMotion a b).choose

/-- The shrinking is continuous. -/
theorem continuous_moved (a b : S.index) :
    Continuous fun p : I × X.surface.carrier => P.moved a b p.1 p.2 :=
  (P.exists_shrinkMotion a b).choose_spec.1

/-- Nothing is shrunk at time `0`. -/
theorem moved_zero (a b : S.index) : P.moved a b 0 = 1 :=
  (P.exists_shrinkMotion a b).choose_spec.2.1

/-- The shrinking in the plane of a glued circle. -/
theorem moved_plane {i : S.index} (hi : i = a ∨ i = b) (t : I) (z : ℂ) :
    P.moved a b t (P.plane i z) = P.plane i (shrink t z) := by
  classical
  exact ((P.exists_shrinkMotion a b).choose_spec.2.2 t i z).trans (by rw [if_pos hi])

/-- The other planes are not moved. -/
theorem moved_plane_of_ne {i : S.index} (ha : i ≠ a) (hb : i ≠ b) (t : I) (z : ℂ) :
    P.moved a b t (P.plane i z) = P.plane i z := by
  classical
  exact ((P.exists_shrinkMotion a b).choose_spec.2.2 t i z).trans
    (by rw [if_neg (not_or.2 ⟨ha, hb⟩)])

/-- Small discs are not moved. -/
theorem moved_plane_of_le (i : S.index) (t : I) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    P.moved a b t (P.plane i z) = P.plane i z := by
  by_cases hi : i = a ∨ i = b
  · rw [P.moved_plane hi, shrink_of_le t hz]
  · exact P.moved_plane_of_ne (not_or.1 hi).1 (not_or.1 hi).2 t z

/-- The place over the surface of a point of the cylinder. -/
def cylinder (p : X.surface.carrier × ℝ) : ℝ × X.surface.carrier :=
  (-1 + p.2 * (1 + topLevel ((P.site hab).footSq
    (P.moved a b (projIcc 0 1 zero_le_one p.2) p.1))),
    P.moved a b (projIcc 0 1 zero_le_one p.2) p.1)

/-- The map of the cylinder into the ambient manifold of the handle. -/
def toAmbient (p : X.surface.carrier × ℝ) : (P.site hab).Ambient :=
  (P.site hab).place (P.cylinder hab p)

/-- The cylinder lies in the region. -/
theorem placed_cylinder {p : X.surface.carrier × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    (P.site hab).Placed (P.cylinder hab p) := by
  obtain ⟨h1, h2⟩ := topLevel_mem ((P.site hab).footSq
    (P.moved a b (projIcc 0 1 zero_le_one p.2) p.1))
  constructor <;> simp only [cylinder] <;> nlinarith [hp.1, hp.2]

/-- The cylinder is mapped injectively. -/
theorem injOn_cylinder : InjOn (P.cylinder hab) (univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨x', s'⟩ ⟨-, hs'⟩ h
  simp only [cylinder, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h2] at h1
  have hne : (1 : ℝ) + topLevel ((P.site hab).footSq
      (P.moved a b (projIcc 0 1 zero_le_one s) x)) ≠ 0 := by
    linarith [(topLevel_mem ((P.site hab).footSq
      (P.moved a b (projIcc 0 1 zero_le_one s) x))).1]
  obtain rfl : s = s' := mul_right_cancel₀ hne (by linarith)
  rw [(P.moved a b _).injective h2]

/-- The cylinder covers the region. -/
theorem exists_cylinder_eq {u : ℝ × X.surface.carrier} (hu : (P.site hab).Placed u) :
    ∃ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1, P.cylinder hab p = u := by
  obtain ⟨w, y⟩ := u
  have h1 := (topLevel_mem ((P.site hab).footSq y)).1
  have hd : 0 < 1 + topLevel ((P.site hab).footSq y) := by linarith
  set s := (w + 1) / (1 + topLevel ((P.site hab).footSq y)) with hs
  have hmem : s ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h2, h3⟩ : -1 ≤ w ∧ w ≤ topLevel ((P.site hab).footSq y) := hu
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  refine ⟨((P.moved a b (projIcc 0 1 zero_le_one s)).symm y, s), ⟨trivial, hmem⟩, ?_⟩
  simp only [cylinder, Homeomorph.apply_symm_apply]
  rw [hs, div_mul_cancel₀ _ hd.ne']
  simp

/-- The image of the cylinder is the space of the handle. -/
theorem image_toAmbient :
    P.toAmbient hab '' (univ ×ˢ Icc (0 : ℝ) 1) = (P.site hab).space := by
  rw [← (P.site hab).image_place]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (P.placed_cylinder hab hp.2)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, hp, he⟩ := P.exists_cylinder_eq hab hu
    exact ⟨p, hp, congrArg (P.site hab).place he⟩

/-- The map is continuous on the cylinder. -/
theorem continuousOn_toAmbient : ContinuousOn (P.toAmbient hab) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hm : Continuous fun p : X.surface.carrier × ℝ =>
      P.moved a b (projIcc 0 1 zero_le_one p.2) p.1 :=
    (P.continuous_moved a b).comp
      (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd).prodMk continuous_fst)
  have ht : Continuous fun x => topLevel ((P.site hab).footSq x) := by
    have : (fun x => topLevel ((P.site hab).footSq x)) =
        fun x => -√(1 / 4 + (P.site hab).feet x) := rfl
    rw [this]
    exact (Real.continuous_sqrt.comp
      (continuous_const.add (P.site hab).contMDiff_feet.continuous)).neg
  exact (P.site hab).continuousOn_place.comp
    (((continuous_const.add (continuous_snd.mul (continuous_const.add (ht.comp hm))))).prodMk
      hm).continuousOn fun p hp => P.placed_cylinder hab hp.2

/-- At the top the place is the top level over the shrunk point. -/
theorem cylinder_top (x : X.surface.carrier) : P.cylinder hab (x, 1) =
    (topLevel ((P.site hab).footSq (P.moved a b 1 x)), P.moved a b 1 x) := by
  simp [cylinder, projIcc_right]

private theorem cylinder_fst_eq_zero {p : X.surface.carrier × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (h : (P.cylinder hab p).1 = 0) :
    p.2 = 1 ∧ (P.cylinder hab p).2 = P.moved a b 1 p.1 := by
  obtain ⟨h1, h2⟩ := topLevel_mem ((P.site hab).footSq
    (P.moved a b (projIcc 0 1 zero_le_one p.2) p.1))
  simp only [cylinder] at h
  have hs : p.2 = 1 := by nlinarith [hp.1, hp.2]
  refine ⟨hs, ?_⟩
  show P.moved a b (projIcc 0 1 zero_le_one p.2) p.1 = _
  rw [hs, projIcc_right]
  rfl

private theorem eq_disc_of_moved {i : S.index} (hi : i = a ∨ i = b) {x : X.surface.carrier}
    {ζ : ℂ} (hζ : ‖ζ‖ ^ 2 ≤ 3 / 32) (h : P.moved a b 1 x = P.plane i ζ) :
    ∃ z ∈ closedBall (0 : ℂ) 1, shrink 1 z = ζ ∧ x = X.disc i z := by
  obtain ⟨z, rfl⟩ := (isPlaneMotion_shrink.bijective 1).2 ζ
  have hz : z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 ((norm_shrink_one_sq_le_iff z).1 hζ)
  refine ⟨z, hz, rfl, (P.moved a b 1).injective ?_⟩
  rw [h, ← P.plane_eq i z hz, P.moved_plane hi]

/-- The map identifies exactly the corresponding points of the glued top discs. -/
theorem toAmbient_eq_iff {p p' : X.surface.carrier × ℝ}
    (hp : p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1)
    (hp' : p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1) :
    P.toAmbient hab p = P.toAmbient hab p' ↔
      p = p' ∨ p.2 = 1 ∧ p'.2 = 1 ∧ (CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1) := by
  rw [toAmbient, toAmbient,
    (P.site hab).place_eq_iff (P.placed_cylinder hab hp.2) (P.placed_cylinder hab hp'.2)]
  have key : ∀ {x x' : X.surface.carrier} {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ^ 2 ≤ 3 / 32 →
      P.moved a b 1 x = (P.site hab).disc false v →
      P.moved a b 1 x' = (P.site hab).disc true (flip v) → CapPair X a b x x' := by
    intro x x' v hv h h'
    obtain ⟨ζ, rfl⟩ := planeEquiv.surjective v
    rw [norm_planeEquiv] at hv
    rw [site_disc_false] at h
    rw [flip_planeEquiv, site_disc_true] at h'
    obtain ⟨z, hz, hzζ, hx⟩ := P.eq_disc_of_moved (Or.inl rfl) hv h
    refine ⟨z, hz, hx, (P.moved a b 1).injective ?_⟩
    have hz' : seamReflection z ∈ closedBall (0 : ℂ) 1 := by
      rwa [mem_closedBall_zero_iff, norm_seamReflection, ← mem_closedBall_zero_iff]
    rw [h', ← P.plane_eq b _ hz', P.moved_plane (Or.inr rfl), shrink_seamReflection, hzζ]
  constructor
  · rintro (h | ⟨h0, h0', v, hv, h⟩)
    · exact Or.inl (P.injOn_cylinder hab hp hp' h)
    obtain ⟨hs, hx⟩ := P.cylinder_fst_eq_zero hab hp.2 h0
    obtain ⟨hs', hx'⟩ := P.cylinder_fst_eq_zero hab hp'.2 h0'
    rw [hx, hx'] at h
    exact Or.inr ⟨hs, hs', h.imp (fun h => key hv h.1 h.2) fun h => key hv h.1 h.2⟩
  · rintro (rfl | ⟨hs, hs', h⟩)
    · exact Or.inl rfl
    obtain ⟨x, s⟩ := p
    obtain ⟨x', s'⟩ := p'
    subst hs hs'
    right
    have cap : ∀ {x x' : X.surface.carrier}, CapPair X a b x x' →
        topLevel ((P.site hab).footSq (P.moved a b 1 x)) = 0 ∧
        topLevel ((P.site hab).footSq (P.moved a b 1 x')) = 0 ∧
        ∃ v, ‖v‖ ^ 2 ≤ 3 / 32 ∧ P.moved a b 1 x = (P.site hab).disc false v ∧
          P.moved a b 1 x' = (P.site hab).disc true (flip v) := by
      rintro x x' ⟨z, hz, rfl, rfl⟩
      have hz' : seamReflection z ∈ closedBall (0 : ℂ) 1 := by
        rwa [mem_closedBall_zero_iff, norm_seamReflection, ← mem_closedBall_zero_iff]
      have hζ : ‖shrink 1 z‖ ^ 2 ≤ 3 / 32 :=
        (norm_shrink_one_sq_le_iff z).2 (mem_closedBall_zero_iff.1 hz)
      rw [← P.plane_eq a z hz, ← P.plane_eq b _ hz', P.moved_plane (Or.inl rfl),
        P.moved_plane (Or.inr rfl), shrink_seamReflection,
        P.footSq_plane hab (Or.inl rfl), P.footSq_plane hab (Or.inr rfl), norm_seamReflection]
      refine ⟨topLevel_eq_zero_iff.2 hζ, topLevel_eq_zero_iff.2 hζ, planeEquiv (shrink 1 z),
        by rwa [norm_planeEquiv], (P.site_disc_false hab _).symm, ?_⟩
      rw [flip_planeEquiv, site_disc_true]
    rw [cylinder_top, cylinder_top]
    rcases h with h | h <;> obtain ⟨h1, h2, v, hv, h3, h4⟩ := cap h
    · exact ⟨h1, h2, v, hv, Or.inl ⟨h3, h4⟩⟩
    · exact ⟨h2, h1, v, hv, Or.inr ⟨h3, h4⟩⟩

/-- The map reaches the top only from the top, outside the glued open discs. -/
theorem level_toAmbient_eq_zero_iff {p : X.surface.carrier × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    (P.site hab).level (P.toAmbient hab p) = 0 ↔
      p.2 = 1 ∧ p.1 ∉ X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1 := by
  have hin : ∀ x, (P.site hab).footSq (P.moved a b 1 x) < 3 / 32 ↔
      x ∈ X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1 := by
    intro x
    obtain ⟨i, hi, hx⟩ | ⟨hxa, hxb⟩ : (∃ i, (i = a ∨ i = b) ∧ x ∈ range (P.plane i)) ∨
        (x ∉ range (P.plane a) ∧ x ∉ range (P.plane b)) := by
      by_cases ha : x ∈ range (P.plane a)
      · exact Or.inl ⟨a, Or.inl rfl, ha⟩
      by_cases hb : x ∈ range (P.plane b)
      · exact Or.inl ⟨b, Or.inr rfl, hb⟩
      exact Or.inr ⟨ha, hb⟩
    · obtain ⟨z, rfl⟩ := hx
      rw [P.moved_plane hi, P.footSq_plane hab hi, norm_shrink_one_sq_lt_iff]
      constructor
      · intro hz
        have he := P.plane_eq i z (mem_closedBall_zero_iff.2 hz.le)
        rcases hi with rfl | rfl
        · exact Or.inl ⟨z, mem_ball_zero_iff.2 hz, he.symm⟩
        · exact Or.inr ⟨z, mem_ball_zero_iff.2 hz, he.symm⟩
      · rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩) <;>
          rw [← P.plane_eq _ w (ball_subset_closedBall hw)] at he <;>
          rw [← (P.plane_eq_plane_iff.1 he).2] <;> exact mem_ball_zero_iff.1 hw
    · have hna : ∀ {i}, (i = a ∨ i = b) → x ∉ range (P.plane i) →
          P.moved a b 1 x ∉ range (P.plane i) := fun hi hx ⟨ζ, hζ⟩ => by
        obtain ⟨z, rfl⟩ := (isPlaneMotion_shrink.bijective 1).2 ζ
        exact hx ⟨z, (P.moved a b 1).injective ((P.moved_plane hi 1 z).trans hζ)⟩
      rw [P.footSq_of_notMem hab (hna (Or.inl rfl) hxa) (hna (Or.inr rfl) hxb)]
      refine iff_of_false (by norm_num) ?_
      rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
      · exact hxa ⟨w, (P.plane_eq a w (ball_subset_closedBall hw)).trans he⟩
      · exact hxb ⟨w, (P.plane_eq b w (ball_subset_closedBall hw)).trans he⟩
  rw [toAmbient, ((P.site hab).level_place (P.placed_cylinder hab hp)).1]
  obtain ⟨x, s⟩ := p
  set y := P.moved a b (projIcc 0 1 zero_le_one s) x with hy
  set m := (P.site hab).footSq y with hm
  set w := -1 + s * (1 + topLevel m) with hw
  show 1 / 4 - w ^ 2 + cutoff m = 0 ↔ _
  have htop : topLevel m = -√(1 / 4 + cutoff m) := rfl
  have hsq : 0 ≤ 1 / 4 + cutoff m → topLevel m ^ 2 = 1 / 4 + cutoff m := fun h => by
    rw [htop, neg_sq, Real.sq_sqrt h]
  obtain ⟨h1, h2⟩ := topLevel_mem m
  constructor
  · intro h
    have hK : 0 ≤ 1 / 4 + cutoff m := by nlinarith [sq_nonneg w]
    have hwle : w ≤ topLevel m := (P.placed_cylinder hab (p := (x, s)) hp).2
    have hweq : w = topLevel m := by nlinarith [hsq hK]
    have hs : s = 1 := by
      have : (s - 1) * (1 + topLevel m) = 0 := by rw [hw] at hweq; linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact sub_eq_zero.1 h3
      · linarith
    subst hs
    refine ⟨rfl, fun hmem => ?_⟩
    rw [← hin x] at hmem
    have : y = P.moved a b 1 x := by rw [hy, projIcc_right]; rfl
    rw [← this, ← hm] at hmem
    linarith [cutoff_lt_of_lt hmem]
  · rintro ⟨rfl, hx⟩
    have hmle : 3 / 32 ≤ m := not_lt.1 fun hlt => hx ((hin x).1 (by
      rwa [hm, hy, projIcc_right] at hlt))
    have hK : 0 ≤ 1 / 4 + cutoff m := by linarith [cutoff_glueSq ▸ monotone_cutoff hmle]
    rw [hw]
    linear_combination -1 * hsq hK

end DiscPlanes

end BordismPresentation.ModularFunctor

end
