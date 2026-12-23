/-
Tests for the mapping class groups by homeomorphisms: the plane and the closed half-plane, the
closed annulus, and the comparison with diffeomorphisms and with marked surfaces.
-/
import Canon.Surface.Homeotopy
import Canon.Lemmas.Surface.HomeotopyExamples
import Canon.MarkedSurface.TaggedArc.MappingClass
import Canon.Lemmas.Surface.HalfSpaceIsotopy
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Surface.Torus

/-!
# Tests for `Surface.homeoGroup`, `Surface.HomeoMod` and `Surface.HomeoMod.forget`

* In general: a single marked point is fixed, isotopies do not move the points of a totally
  disconnected marked set, diffeomorphisms give a homomorphism from `Surface.Mod`, and without
  boundary the group is that of `MarkedSurface.markedHomeomorphGroup`.
* On the plane: a bent shear is a member although it is not smooth; conjugation is not, and
  neither is a translation when the origin is marked; the half turn exchanging two marked
  points has a non-trivial class, which becomes trivial when the points are forgotten.
* On the closed disc without marked points every homeomorphism fixing the circle is a member,
  and its class is trivial (the Alexander trick).
* On the closed half-plane and the closed annulus: translations along the boundary line and
  twists by half a turn are not members, as they move boundary points; the twists by different
  whole numbers of turns are different classes, also after a marked point is forgotten; the
  spin about a marked point has a non-trivial class, which becomes trivial when it is forgotten.
-/

noncomputable section

namespace Surface.HomeotopySanity

open scoped Manifold ContDiff
open Module Set Surface.HomeotopyExamples

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S)

/-- With one marked point the members are those of the group without marked points that fix
it. -/
theorem mem_homeoGroup_singleton_iff (x : S) (f : S ≃ₜ S) :
    f ∈ homeoGroup o {x} ↔ f ∈ homeoGroup o ∅ ∧ f x = x := by
  constructor
  · intro h
    refine ⟨homeoGroup_le_empty h, ?_⟩
    have h2 : f '' ({x} : Set S) = {x} := h.2.2
    rwa [image_singleton, singleton_eq_singleton_iff] at h2
  · rintro ⟨h, hx⟩
    exact ⟨h.1, h.2.1, by change f '' ({x} : Set S) = {x}; rw [image_singleton, hx]⟩

/-- Every member fixes every boundary point. -/
theorem apply_eq_of_mem_boundary {P : Set S} {f : S ≃ₜ S} (hf : f ∈ homeoGroup o P) {x : S}
    (hx : x ∈ I.boundary S) : f x = x :=
  hf.2.1 x hx

/-- An isotopy through the group does not move the points of a totally disconnected marked
set. -/
theorem apply_eq_of_mk_eq {P : Set S} (hP : IsTotallyDisconnected P) {f g : homeoGroup o P}
    (h : (QuotientGroup.mk f : HomeoMod o P) = QuotientGroup.mk g) {x : S} (hx : x ∈ P) :
    (f : S ≃ₜ S) x = (g : S ≃ₜ S) x := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 h)
  have hsub : range (fun t => F (t, x)) ⊆ P := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, hk, hkF⟩ := hF t
    have h2 : k '' P = P := hk.2.2
    rw [← h2]
    exact ⟨x, hx, hkF x⟩
  rw [← h0 x, ← h1 x]
  exact hP _ hsub (isPreconnected_range (by fun_prop)) (mem_range_self 0) (mem_range_self 1)

/-- A class is trivial exactly when its homeomorphisms are isotopic to the identity through the
group. -/
theorem mk_eq_one_iff {P : Set S} (f : homeoGroup o P) :
    (QuotientGroup.mk f : HomeoMod o P) = 1 ↔
      Homeomorph.IsotopicThrough (homeoGroup o P) (f : S ≃ₜ S) 1 :=
  QuotientGroup.eq_one_iff f

/-- With no marked points there is nothing to forget. -/
theorem forget_empty : HomeoMod.forget o (∅ : Set S) = MonoidHom.id _ :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ => rfl)

end General

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- Every diffeomorphism of the smooth group is a member of the group of homeomorphisms. -/
theorem diffeoGroup_subset_homeoGroup : diffeoGroup o P ≤ homeoGroup o P :=
  fun _ hf => ⟨homeomorphPreserves_of_mem hf.1.1, hf.1.2, hf.2⟩

/-- Forgetting smoothness is a homomorphism of mapping class groups. -/
theorem exists_monoidHom_mod :
    ∃ φ : Mod o P →* HomeoMod o P, ∀ f : diffeoGroup o P,
      φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, diffeoGroup_subset_homeoGroup o P f.2⟩ :=
  ⟨QuotientGroup.map (smoothIsotopicToOne o P) (Homeomorph.isotopicToOne (homeoGroup o P))
    (Subgroup.inclusion (diffeoGroup_subset_homeoGroup o P)) fun f hf => by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
        (SmoothIsotopicThrough.isotopicThrough hf)
      exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
        ⟨diffeoGroup_subset_homeoGroup o P hk.1, hk.2⟩⟩, fun _ => rfl⟩

end Smooth

section Marked

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (M : Finset S)

/-- On a surface without boundary the group is the group of the marked surface. -/
theorem homeoGroup_eq_markedHomeomorphGroup [BoundarylessManifold I S] :
    homeoGroup o (M : Set S) = MarkedSurface.markedHomeomorphGroup o M :=
  le_antisymm (fun _ hf => ⟨hf.2.2, hf.1⟩) fun _ hf => ⟨hf.2, fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x), hf.1⟩

end Marked

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- The plane has no boundary. -/
theorem mem_fixing_plane (f : ℂ ≃ₜ ℂ) : f ∈ Homeomorph.fixing (𝓘(ℝ, ℂ).boundary ℂ) :=
  fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- The bent shear is a member of the group of the plane marked at the origin, though it is not
differentiable there, hence not in the group of diffeomorphisms. -/
theorem bend_mem :
    bend ∈ homeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {(0 : ℂ)} ∧
      bend ∉ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {(0 : ℂ)} :=
  ⟨⟨bend_preserves w, mem_fixing_plane _, by
      change bend '' ({0} : Set ℂ) = {0}
      rw [image_singleton, bend_zero]⟩,
    fun h => not_differentiableAt_bend
      (mdifferentiableAt_iff_differentiableAt.1
        ((contMDiff_of_mem_diffeoGroup h).mdifferentiableAt (by simp)))⟩

/-- Complex conjugation fixes the origin and reverses orientation, so it is not a member. -/
theorem conj_not_mem :
    Complex.conjCLE.toHomeomorph ∉
      homeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {(0 : ℂ)} :=
  fun h => conj_not_preserves w h.1

/-- Translations are members without marked points. -/
theorem addRight_mem (a : ℂ) :
    Homeomorph.addRight a ∈ homeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ :=
  diffeoGroup_subset_homeoGroup _ _
    (PlaneTranslation.addRight_mem_diffeoGroup w a (image_empty _))

/-- A translation moving the marked origin is not a member. -/
theorem addRight_not_mem :
    Homeomorph.addRight (1 : ℂ) ∉ homeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0} :=
  fun h => by simpa using ((mem_homeoGroup_singleton_iff _ 0 _).1 h).2

/-- The two marked points. -/
def pair : Set ℂ := {1, -1}

/-- The half turn exchanges the marked points and is a member: marked points may be
permuted. -/
theorem turn_mem : turn 1 ∈ homeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) pair :=
  ⟨turn_preserves w 1, mem_fixing_plane _, by
    change turn 1 '' ({1, -1} : Set ℂ) = {1, -1}
    rw [image_pair, turn_one_apply, turn_one_apply, neg_neg, pair_comm]⟩

/-- The class of the half turn is not trivial: isotopies cannot exchange marked points. -/
theorem turn_ne_one : HomeoMod.mk ⟨_, turn_mem w⟩ ≠ HomeoMod.mk 1 := by
  intro h
  have h1 : IsTotallyDisconnected pair :=
    ((finite_singleton (-1 : ℂ)).insert 1).countable.isTotallyDisconnected
  have h2 := apply_eq_of_mk_eq _ h1 (g := 1) (h.trans (QuotientGroup.mk_one _).symm)
    (x := (1 : ℂ)) (Or.inl rfl)
  rw [turn_one_apply] at h2
  norm_num at h2

/-- Forgetting the two points kills the class of the half turn: rotate back. -/
theorem forget_turn_eq_one :
    HomeoMod.forget (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) pair
      (QuotientGroup.mk ⟨_, turn_mem w⟩) = 1 := by
  rw [HomeoMod.forget_mk, mk_eq_one_iff]
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => turn (p.1 : ℝ) p.2, ?_⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩)
  · simp only [turn_apply]
    fun_prop
  · simp [turn_zero]
  · rfl
  · exact ⟨turn t, ⟨turn_preserves w t, mem_fixing_plane _, image_empty _⟩, fun _ => rfl⟩

/-- So the mapping class group of the plane with two marked points is not trivial. -/
theorem nontrivial_pair :
    Nontrivial (HomeoMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) pair) :=
  ⟨⟨_, _, turn_ne_one w⟩⟩

end Plane

section HalfPlane

variable (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
  (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))

/-- A translation of the closed half-plane along its boundary line preserves orientation but
moves boundary points, so it is no member. -/
theorem shift_not_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) (hv' : v ≠ 0) :
    (Manifold.Orientation.ofModel (𝓡∂ 2) w).HomeomorphPreserves
        (Manifold.Orientation.ofModel (𝓡∂ 2) w) (HalfSpace.shift v hv) ∧
      HalfSpace.shift v hv ∉ homeoGroup (Manifold.Orientation.ofModel (𝓡∂ 2) w) ∅ := by
  refine ⟨homeomorphPreserves_of_mem ⟨HalfSpace.contMDiff_shift v hv,
    HalfSpace.contMDiff_shift_symm v hv, HalfSpace.preserves_shift v hv w⟩, fun h => ?_⟩
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (HalfSpace.mem_boundary_iff _).2 rfl
  have h1 := congrArg Subtype.val (apply_eq_of_mem_boundary _ h h0)
  rw [HalfSpace.shift_apply_val] at h1
  exact hv' (by simpa using h1)

end HalfPlane

section Disc

open Manifold

/-- On the closed disc the group consists of all homeomorphisms fixing the boundary circle, and
the mapping class group is trivial: the Alexander trick shrinks such a homeomorphism away. -/
theorem disc_trivial (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) :
    (∀ f : ClosedBall 2 ≃ₜ ClosedBall 2,
        f ∈ Homeomorph.fixing ((𝓡∂ 2).boundary (ClosedBall 2)) → f ∈ homeoGroup o ∅) ∧
      Subsingleton (HomeoMod o (∅ : Set (ClosedBall 2))) := by
  have key : ∀ f : ClosedBall 2 ≃ₜ ClosedBall 2,
      f ∈ Homeomorph.fixing ((𝓡∂ 2).boundary (ClosedBall 2)) →
      ∃ F : unitInterval → ClosedBall 2 ≃ₜ ClosedBall 2,
        Continuous (fun p : unitInterval × ClosedBall 2 => F p.1 p.2) ∧ F 0 = 1 ∧
          (∀ t, F t ∈ Homeomorph.fixing ((𝓡∂ 2).boundary (ClosedBall 2))) ∧ F 1 = f := by
    intro f hf
    rw [ClosedBall.boundary_eq] at hf ⊢
    obtain ⟨G, g0, g1, hG, hfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one
      (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) fun x hx => hf x hx
    exact ⟨fun t => (hG t).homeomorph, G.continuous, Homeomorph.ext g0,
      fun t x hx => hfix t x hx, Homeomorph.ext g1⟩
  refine ⟨fun f hf => ?_, ⟨fun a b => ?_⟩⟩
  · obtain ⟨F, hF, h0, hfix, rfl⟩ := key f hf
    exact mem_homeoGroup_of_isotopy hF h0 hfix 1
  · have h : ∀ c : HomeoMod o (∅ : Set (ClosedBall 2)), c = 1 := fun c => by
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨F, hF, h0, hfix, h1⟩ := key f f.2.2.1
      refine (mk_eq_one_iff o f).2 (Homeomorph.IsotopicThrough.symm ?_)
      exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => F p.1 p.2, hF⟩,
        fun p => by simp [h0], fun p => by simp [h1],
        fun t => ⟨F t, mem_homeoGroup_of_isotopy hF h0 hfix t, fun _ => rfl⟩⟩
    rw [h a, h b]

end Disc

section Annulus

open Surface.AnnulusTwist Surface.AnnulusSpin

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))

/-- The annulus is orientable, so the tests below are not empty. -/
theorem nonempty_orientation :
    Nonempty (Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :=
  ⟨Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)⟩

/-- A twist is a member exactly when its number of turns is whole: the boundary is fixed
pointwise. -/
theorem twist_mem_iff (s : ℝ) : twist s ∈ homeoGroup o ∅ ↔ ∃ n : ℤ, s = n := by
  constructor
  · intro h
    exact exists_int_of_twist_apply_of_mem_boundary fun p hp => apply_eq_of_mem_boundary o h hp
  · rintro ⟨n, rfl⟩
    exact diffeoGroup_subset_homeoGroup o ∅ (twist_intCast_mem_diffeoGroup o n)

/-- The point `(1, 1/4)`, which every twist fixes. -/
def low : Circle × Icc (0 : ℝ) 1 := (1, ⟨1 / 4, by norm_num, by norm_num⟩)

/-- Twists by whole numbers of turns are members with that point marked. -/
theorem twist_mem_low (n : ℤ) : twist (n : ℝ) ∈ homeoGroup o {low} := by
  refine (mem_homeoGroup_singleton_iff o low _).2 ⟨(twist_mem_iff o _).2 ⟨n, rfl⟩, ?_⟩
  rw [twist_apply, low, profile_of_le (by norm_num), mul_zero, Circle.exp_zero, mul_one]

/-- A twist by a non-zero whole number of turns has a non-trivial class already without marked
points, isotopies being fixed on the boundary. -/
theorem twist_ne_one {n : ℤ} (hn : n ≠ 0) :
    HomeoMod.mk ⟨_, (twist_mem_iff o (n : ℝ)).2 ⟨n, rfl⟩⟩ ≠ HomeoMod.mk 1 := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 ((mk_eq_one_iff o _).1 h)
  choose k hk hkF using hF
  refine hn (eq_zero_of_isotopy_twist (F := fun r => k (projIcc 0 1 zero_le_one r)) ?_
    (fun r p hp => apply_eq_of_mem_boundary o (hk _) hp) (Homeomorph.ext fun p => ?_)
    (Homeomorph.ext fun p => ?_))
  · simp only [hkF]
    exact F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  · rw [hkF, projIcc_left]
    exact h0 p
  · rw [hkF, projIcc_right]
    exact h1 p

/-- Forgetting the marked point keeps the twists apart. -/
theorem forget_twist_ne_one {n : ℤ} (hn : n ≠ 0) :
    HomeoMod.forget o {low} (QuotientGroup.mk ⟨_, twist_mem_low o n⟩) ≠ 1 := by
  rw [HomeoMod.forget_mk]
  exact twist_ne_one o hn

/-- Spins by whole numbers of turns are members with the middle point marked. -/
theorem spin_mem (m : ℤ) : spin (m : ℝ) ∈ homeoGroup o {mid} := by
  rw [← marked_one]
  exact diffeoGroup_subset_homeoGroup o _ (spin_mem_diffeoGroup o (n := 1) (m := m) (by simp))

/-- The spin about the marked point has a non-trivial class, as isotopies fix the marked
point. -/
theorem spin_ne_one {m : ℤ} (hm : m ≠ 0) :
    (QuotientGroup.mk ⟨_, spin_mem o m⟩ : HomeoMod o {mid}) ≠ 1 := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    ((mk_eq_one_iff o _).1 h).symm
  choose k hk hkF using hF
  have h2 := arc_eq_of_homotopy (G := F) F.continuous
    (fun r => by rw [← hkF]; exact apply_eq_of_mem_boundary o (hk r) foot_mem_boundary)
    (fun r => by rw [← hkF]; exact ((mem_homeoGroup_singleton_iff o mid _).1 (hk r)).2)
    (φ := ⟨fun t => 2 * Real.pi * m * bump t, continuous_const.mul contDiff_bump.continuous⟩)
    (fun p => h1 p) (c := fun _ => 0) continuous_const (fun s => by simp [h0, arc])
  simp only [ContinuousMap.coe_mk, bump_half,
    bump_of_le (show (0 : ℝ) ≤ 1 / 6 by norm_num)] at h2
  have h3 : 2 * Real.pi * (m : ℝ) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (by positivity)
  · exact hm (by exact_mod_cast h4)

/-- Forgetting the marked point kills the spin: the band can be spun back. -/
theorem forget_spin_eq_one (m : ℤ) :
    HomeoMod.forget o {mid} (QuotientGroup.mk ⟨_, spin_mem o m⟩) = 1 := by
  rw [HomeoMod.forget_mk, mk_eq_one_iff]
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => spin ((p.1 : ℝ) * m) p.2, ?_⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩)
  · have := contDiff_bump.continuous
    simp only [spin_apply]
    fun_prop
  · simp [spin_zero]
  · simp
  · refine ⟨spin ((t : ℝ) * m), ⟨homeomorphPreserves_of_mem (rotation_mem_orientationPreserving o
      (contDiff_const.mul contDiff_bump)), fun p hp => rotation_apply_of_mem_boundary ?_ ?_ hp,
      image_empty _⟩, fun _ => rfl⟩
    · change Circle.exp (2 * Real.pi * ((t : ℝ) * m) * bump 0) = 1
      rw [bump_of_le (by norm_num), mul_zero, Circle.exp_zero]
    · change Circle.exp (2 * Real.pi * ((t : ℝ) * m) * bump 1) = 1
      rw [bump_of_ge (by norm_num), mul_zero, Circle.exp_zero]

/-- So forgetting the marked point is not injective on the annulus: the classes with the marked
point see more than those without it. -/
theorem forget_not_injective : ¬ Function.Injective (HomeoMod.forget o {mid}) := fun h =>
  spin_ne_one o one_ne_zero (h ((forget_spin_eq_one o 1).trans (map_one _).symm))

end Annulus

end Surface.HomeotopySanity

end
