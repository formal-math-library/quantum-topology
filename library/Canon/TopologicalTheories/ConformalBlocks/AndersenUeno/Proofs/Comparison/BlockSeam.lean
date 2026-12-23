/-
The standard seam of two spheres.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockDilation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Radial
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The standard seam

The unit circle of the chart at the first standard point cuts the sphere in two discs; each is
opened onto the sphere less that point, the logarithm of the radius near the circle and the
identity, respectively the half turn `z ↦ -1 / z`, far from it.

## Main definitions and results

* `FarTopology.ConformalBlocks.farCap r`: a disc round the antipode of the first standard point.
* `FarTopology.ConformalBlocks.IsSeamMap`: a standard seam.
* `FarTopology.ConformalBlocks.exists_isSeamMap`: it exists.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter Set Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The points `z ↦ -1 / z` sees in the disc of radius `r` round the centre. -/
def farCap (r : ℝ) : Set (ClosedOrientedManifold.sphere 2).carrier :=
  equatorChart Real.pi '' ball 0 r

/-- The two charts differ by `-1 / z`. -/
theorem equatorChart_zero_eq {z : ℂ} (hz : z ≠ 0) :
    equatorChart 0 z = equatorChart Real.pi (-z⁻¹) := by
  rw [← equatorChart_sub_pi' Real.pi hz, sub_self]

/-- The two charts differ by `-1 / z`. -/
theorem equatorChart_pi_eq {z : ℂ} (hz : z ≠ 0) :
    equatorChart Real.pi z = equatorChart 0 (-z⁻¹) := by
  rw [equatorChart_zero_eq (neg_ne_zero.2 (inv_ne_zero hz)), inv_neg, inv_inv, neg_neg]

/-- The antipode of the centre is off the chart. -/
theorem equatorChart_pi_zero_notMem_range : equatorChart Real.pi 0 ∉ range (equatorChart 0) := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun p : (ClosedOrientedManifold.sphere 2).carrier =>
    inner ℝ (Surface.equatorPoint 0) p.1) hz
  refine inner_chartVec_ne 0 z (h.trans ?_)
  show inner ℝ (Surface.equatorPoint 0) (equatorChart Real.pi 0).1 = _
  rw [equatorChart_zero, show Surface.equatorPoint Real.pi = -Surface.equatorPoint 0 by
    ext i
    fin_cases i <;> simp [Surface.equatorPoint], inner_neg_right, real_inner_self_eq_norm_sq,
    Surface.norm_equatorPoint]
  norm_num

/-- When two points of the two charts agree, both coordinates are nonzero and their norms are
inverse. -/
theorem norm_mul_norm_eq_one {u z : ℂ} (h : equatorChart Real.pi u = equatorChart 0 z) :
    u ≠ 0 ∧ z = -u⁻¹ ∧ ‖u‖ * ‖z‖ = 1 := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact equatorChart_pi_zero_notMem_range ⟨z, h.symm⟩
  have hz := injective_equatorChart 0 (h.symm.trans (equatorChart_pi_eq hu))
  refine ⟨hu, hz, ?_⟩
  rw [hz, norm_neg, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu)]

/-- The half turn carries the chart at the first standard point to the opposite one. -/
theorem polarTurn_pi_zero (z : ℂ) :
    polarTurn Real.pi (equatorChart 0 z) = equatorChart Real.pi z := by
  rw [polarTurn_equatorChart, zero_add]

/-- The half turn carries the opposite chart back. -/
theorem polarTurn_pi_pi (z : ℂ) :
    polarTurn Real.pi (equatorChart Real.pi z) = equatorChart 0 z := by
  rw [polarTurn_equatorChart, show Real.pi + Real.pi = 0 + 2 * Real.pi by ring]
  exact equatorChart_periodic z 0

/-- The half turn is an involution. -/
theorem polarTurn_pi_polarTurn_pi (p : (ClosedOrientedManifold.sphere 2).carrier) :
    polarTurn Real.pi (polarTurn Real.pi p) = p := by
  rcases eq_centre_or_mem_range Real.pi p with rfl | ⟨z, rfl⟩
  · rw [sub_self, polarTurn_pi_zero, polarTurn_pi_pi]
  · rw [polarTurn_pi_pi, polarTurn_pi_zero]

/-- The caps are open. -/
theorem isOpen_farCap (r : ℝ) : IsOpen (farCap r) :=
  (isOpenEmbedding_equatorChart _).isOpenMap _ isOpen_ball

/-- A point of the chart outside the disc of radius `r⁻¹` is in the cap. -/
theorem equatorChart_zero_mem_farCap {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r⁻¹ < ‖z‖) :
    equatorChart 0 z ∈ farCap r := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hr).trans hz)
  refine ⟨-z⁻¹, ?_, (equatorChart_zero_eq hz0).symm⟩
  rw [mem_ball_zero_iff, norm_neg, norm_inv]
  exact (inv_lt_comm₀ hr (norm_pos_iff.2 hz0)).1 hz

/-- A point outside a cap is in the complementary disc of the chart. -/
theorem exists_of_notMem_farCap {r : ℝ} (hr : 0 < r)
    {p : (ClosedOrientedManifold.sphere 2).carrier} (hp : p ∉ farCap r) :
    ∃ z : ℂ, ‖z‖ ≤ r⁻¹ ∧ equatorChart 0 z = p := by
  rcases eq_centre_or_mem_range 0 p with h | ⟨z, rfl⟩
  · refine absurd ⟨0, mem_ball_self hr, ?_⟩ hp
    rw [h]
    refine Eq.trans ?_ (equatorChart_periodic 0 (0 - Real.pi))
    show equatorChart Real.pi 0 = equatorChart (0 - Real.pi + 2 * Real.pi) 0
    congr 1
    ring
  · exact ⟨z, not_lt.1 fun h => hp (equatorChart_zero_mem_farCap hr h), rfl⟩

/-- A point of a cap which is in the chart is outside the complementary disc. -/
theorem lt_norm_of_mem_farCap {r : ℝ} {z : ℂ} (hz : equatorChart 0 z ∈ farCap r) : r⁻¹ < ‖z‖ := by
  obtain ⟨u, hu, he⟩ := hz
  obtain ⟨hu0, -, h⟩ := norm_mul_norm_eq_one he
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [mem_ball_zero_iff] at hu
  rw [show ‖z‖ = ‖u‖⁻¹ from eq_inv_of_mul_eq_one_right h]
  exact (inv_lt_inv₀ (hu'.trans hu) hu').2 hu

/-- **A standard seam**: the circle goes to the first point, the two discs onto the two spheres,
the two sides of the collar to the logarithm, and the two caps are kept. -/
structure IsSeamMap (κ : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier) :
    Prop where
  /-- The circle goes to the first point of the first sphere. -/
  circle : ∀ z : ℂ, ‖z‖ = 1 → κ (equatorChart 0 z) = Sum.inl (equatorChart 0 0)
  /-- The complement of the circle goes onto that of the two points. -/
  bijOn : BijOn κ (equatorChart 0 '' sphere 0 1)ᶜ
    {Sum.inl (equatorChart 0 0), Sum.inr (equatorChart 0 0)}ᶜ
  /-- Off the circle the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∉ equatorChart 0 '' sphere 0 1,
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ κ p
  /-- Off the circle it keeps the orientation. -/
  preservesAt : ∀ p ∉ equatorChart 0 '' sphere 0 1,
    (Manifold.sphereOrientation 2).PreservesAt
      ((Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)) κ p
  /-- The outer collar: the radius to its logarithm. -/
  outer : ∀ (r : ℝ) (w : ℂ), ‖w‖ = 1 → 0 < r → r < Real.log (3 / 2) →
    κ (equatorChart 0 ((Real.exp r : ℝ) * w)) = Sum.inl (equatorChart 0 ((r : ℂ) * w))
  /-- The inner collar: the radius to minus its logarithm, reflected. -/
  inner : ∀ (r : ℝ) (w : ℂ), ‖w‖ = 1 → -Real.log (3 / 2) < r → r < 0 →
    κ (equatorChart 0 ((Real.exp r : ℝ) * w)) = Sum.inr (equatorChart 0 ((r : ℂ) * w⁻¹))
  /-- The first cap is kept. -/
  far_left : ∀ p ∈ farCap (1 / 2), κ p = Sum.inl p
  /-- The second cap is turned. -/
  far_right : ∀ p ∈ farCap (1 / 2), κ (polarTurn Real.pi p) = Sum.inr p
  /-- What goes to the first sphere comes from the cap or goes outside it. -/
  left_cases : ∀ p q, κ p = Sum.inl q →
    p ∈ farCap (1 / 2) ∧ q = p ∨ p ∉ farCap (1 / 2) ∧ q ∉ farCap (1 / 2)
  /-- What goes to the second sphere comes from the cap or goes outside it. -/
  right_cases : ∀ p q, κ (polarTurn Real.pi p) = Sum.inr q →
    p ∈ farCap (1 / 2) ∧ q = p ∨ p ∉ farCap (1 / 2) ∧ q ∉ farCap (1 / 2)

/-- The centre of the chart is outside every cap. -/
theorem centre_notMem_farCap (r : ℝ) : equatorChart 0 0 ∉ farCap r := fun ⟨_, _, he⟩ => by
  have h := (norm_mul_norm_eq_one he).2.2
  simp at h

/-- **The standard seam exists.** -/
theorem exists_isSeamMap : ∃ κ, IsSeamMap κ := by
  classical
  obtain ⟨K, hKl, hKb, hKlt, hKid, hKlog⟩ :=
    CurveGlueing.exists_radial_squash (E := ℂ) (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)
  set e : (ClosedOrientedManifold.sphere 2).carrier := equatorChart 0 0
  -- the opening of the first disc
  set S : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier :=
    fun p => if p ∈ farCap (1 / 2) then p else equatorChart 0 (K (equatorCoord 0 p.1)) with hS
  set ρ := polarTurn Real.pi with hρdef
  have hS1 : ∀ z : ℂ, 1 < ‖z‖ → S (equatorChart 0 z) = equatorChart 0 (K z) := fun z hz => by
    by_cases h : equatorChart 0 z ∈ farCap (1 / 2)
    · have h2 := lt_norm_of_mem_farCap h
      rw [hS]
      dsimp only
      rw [if_pos h, hKid z (by norm_num at h2; linarith)]
    · rw [hS]
      dsimp only
      rw [if_neg h]
      show equatorChart 0 (K (equatorCoord 0 (chartVec 0 z))) = _
      rw [equatorCoord_chartVec]
  have hS2 : ∀ p ∈ farCap (1 / 2), S p = p := fun p hp => if_pos hp
  have hhalf : farCap (1 / 2) ⊆ farCap 1 := image_mono (ball_subset_ball (by norm_num))
  have hside : ∀ p ∈ farCap 1,
      p ∈ farCap (1 / 2) ∨ ∃ z : ℂ, 1 < ‖z‖ ∧ ‖z‖ ≤ 2 ∧ equatorChart 0 z = p := by
    intro p hp
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨z, hz, rfl⟩ := exists_of_notMem_farCap (by norm_num) h
    refine ⟨z, ?_, by norm_num at hz; exact hz, rfl⟩
    simpa using lt_norm_of_mem_farCap hp
  have hScases : ∀ p ∈ farCap 1, p ∈ farCap (1 / 2) ∧ S p = p ∨
      p ∉ farCap (1 / 2) ∧ S p ∉ farCap (1 / 2) ∧ S p ≠ e := by
    intro p hp
    rcases hside p hp with h | ⟨z, h1, h2, rfl⟩
    · exact .inl ⟨h, hS2 p h⟩
    · have hn : equatorChart 0 z ∉ farCap (1 / 2) := fun h => by
        have := lt_norm_of_mem_farCap h
        norm_num at this
        linarith
      refine .inr ⟨hn, fun h => ?_, fun h => ?_⟩
      · rw [hS1 z h1] at h
        have h3 := lt_norm_of_mem_farCap h
        norm_num at h3
        rcases h2.lt_or_eq with h4 | h4
        · linarith [hKlt z h1 h4]
        · rw [hKid z h4.ge] at h3
          linarith
      · rw [hS1 z h1] at h
        exact hKb.mapsTo h1 (injective_equatorChart 0 h)
  have hSne : ∀ p ∈ farCap 1, S p ≠ e := fun p hp => by
    rcases hScases p hp with ⟨h, h'⟩ | h
    · rw [h']
      exact fun he => centre_notMem_farCap _ (he ▸ h)
    · exact h.2.2
  have hSinj : InjOn S (farCap 1) := by
    intro p hp q hq h
    rcases hScases p hp with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;>
      rcases hScases q hq with ⟨h3, h4⟩ | ⟨h3, h4, -⟩
    · rw [← h2, h, h4]
    · exact absurd (h ▸ h2.symm ▸ h1 : S q ∈ farCap (1 / 2)) h4
    · exact absurd (h.symm ▸ h4.symm ▸ h3 : S p ∈ farCap (1 / 2)) h2
    · obtain ⟨z, hz, -, rfl⟩ := (hside p hp).resolve_left h1
      obtain ⟨w, hw, -, rfl⟩ := (hside q hq).resolve_left h3
      rw [hS1 z hz, hS1 w hw] at h
      rw [hKb.injOn hz hw (injective_equatorChart 0 h)]
  have hSsurj : ∀ q, q ≠ e → ∃ p ∈ farCap 1, S p = q := by
    intro q hq
    by_cases h : q ∈ farCap (1 / 2)
    · exact ⟨q, hhalf h, hS2 q h⟩
    obtain ⟨w, -, rfl⟩ := exists_of_notMem_farCap (by norm_num) h
    obtain ⟨z, hz, rfl⟩ := hKb.surjOn (show w ∈ ({0}ᶜ : Set ℂ) from fun h0 => hq (by
      rw [mem_singleton_iff.1 h0]))
    exact ⟨_, equatorChart_zero_mem_farCap one_pos (by simpa using hz), hS1 z hz⟩
  have hSl : ∀ p ∈ farCap 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ S p := by
    intro p hp
    rcases hside p hp with h | ⟨z, h1, -, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph p)
        (eventually_of_mem ((isOpen_farCap _).mem_nhds h) fun q hq => (hS2 q hq).symm)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_equatorChart 0 z) ?_
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hKl z h1).comp (𝓡 2) _ (isLocalDiffeomorph_equatorChart 0 (K z))) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw
      exact (hS1 w hw).symm
  have hcap0 : equatorChart Real.pi 0 ∈ farCap (1 / 2) :=
    ⟨0, mem_ball_self (by norm_num), rfl⟩
  have hconn : ∀ r, IsPreconnected (farCap r) := fun r =>
    (convex_ball _ _).isPreconnected.image _ (contMDiff_equatorChart _).continuous.continuousOn
  have hSo : ∀ p ∈ farCap 1,
      (Manifold.sphereOrientation 2).PreservesAt (Manifold.sphereOrientation 2) S p := by
    intro p hp
    refine ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_farCap _).mem_nhds hcap0) fun q hq => (hS2 q hq).symm))
      |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) (hconn 1) hSl (hhalf hcap0) hp
  -- the two discs and the circle
  have hdisj : ∀ {p}, p ∈ farCap 1 → ρ p ∉ farCap 1 ∧ p ∉ equatorChart 0 '' sphere 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff] at hu
    constructor
    · rintro ⟨w, hw, he⟩
      rw [hρdef, polarTurn_pi_pi] at he
      obtain ⟨-, -, h⟩ := norm_mul_norm_eq_one he
      rw [mem_ball_zero_iff] at hw
      nlinarith [norm_nonneg u, norm_nonneg w]
    · rintro ⟨z, hz, he⟩
      obtain ⟨-, -, h⟩ := norm_mul_norm_eq_one he.symm
      rw [mem_sphere_zero_iff_norm.1 hz, mul_one] at h
      linarith
  have htri : ∀ p, p ∉ equatorChart 0 '' sphere 0 1 → p ∈ farCap 1 ∨ ρ p ∈ farCap 1 := by
    intro p hp
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨z, hz, rfl⟩ := exists_of_notMem_farCap one_pos h
    rw [hρdef, polarTurn_pi_zero]
    refine ⟨z, mem_ball_zero_iff.2 ((by simpa using hz : ‖z‖ ≤ 1).lt_of_ne fun h1 => ?_), rfl⟩
    exact hp ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩
  set κ : (ClosedOrientedManifold.sphere 2).carrier →
      (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier :=
    fun p => if p ∈ farCap 1 then Sum.inl (S p) else
      if ρ p ∈ farCap 1 then Sum.inr (S (ρ p)) else Sum.inl e
  have hκl : ∀ p ∈ farCap 1, κ p = Sum.inl (S p) := fun p hp => if_pos hp
  have hκr : ∀ p, ρ p ∈ farCap 1 → κ p = Sum.inr (S (ρ p)) := fun p hp =>
    (if_neg fun h => (hdisj h).1 hp).trans (if_pos hp)
  have hκc : ∀ z : ℂ, ‖z‖ = 1 → κ (equatorChart 0 z) = Sum.inl e := fun z hz => by
    have hc : equatorChart 0 z ∈ equatorChart 0 '' sphere 0 1 :=
      ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    refine (if_neg fun h => (hdisj h).2 hc).trans (if_neg fun h => (hdisj h).2 ?_)
    rw [hρdef, polarTurn_pi_zero, equatorChart_pi_eq (norm_ne_zero_iff.1 (by simp [hz]))]
    exact ⟨_, by simp [hz], rfl⟩
  have hρρ : ∀ p, ρ (ρ p) = p := polarTurn_pi_polarTurn_pi
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨κ, ⟨hκc, ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩, fun p hp => ?_,
    fun p hp => ?_, fun r w hw hr hr' => ?_, fun r w hw hr hr' => ?_,
    fun p hp => by rw [hκl p (hhalf hp), hS2 p hp],
    fun p hp => by rw [hκr _ ((hρρ p).symm ▸ hhalf hp), hρρ, hS2 p hp],
    fun p q h => ?_, fun p q h => ?_⟩⟩
  · rcases htri p hp with h | h
    · rw [hκl p h]
      simpa using hSne p h
    · rw [hκr p h]
      simpa using hSne _ h
  · rcases htri p hp with h1 | h1 <;> rcases htri q hq with h2 | h2
    · rw [hκl p h1, hκl q h2] at h
      exact hSinj h1 h2 (Sum.inl_injective h)
    · rw [hκl p h1, hκr q h2] at h
      exact absurd h Sum.inl_ne_inr
    · rw [hκr p h1, hκl q h2] at h
      exact absurd h Sum.inr_ne_inl
    · rw [hκr p h1, hκr q h2] at h
      rw [← hρρ p, hSinj h1 h2 (Sum.inr_injective h), hρρ]
  · rcases w with a | a
    · obtain ⟨p, hp, rfl⟩ := hSsurj a fun h => hw (by simp [h, e])
      exact ⟨p, (hdisj hp).2, hκl p hp⟩
    · obtain ⟨p, hp, rfl⟩ := hSsurj a fun h => hw (by simp [h, e])
      refine ⟨ρ p, fun ⟨z, hz, he⟩ => (hdisj hp).2 ⟨-z⁻¹, ?_, ?_⟩, ?_⟩
      · simp [mem_sphere_zero_iff_norm.1 hz]
      · have h := congrArg ρ he
        rw [hρρ, hρdef, polarTurn_pi_zero, equatorChart_pi_eq (ne_zero_of_mem_unit_sphere ⟨z, hz⟩)]
          at h
        exact h
      · rw [hκr _ ((hρρ p).symm ▸ hp), hρρ]
  · rcases htri p hp with h | h
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorphAt_inl_comp_iff.2 (hSl p h))
        (eventually_of_mem ((isOpen_farCap _).mem_nhds h) fun q hq => (hκl q hq).symm)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorphAt_inr_comp_iff.2
          ((ρ.isLocalDiffeomorph p).comp (𝓡 2) _ (hSl (ρ p) h)))
        (eventually_of_mem (((isOpen_farCap _).preimage ρ.continuous).mem_nhds h)
          fun q hq => (hκr q hq).symm)
  · rcases htri p hp with h | h
    · have h' := (Manifold.Orientation.preservesAt_inl_comp_iff
        (ClosedOrientedManifold.sphere 2).orientation (ClosedOrientedManifold.sphere 2).orientation
        (ClosedOrientedManifold.sphere 2).orientation S p).2 (hSo p h)
      exact h'.congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_farCap _).mem_nhds h) fun q hq => (hκl q hq).symm)
    · have h' := (Manifold.Orientation.preservesAt_inr_comp_iff
        (ClosedOrientedManifold.sphere 2).orientation (ClosedOrientedManifold.sphere 2).orientation
        (ClosedOrientedManifold.sphere 2).orientation (S ∘ ρ) p).2
          ((hSo (ρ p) h).comp ((isUpright_polarTurn Real.pi).preserves p)
            ((hSl (ρ p) h).mdifferentiableAt (by simp))
            (ρ.contMDiff.mdifferentiableAt (by simp)))
      exact h'.congr_of_eventuallyEq
        (eventually_of_mem (((isOpen_farCap _).preimage ρ.continuous).mem_nhds h)
          fun q hq => (hκr q hq).symm)
  · have hn : ‖(Real.exp r : ℂ) * w‖ = Real.exp r := by
      rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le, mul_one]
    have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr
    have h2 : Real.exp r ≤ 3 / 2 := ((Real.lt_log_iff_exp_lt (by norm_num)).1 hr').le
    rw [hκl _ (equatorChart_zero_mem_farCap one_pos (by rwa [inv_one, hn])),
      hS1 _ (hn.symm ▸ h1), hKlog _ (hn.symm ▸ h2), hn, Real.log_exp, Complex.real_smul]
    refine congrArg (fun x => Sum.inl (equatorChart 0 x)) ?_
    push_cast
    field_simp
  · have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
    have hn : ‖(Real.exp (-r) : ℂ) * (-w⁻¹)‖ = Real.exp (-r) := by
      rw [norm_mul, norm_neg, norm_inv, hw, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, inv_one, mul_one]
    have h1 : 1 < Real.exp (-r) := Real.one_lt_exp_iff.2 (by linarith)
    have h2 : Real.exp (-r) ≤ 3 / 2 :=
      ((Real.lt_log_iff_exp_lt (by norm_num)).1 (by linarith)).le
    have hρp : ρ (equatorChart 0 ((Real.exp r : ℂ) * w)) =
        equatorChart 0 ((Real.exp (-r) : ℂ) * (-w⁻¹)) := by
      rw [hρdef, polarTurn_pi_zero,
        equatorChart_pi_eq (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero r)) hw0)]
      congr 1
      rw [Real.exp_neg, Complex.ofReal_inv, mul_inv]
      ring
    rw [hκr _ (hρp.symm ▸ equatorChart_zero_mem_farCap one_pos (by rwa [inv_one, hn])), hρp,
      hS1 _ (hn.symm ▸ h1), hKlog _ (hn.symm ▸ h2), hn, Real.log_exp, Complex.real_smul]
    refine congrArg (fun x => Sum.inr (equatorChart 0 x)) ?_
    push_cast
    field_simp
  · by_cases hp : p ∈ farCap 1
    · rw [hκl p hp] at h
      obtain rfl := Sum.inl_injective h
      exact (hScases p hp).imp id fun h => ⟨h.1, h.2.1⟩
    · by_cases hp' : ρ p ∈ farCap 1
      · rw [hκr p hp'] at h
        exact absurd h Sum.inr_ne_inl
      · obtain rfl : e = q := Sum.inl_injective (((if_neg hp).trans (if_neg hp')).symm.trans h)
        exact .inr ⟨fun h' => hp (hhalf h'), centre_notMem_farCap _⟩
  · by_cases hp : p ∈ farCap 1
    · rw [hκr _ ((hρρ p).symm ▸ hp), hρρ] at h
      obtain rfl := Sum.inr_injective h
      exact (hScases p hp).imp id fun h => ⟨h.1, h.2.1⟩
    · by_cases hp' : ρ p ∈ farCap 1
      · rw [hκl _ hp'] at h
        exact absurd h Sum.inl_ne_inr
      · refine absurd (((if_neg hp').trans (if_neg ?_)).symm.trans h) Sum.inl_ne_inr
        rwa [hρρ]

end FarTopology.ConformalBlocks

end
