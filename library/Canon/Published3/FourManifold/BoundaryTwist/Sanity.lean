/-
Tests for boundary twists of Whitney discs.
-/
import Canon.Lemmas.ComplementaryLemmas.FourManifold.MirrorTurn
import Canon.Lemmas.Links3.FourManifold.FoldedDisc
import Canon.Published3.FourManifold.BoundaryTwist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for boundary twists of Whitney discs

* For every integer `j` and every depth there are boundary twists with `j` turns, in which the disc
  is turned round the surface in one direction or in the other.
* The number of turns is determined by the map, and the identity has no turns.
* A map that does nothing near the edge is no boundary twist with turns, even if it turns the normal
  planes of the disc at some depth: `ComplementaryLemmas.BoundaryTwist.doubleTurn` is such a map.
* A twisted Whitney disc has the same edge, near which the surface is still the plane of the model.
* The map that turns all normal planes of the disc is no boundary twist: it moves the surface.
* A map that jumps on the disc, one that folds it onto itself, and one that moves a point outside
  the interval are excluded.
-/

namespace Published3.FourManifold
namespace BoundaryTwistSanity

open Real Filter ComplementaryLemmas.BoundaryTwist
open scoped ContDiff Manifold Topology

variable {j j' : ℤ} {ε δ δ' : ℝ} {T : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ}

/-- There are boundary twists with any number of turns. -/
theorem isBoundaryTwist_radialTurn (hδ : 0 < δ) :
    IsBoundaryTwist j (1 / 4) δ (radialTurn (turnAngle j) δ) where
  isLocalDiffeomorphAt t r :=
    (radialTurnDiffeomorph (contDiff_turnAngle j) δ).isLocalDiffeomorph ((t, 0, 0), r)
  injOn := injOn_disc (radialTurnDiffeomorph (contDiff_turnAngle j) δ).injective
  eq_self z hz := by
    rcases le_abs'.1 hz with h | h
    · exact radialTurn_of_eq (k := 0) (by rw [turnAngle_of_le j h]; simp)
    · exact radialTurn_of_eq (k := j) (by rw [turnAngle_of_ge j h]; ring)
  eventually_eq_iff t := by
    have h : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0),
        z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hδ])
    filter_upwards [h] with z hz using radialTurn_eq_iff hz
  exists_edge_angle := ⟨turnAngle j, fun _ => 1, (contDiff_turnAngle j).continuous,
    turnAngle_of_le j le_rfl, by rw [turnAngle_of_ge j le_rfl],
    fun t => ⟨one_pos, hasDerivAt_radialTurn hδ _ t⟩⟩
  exists_angle := ⟨turnAngle j, (contDiff_turnAngle j).continuous, turnAngle_of_le j le_rfl,
    turnAngle_of_ge j le_rfl, fun _ _ _ _ => radialTurn_of_le hδ⟩

/-- The mirror image of such a twist turns the disc in the other direction round the surface, and
its normal planes in the same direction. -/
theorem isBoundaryTwist_mirrorTurn (hδ : 0 < δ) :
    IsBoundaryTwist j (1 / 4) δ (mirrorTurn (turnAngle j) δ) where
  isLocalDiffeomorphAt t r :=
    (mirrorTurnDiffeomorph (contDiff_turnAngle j) δ).isLocalDiffeomorph ((t, 0, 0), r)
  injOn := injOn_disc (mirrorTurnDiffeomorph (contDiff_turnAngle j) δ).injective
  eq_self z hz := by
    rcases le_abs'.1 hz with h | h
    · exact mirrorTurn_of_eq (k := 0) (by rw [turnAngle_of_le j h]; simp)
    · exact mirrorTurn_of_eq (k := j) (by rw [turnAngle_of_ge j h]; ring)
  eventually_eq_iff t := by
    have h : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0),
        z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hδ])
    filter_upwards [h] with z hz s u
    have h1 : ∀ w w' : (ℝ × ℝ × ℝ) × ℝ, reflect w = w' ↔ w = reflect w' := fun w w' =>
      ⟨fun h => by simp [← h, reflect], fun h => by simp [h, reflect]⟩
    have h2 : reflect ((s, u, 0), 0) = ((s, -u, 0), 0) := rfl
    rw [mirrorTurn, h1, h2, radialTurn_eq_iff (by simpa [reflect] using hz), h1]
    simp [reflect]
  exists_edge_angle := ⟨fun t => -turnAngle j t, fun _ => 1, (contDiff_turnAngle j).continuous.neg,
    neg_eq_zero.2 (turnAngle_of_le j le_rfl), by simp only [turnAngle_of_ge j le_rfl, abs_neg],
    fun t => ⟨one_pos, hasDerivAt_mirrorTurn hδ _ t⟩⟩
  exists_angle := ⟨turnAngle j, (contDiff_turnAngle j).continuous, turnAngle_of_le j le_rfl,
    turnAngle_of_ge j le_rfl, fun _ _ _ _ => mirrorTurn_of_le hδ⟩

/-- The number of turns is determined by the map. -/
theorem eq_of_isBoundaryTwist (h : IsBoundaryTwist j ε δ T) (h' : IsBoundaryTwist j' ε δ' T) :
    j = j' := by
  obtain ⟨α, hα, h0, h1, hT⟩ := h.exists_angle
  obtain ⟨β, hβ, h0', h1', hT'⟩ := h'.exists_angle
  have hangle : ∀ t, ∃ k : ℤ, α t - β t = 2 * π * k := fun t => by
    have h2 := (hT t 1 0 (min (-δ) (-δ')) (min_le_left _ _)).symm.trans
      (hT' t 1 0 _ (min_le_right _ _))
    simp only [mul_one, mul_zero, sub_zero, add_zero, Prod.mk.injEq, true_and, and_true] at h2
    exact Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj h2.1 h2.2)
  have hs : (Set.range fun t => α t - β t).Subsingleton :=
    (Set.countable_range fun k : ℤ => 2 * π * (k : ℝ)).isTotallyDisconnected _
      (by rintro _ ⟨t, rfl⟩; obtain ⟨k, hk⟩ := hangle t; exact ⟨k, hk.symm⟩)
      (isPreconnected_range (hα.sub hβ))
  have h2 := hs ⟨ε, rfl⟩ ⟨-ε, rfl⟩
  simp only [h0, h1, h0', h1', sub_zero] at h2
  have h3 : (j : ℝ) = j' := by
    have := pi_pos
    exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
  exact_mod_cast h3

/-- The identity is a boundary twist without turns only. -/
theorem isBoundaryTwist_id_iff : IsBoundaryTwist j ε δ id ↔ j = 0 := by
  have h : IsBoundaryTwist 0 ε δ id :=
    { isLocalDiffeomorphAt t r := (Diffeomorph.refl 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) _ ∞).isLocalDiffeomorph _
      injOn := injOn_disc Function.injective_id
      eq_self _ _ := rfl
      eventually_eq_iff _ := Eventually.of_forall fun _ _ _ => Iff.rfl
      exists_edge_angle := ⟨fun _ => 0, fun _ => 1, continuous_const, rfl, by simp,
        fun _ => ⟨one_pos, hasDerivAt_edge_of_eq (Eventually.of_forall fun _ => rfl)⟩⟩
      exists_angle := ⟨fun _ => 0, continuous_const, rfl, by simp, by simp⟩ }
  exact ⟨fun h' => eq_of_isBoundaryTwist h' h, fun h' => h' ▸ h⟩

/-- **Nothing at the edge, no twist.** If a boundary twist does nothing near the edge, then it has
no turns. -/
theorem eq_zero_of_eventually_eq (h : IsBoundaryTwist j ε δ T)
    (hT : ∀ t, ∀ᶠ z in 𝓝 ((t, 0, 0), 0), T z = z) : j = 0 := by
  obtain ⟨β, ρ, hβ, h0, h1, h2⟩ := h.exists_edge_angle
  have hangle : ∀ t, ∃ k : ℤ, k * (2 * π) = β t := fun t => by
    obtain ⟨hρ, h3, h4⟩ := h2 t
    obtain ⟨h5, h6⟩ := hasDerivAt_edge_of_eq (hT t)
    have h7 := h4.unique h6
    have h8 := h3.unique h5
    rw [cos_zero, mul_one] at h7
    rw [sin_zero, mul_zero, neg_zero, neg_eq_zero] at h8
    have h9 : sin (β t) = 0 := (mul_eq_zero.1 h8).resolve_left hρ.ne'
    refine (cos_eq_one_iff _).1 ?_
    rcases sin_eq_zero_iff_cos_eq.1 h9 with h10 | h10
    · exact h10
    · rw [h10] at h7
      linarith
  have hs : (Set.range β).Subsingleton :=
    (Set.countable_range fun k : ℤ => (k : ℝ) * (2 * π)).isTotallyDisconnected _
      (by rintro _ ⟨t, rfl⟩; obtain ⟨k, hk⟩ := hangle t; exact ⟨k, hk⟩) (isPreconnected_range hβ)
  rw [hs ⟨ε, rfl⟩ ⟨-ε, rfl⟩, h0, abs_zero, eq_comm, abs_eq_zero] at h1
  have := pi_pos
  exact_mod_cast (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- The turn after its mirror image does nothing near the edge and turns the normal planes of the
disc twice at some depth.  It is no boundary twist with two turns. -/
theorem not_isBoundaryTwist_doubleTurn (hδ : 0 < δ) :
    ¬ IsBoundaryTwist 2 (1 / 4) δ (doubleTurn (turnAngle 1) δ) := fun h =>
  absurd (eq_zero_of_eventually_eq h fun t => by
    have h1 : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0),
        z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hδ])
    exact h1.mono fun z => doubleTurn_of_lt) two_ne_zero

/-- **The twisted disc.**  If near a point of the edge the surface `F` is the plane of the model of
the Whitney disc `q`, then it is the plane of the model of the twisted disc, too. -/
theorem eventually_mem_iff {M : Type*} {q : (ℝ × ℝ × ℝ) × ℝ → M} {F : Set M}
    (h : IsBoundaryTwist j ε δ T) {t : ℝ}
    (hF : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0), q z ∈ F ↔ z.1.2.2 = 0 ∧ z.2 = 0) :
    ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0), q (T z) ∈ F ↔ z.1.2.2 = 0 ∧ z.2 = 0 := by
  have hfix : T ((t, 0, 0), 0) = ((t, 0, 0), 0) :=
    ((h.eventually_eq_iff t).self_of_nhds t 0).2 rfl
  have hT : Tendsto T (𝓝 ((t, 0, 0), 0)) (𝓝 ((t, 0, 0), 0)) := by
    simpa [ContinuousAt, hfix] using (h.isLocalDiffeomorphAt t 0).contMDiffAt.continuousAt
  filter_upwards [hT.eventually hF, h.eventually_eq_iff t] with z h1 h2
  have h3 : ∀ w : (ℝ × ℝ × ℝ) × ℝ, w.1.2.2 = 0 ∧ w.2 = 0 ↔ ∃ s u, w = ((s, u, 0), 0) := fun w =>
    ⟨fun hw => ⟨w.1.1, w.1.2.1, Prod.ext (Prod.ext rfl (Prod.ext rfl hw.1)) hw.2⟩,
      by rintro ⟨s, u, rfl⟩; exact ⟨rfl, rfl⟩⟩
  rw [h1, h3, h3]
  exact exists_congr fun s => exists_congr fun u => h2 s u

/-- The map that turns all normal planes moves the surface. -/
theorem not_isBoundaryTwist_normalTurn {α : ℝ → ℝ} {t : ℝ} (ht : sin (α t) ≠ 0) :
    ¬ IsBoundaryTwist j ε δ (normalTurn α) := by
  intro h
  have h1 : Tendsto (fun η : ℝ => (((t, η, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)) (𝓝[≠] 0)
      (𝓝 ((t, 0, 0), 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h2, hη⟩ := ((h1.eventually (h.eventually_eq_iff t)).and self_mem_nhdsWithin).exists
  have h3 := congrArg (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2) ((h2 t η).2 rfl)
  simp [normalTurn, planeTurn, ht] at h3
  exact hη h3

/-- A map that jumps on the disc is no boundary twist. -/
theorem not_isBoundaryTwist_jump [DecidableEq ((ℝ × ℝ × ℝ) × ℝ)] :
    ¬ IsBoundaryTwist 0 1 1 (Function.update id ((0, 0, 0), -1 / 2) ((0, 1, 0), -1 / 2)) := by
  intro h
  have h1 := continuousAt_update_same.1 (h.isLocalDiffeomorphAt 0 (-1 / 2)).contMDiffAt.continuousAt
  have h2 := tendsto_nhds_unique h1 (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  simp at h2

/-- A map that folds the disc onto itself is no boundary twist. -/
theorem not_isBoundaryTwist_folded : ¬ IsBoundaryTwist 0 1 1 foldedDisc := by
  intro h
  have h1 := h.injOn (show ((0, -1 / 4) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.2 ≤ 0} by norm_num)
    (show ((0, -3 / 4) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.2 ≤ 0} by norm_num) foldedDisc_eq
  norm_num at h1

/-- A map that turns the disc outside the interval is no boundary twist over the interval. -/
theorem not_isBoundaryTwist_outside :
    ¬ IsBoundaryTwist 0 1 1 (radialTurn (fun t => smoothTransition (t - 1)) 1) := by
  intro h
  have h1 := h.eq_self ((2, 1, 0), -1) (by norm_num)
  rw [radialTurn_of_le one_pos le_rfl, smoothTransition.one_of_one_le (by norm_num)] at h1
  have h2 := congrArg (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2) h1
  simp only [mul_one, mul_zero, add_zero] at h2
  exact (sin_pos_of_pos_of_le_one one_pos le_rfl).ne' h2

end BoundaryTwistSanity
end Published3.FourManifold
