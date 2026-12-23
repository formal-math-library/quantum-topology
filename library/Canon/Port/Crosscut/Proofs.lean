/-
Simultaneous straightening of finitely many crosscuts of the closed disc: proof.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Port.Crosscut.Statements
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Straightening crosscuts of the disc: proof

The crosscuts are arcs across the closed disc, a convex cell in which every chord runs through
the interior; the homeomorphism of the plane that straightens them restricts to the disc.

## Main results

* `Port.exists_straighten_discCrosscuts_proved`
-/

noncomputable section

open Set Metric

namespace Port

/-- A crosscut of the disc is an arc across the closed disc whose chord runs through the
interior. -/
theorem IsDiscCrosscut.isChordArc {γ : ℝ → ℂ} (h : IsDiscCrosscut γ) :
    Jordan.IsChordArc (closedBall (0 : ℂ) 1) (γ '' Icc 0 1) (γ 0) (γ 1) := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hl := sphere_subset_closedBall h.left_mem_sphere
  have hr := sphere_subset_closedBall h.right_mem_sphere
  have h01 : γ 0 ≠ γ 1 := fun he => zero_ne_one (α := ℝ)
    (h.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) he)
  refine ⟨⟨γ, h.continuousOn, h.injOn, rfl, rfl, rfl⟩, hl, hr, ?_, ?_, ?_,
    (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset hl hr h01⟩
  · exact hint ▸ Set.disjoint_left.1 sphere_disjoint_ball h.left_mem_sphere
  · exact hint ▸ Set.disjoint_left.1 sphere_disjoint_ball h.right_mem_sphere
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inr (Or.inl rfl)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inr rfl)
    exact Or.inl (hint ▸ h.mapsTo_ball ⟨h0, h1⟩)

/-- Finitely many crosscuts of the closed disc with pairwise disjoint interiors and pairwise
different pairs of ends are straightened by one homeomorphism of the disc.

Route: the Jordan–Schoenflies theorem, applied inductively to the halves of the disc cut by the
straightened crosscuts: `Jordan.exists_homeomorph_straighten_chords`, whose step is
`Jordan.exists_homeomorph_crosscut_of_convex` (from the Schoenflies theorem with a crosscut,
`Jordan.IsCut.exists_homeomorph_fix`); no departure. -/
theorem exists_straighten_discCrosscuts_proved {n : ℕ} (γ : Fin n → ℝ → ℂ)
    (hγ : ∀ i, IsDiscCrosscut (γ i))
    (hinterior : Pairwise fun i j ↦ Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (hends : Pairwise fun i j ↦ ({γ i 0, γ i 1} : Set ℂ) ≠ {γ j 0, γ j 1}) :
    ∃ G : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ i,
      Subtype.val '' (G '' (Subtype.val ⁻¹' openSegment ℝ (γ i 0) (γ i 1))) = γ i '' Ioo 0 1 := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hpart : ∀ i, γ i '' Icc 0 1 ∩ ball 0 1 = γ i '' Ioo 0 1 := by
    intro i
    refine Subset.antisymm ?_ (subset_inter (image_mono Ioo_subset_Icc_self)
      (hγ i).mapsTo_ball.image_subset)
    rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl⟩
    · rintro rfl
      exact Set.disjoint_left.1 sphere_disjoint_ball (hγ i).left_mem_sphere hb
    · rintro rfl
      exact Set.disjoint_left.1 sphere_disjoint_ball (hγ i).right_mem_sphere hb
  obtain ⟨g, hg, hgL⟩ := Jordan.exists_homeomorph_straighten_chords Finset.univ
    (fun i => γ i 0) (fun i => γ i 1) (A := closedBall (0 : ℂ) 1) (fun i => γ i '' Icc 0 1)
    (convex_closedBall _ _) (isCompact_closedBall _ _) (fun i _ => (hγ i).isChordArc)
    (fun i _ j _ hij z hz hzi hzj => Set.disjoint_left.1 (hinterior hij)
      ((hpart i).subset ⟨hzi, hint.subset hz⟩) ((hpart j).subset ⟨hzj, hint.subset hz⟩))
    (fun i _ j _ hij => hends hij)
  have hball : MapsTo g (ball 0 1) (ball 0 1) := hint ▸ Jordan.mapsTo_of_fix_compl g hg
  have hiff : ∀ z, z ∈ closedBall (0 : ℂ) 1 ↔ g z ∈ closedBall (0 : ℂ) 1 := fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact iff_of_true (ball_subset_closedBall hz) (ball_subset_closedBall (hball hz))
    · rw [hg z (hint ▸ hz)]
  refine ⟨g.subtype hiff, fun i => ?_⟩
  have hchord := (hγ i).isChordArc.chord
  rw [← hpart i, ← hgL i (Finset.mem_univ i)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨mem_image_of_mem g (openSegment_subset_segment _ _ _ hz),
      hball (hint ▸ hchord hz)⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      by_contra hz'
      rw [hg z (hint ▸ hz')] at hb
      exact hz' hb
    have hzo : z ∈ openSegment ℝ (γ i 0) (γ i 1) := by
      rw [← insert_endpoints_openSegment] at hz
      rcases hz with rfl | rfl | hz
      · exact (Set.disjoint_left.1 sphere_disjoint_ball (hγ i).left_mem_sphere hzb).elim
      · exact (Set.disjoint_left.1 sphere_disjoint_ball (hγ i).right_mem_sphere hzb).elim
      · exact hz
    exact ⟨_, ⟨⟨z, ball_subset_closedBall hzb⟩, hzo, rfl⟩, rfl⟩

end Port
