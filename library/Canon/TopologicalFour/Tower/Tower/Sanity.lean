import Canon.TopologicalFour.Tower.DiscStage.Sanity
import Canon.TopologicalFour.Tower.Tower
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for towers

The first pieces of a further storey are as many as the plumbings below it, at least two for
every disc block; the attaching region lies in the tower; storeys that double their heights give
a convergent tower, storeys of bounded height do not.
-/

noncomputable section

namespace TopologicalFour.TowerSanity

open scoped Manifold ContDiff
open Set Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {N : ℕ∞}

/-- The first pieces of a storey are as many as the plumbings of the storey below. -/
theorem card_first_stage (T : Tower M N) (j : ℕ) (h : (j : ℕ∞) < N)
    (h' : ((j + 1 : ℕ) : ℕ∞) < N) :
    Nat.card ((T.storey (j + 1) h').Index 0) = (T.storey j h).plumbing.count := by
  rw [← Nat.card_congr (T.tip j h h'), Nat.card_fin]

/-- Every disc stage of a tower is plumbed at least twice. -/
theorem two_le_count (T : Tower M N) (j : ℕ) (h : (j : ℕ∞) < N) :
    2 ≤ (T.storey j h).plumbing.count := by
  let G := T.storey j h
  have hne : ∀ l : Fin (T.height j + 1), Nonempty (G.Index l) := by
    intro l
    induction l using Fin.induction with
    | zero => exact G.nonempty_index
    | succ l hl =>
      obtain ⟨i⟩ := hl
      exact ⟨G.child l ⟨i, ⟨0, G.genus_pos l i⟩, false⟩⟩
  obtain ⟨i⟩ := hne (Fin.last _)
  obtain ⟨⟨k, -, hk⟩, l, -, hl⟩ :=
    DiscStageSanity.exists_both_signs (T.isDiscStage j h) i
  have hkl : k ≠ l := fun e => hl (e ▸ hk)
  have hval : (k : ℕ) ≠ l := fun e => hkl (Fin.ext e)
  have h1 : (k : ℕ) < G.plumbing.count := k.isLt
  have h2 : (l : ℕ) < G.plumbing.count := l.isLt
  change 2 ≤ G.plumbing.count
  omega

/-- The attaching region lies in the tower. -/
theorem attachingRegion_subset (T : Tower M N) : T.attachingRegion ⊆ T.thickening := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨p, hp, rfl⟩ := hi
  refine mem_iUnion₂.2 ⟨0, T.pos, Or.inl ?_⟩
  have hpos : 0 < T.height 0 := T.one_le_height 0 T.pos
  exact mem_iUnion₂.2 ⟨⟨0, hpos⟩, i, p, ⟨mem_univ _, hp.2⟩, rfl⟩

/-- The storeys two apart are disjoint. -/
theorem disjoint_body (T : Tower M N) (j : ℕ) (h : (j : ℕ∞) < N)
    (h' : ((j + 2 : ℕ) : ℕ∞) < N) :
    Disjoint (T.storey j h).body (T.storey (j + 2) h').body :=
  (T.disjoint_storey j (j + 2) h h' le_rfl).mono subset_union_left subset_union_left

/-- **Example.**  Heights that double give a convergent tower. -/
theorem isConvergent_of_two_pow_le (T : Tower M ⊤) (h : ∀ j, 2 ^ j ≤ T.height j) :
    T.IsConvergent := by
  intro hs
  have h1 : ∀ j, (1 : ℝ) ≤ (T.height j : ℝ) / 2 ^ j := fun j => by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h j
  exact absurd (ge_of_tendsto' hs.tendsto_atTop_zero h1) (by norm_num)

/-- **Non-example.**  Bounded heights do not give a convergent tower. -/
theorem not_isConvergent_of_le (T : Tower M ⊤) (b : ℕ) (h : ∀ j, T.height j ≤ b) :
    ¬ T.IsConvergent := fun hc =>
  hc (Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => div_le_div_of_nonneg_right (Nat.cast_le.2 (h j)) (by positivity))
    ((summable_geometric_two.mul_left (b : ℝ)).congr fun j => by
      rw [one_div_pow, mul_one_div]))

/-- In a tower embedded with its compactification the closure is compact whenever the
compactification is. -/
theorem isCompact_closure (T : Tower M ⊤) (h : T.HasEndClosure)
    [CompactSpace (EndCompactification T.thickening)] : IsCompact (closure T.thickening) :=
  isCompact_iff_compactSpace.2 h.choose.compactSpace

/-- The caps of a capped tower have no curves. -/
theorem isEmpty_cap_curves {n : ℕ} (T : CappedTower M n) (k) :
    IsEmpty (Fin (T.cap k).genus × Bool) := by
  rw [T.genus_cap k]; infer_instance

/-- A cap misses the surfaces of a storey below the last one. -/
theorem disjoint_cap_body {n : ℕ} (T : CappedTower M (n + 1)) (k) (h : ((0 : ℕ) : ℕ∞) < (n + 1 + 1 : ℕ)) :
    Disjoint (T.cap k).block (T.storey 0 h).body :=
  (T.disjoint_cap_storey k 0 h n.succ_pos).mono_right subset_union_left

end TopologicalFour.TowerSanity

end
