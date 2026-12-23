/-
The map which shrinks the two unit discs of a glueing to their centres.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleLagrangian

/-!
# Shrinking two discs to their centres

The end of the homotopy `FarTopology.ConformalBlocks.shrinkDiscs` sends two closed unit discs to
their centres and is otherwise a bijection onto the complement of the centres.  It is the map which
compares a surface without the two open unit discs with the surface which is punctured at the two
centres.

## Main definitions

* `FarTopology.ConformalBlocks.shrinkMap P Q`: the map.

## Main results

* `FarTopology.ConformalBlocks.shrinkMap_mem_centers_iff`: the centres come from the closed discs.
* `FarTopology.ConformalBlocks.injOn_shrinkMap`, `FarTopology.ConformalBlocks.surjective_shrinkMap`.
-/

open Set Function Metric Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- From the unit circle on the factor is positive. -/
theorem shrinkFactor_pos {w : ℂ} (h : 1 < ‖w‖) : 0 < shrinkFactor w := by
  rw [shrinkFactor, max_eq_left h.le, lt_max_iff, lt_min_iff]
  refine Or.inr ⟨one_pos, ?_⟩
  have : 2 / ‖w‖ < 2 := (div_lt_iff₀ (one_pos.trans h)).2 (by linarith)
  linarith

/-- The factor is not negative. -/
theorem shrinkFactor_nonneg (w : ℂ) : 0 ≤ shrinkFactor w :=
  le_max_left _ _

/-- The length of a shrunk point. -/
theorem norm_shrinkFactor_smul {w : ℂ} (h : 1 ≤ ‖w‖) :
    ‖shrinkFactor w • w‖ = min ‖w‖ (2 * ‖w‖ - 2) := by
  have hw : 0 < ‖w‖ := one_pos.trans_le h
  have h2 : 0 ≤ 2 - 2 / ‖w‖ := by
    have : 2 / ‖w‖ ≤ 2 := (div_le_iff₀ hw).2 (by linarith)
    linarith
  rw [norm_smul, Real.norm_of_nonneg (shrinkFactor_nonneg w), shrinkFactor, max_eq_left h,
    max_eq_right (le_min zero_le_one h2), min_mul_of_nonneg _ _ hw.le, one_mul]
  congr 1
  field_simp

/-- Outside the closed unit disc different points are shrunk to different points. -/
theorem injOn_shrinkFactor_smul : InjOn (fun w : ℂ => shrinkFactor w • w) {w | 1 < ‖w‖} := by
  intro w (hw : 1 < ‖w‖) w' (hw' : 1 < ‖w'‖) (h : shrinkFactor w • w = shrinkFactor w' • w')
  have hn := congrArg (‖·‖) h
  simp only [norm_shrinkFactor_smul hw.le, norm_shrinkFactor_smul hw'.le] at hn
  have he : ‖w‖ = ‖w'‖ := by
    rcases lt_trichotomy ‖w‖ ‖w'‖ with hlt | heq | hlt
    · exact absurd hn (ne_of_lt (lt_min ((min_le_left _ _).trans_lt hlt)
        ((min_le_right _ _).trans_lt (by linarith))))
    · exact heq
    · exact absurd hn (ne_of_gt (lt_min ((min_le_left _ _).trans_lt hlt)
        ((min_le_right _ _).trans_lt (by linarith))))
  have hs : shrinkFactor w = shrinkFactor w' := by simp [shrinkFactor, he]
  rw [← hs] at h
  exact smul_right_injective ℂ (shrinkFactor_pos hw).ne' h

/-- Every point but the centre is a shrunk one. -/
theorem exists_shrinkFactor_smul_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ w, 1 < ‖w‖ ∧ shrinkFactor w • w = z := by
  by_cases h : 2 ≤ ‖z‖
  · exact ⟨z, by linarith, by rw [shrinkFactor_of_two_le h, one_smul]⟩
  · refine ⟨openDisc z, ?_, shrinkFactor_smul_openDisc (mem_ball_zero_iff.2 (not_le.1 h)) hz⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [openDisc, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    linarith

variable {X : Type} (P Q : ℂ → X)

/-- The map which shrinks the closed unit discs of `P` and `Q` to their centres. -/
def shrinkMap (x : X) : X :=
  shrinkDiscs P Q (1, x)

variable {P Q}

theorem shrinkMap_left (hP : Injective P) (z : ℂ) :
    shrinkMap P Q (P z) = P (shrinkFactor z • z) := by
  simp [shrinkMap, shrinkDiscs_left hP]

theorem shrinkMap_right (hQ : Injective Q) (hd : Disjoint (range P) (range Q)) (z : ℂ) :
    shrinkMap P Q (Q z) = Q (shrinkFactor z • z) := by
  simp [shrinkMap, shrinkDiscs_right hQ hd]

/-- Outside the discs of radius `2` nothing moves. -/
theorem shrinkMap_of_far (hP : Injective P) (hQ : Injective Q) {x : X}
    (hx : x ∉ P '' ball 0 2 ∪ Q '' ball 0 2) : shrinkMap P Q x = x :=
  shrinkDiscs_of_far hP hQ 1 hx

/-- The map preserves the two planes and fixes the rest. -/
theorem shrinkMap_cases (hP : Injective P) (hQ : Injective Q) (hd : Disjoint (range P) (range Q))
    (x : X) :
    (∃ w, x = P w ∧ shrinkMap P Q x = P (shrinkFactor w • w)) ∨
      (∃ w, x = Q w ∧ shrinkMap P Q x = Q (shrinkFactor w • w)) ∨
        x ∉ range P ∧ x ∉ range Q ∧ shrinkMap P Q x = x := by
  by_cases h1 : x ∈ range P
  · obtain ⟨w, rfl⟩ := h1
    exact Or.inl ⟨w, rfl, shrinkMap_left hP w⟩
  by_cases h2 : x ∈ range Q
  · obtain ⟨w, rfl⟩ := h2
    exact Or.inr (Or.inl ⟨w, rfl, shrinkMap_right hQ hd w⟩)
  exact Or.inr (Or.inr ⟨h1, h2, shrinkMap_of_far hP hQ fun h =>
    h.elim (fun h => h1 (image_subset_range _ _ h)) fun h => h2 (image_subset_range _ _ h)⟩)

/-- The shrinking of a point vanishes exactly in the closed unit disc. -/
theorem shrinkFactor_smul_eq_zero_iff {w : ℂ} : shrinkFactor w • w = 0 ↔ ‖w‖ ≤ 1 := by
  refine ⟨fun h => not_lt.1 fun hw => ?_, fun h => by rw [shrinkFactor_of_le h, zero_smul]⟩
  rcases smul_eq_zero.1 h with h | h
  · exact (shrinkFactor_pos hw).ne' h
  · simp [h] at hw
    exact absurd hw (by norm_num)

/-- **The fibres of the centres** are the closed unit discs. -/
theorem shrinkMap_mem_centers_iff (hP : Injective P) (hQ : Injective Q)
    (hd : Disjoint (range P) (range Q)) {x : X} :
    shrinkMap P Q x ∈ ({P 0, Q 0} : Set X) ↔
      x ∈ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 := by
  constructor
  · intro h
    rcases shrinkMap_cases hP hQ hd x with ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨h1, h2, e⟩
    · rw [e] at h
      rcases h with h | h
      · exact Or.inl (mem_image_of_mem _
          (mem_closedBall_zero_iff.2 (shrinkFactor_smul_eq_zero_iff.1 (hP h))))
      · exact absurd ⟨0, h.symm⟩ (disjoint_left.1 hd ⟨_, rfl⟩)
    · rw [e] at h
      rcases h with h | h
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 hd ⟨0, h.symm⟩)
      · exact Or.inr (mem_image_of_mem _
          (mem_closedBall_zero_iff.2 (shrinkFactor_smul_eq_zero_iff.1 (hQ h))))
    · rw [e] at h
      rcases h with rfl | rfl
      exacts [absurd ⟨0, rfl⟩ h1, absurd ⟨0, rfl⟩ h2]
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [shrinkMap_left hP, shrinkFactor_smul_eq_zero_iff.2 (mem_closedBall_zero_iff.1 hw)]
      exact Or.inl rfl
    · rw [shrinkMap_right hQ hd, shrinkFactor_smul_eq_zero_iff.2 (mem_closedBall_zero_iff.1 hw)]
      exact Or.inr rfl

/-- **Off the closed unit discs the map is injective.** -/
theorem injOn_shrinkMap (hP : Injective P) (hQ : Injective Q) (hd : Disjoint (range P) (range Q)) :
    InjOn (shrinkMap P Q) (P '' closedBall 0 1 ∪ Q '' closedBall 0 1)ᶜ := by
  intro x hx y hy h
  have out : ∀ {R : ℂ → X} {w : ℂ}, R w ∉ R '' closedBall 0 1 → 1 < ‖w‖ := fun hw =>
    not_le.1 fun h' => hw (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h'))
  have hnot : ∀ {a b : X}, a ∈ range P → b ∈ range Q → a ≠ b := fun ha hb e =>
    disjoint_left.1 hd ha (e ▸ hb)
  rcases shrinkMap_cases hP hQ hd x with ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨h1, h2, e⟩ <;>
    rcases shrinkMap_cases hP hQ hd y with ⟨v, rfl, e'⟩ | ⟨v, rfl, e'⟩ | ⟨h1', h2', e'⟩ <;>
    rw [e, e'] at h
  · exact congrArg P (injOn_shrinkFactor_smul (out fun h => hx (Or.inl h))
      (out fun h => hy (Or.inl h)) (hP h))
  · exact absurd h (hnot ⟨_, rfl⟩ ⟨_, rfl⟩)
  · exact absurd ⟨_, h⟩ h1'
  · exact absurd h.symm (hnot ⟨_, rfl⟩ ⟨_, rfl⟩)
  · exact congrArg Q (injOn_shrinkFactor_smul (out fun h => hx (Or.inr h))
      (out fun h => hy (Or.inr h)) (hQ h))
  · exact absurd ⟨_, h⟩ h2'
  · exact absurd ⟨_, h.symm⟩ h1
  · exact absurd ⟨_, h.symm⟩ h2
  · exact h

/-- **Every point but the centres has a point off the open unit discs over it.** -/
theorem exists_shrinkMap_eq (hP : Injective P) (hQ : Injective Q)
    (hd : Disjoint (range P) (range Q)) {y : X} (hy : y ∉ ({P 0, Q 0} : Set X)) :
    ∃ x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1, shrinkMap P Q x = y := by
  suffices ∃ x, shrinkMap P Q x = y by
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, fun h => hy ((shrinkMap_mem_centers_iff hP hQ hd).2 h), rfl⟩
  by_cases h1 : y ∈ range P
  · obtain ⟨z, rfl⟩ := h1
    obtain ⟨w, -, e⟩ := exists_shrinkFactor_smul_eq (z := z) fun h => hy (Or.inl (congrArg P h))
    exact ⟨P w, (shrinkMap_left hP w).trans (congrArg P e)⟩
  by_cases h2 : y ∈ range Q
  · obtain ⟨z, rfl⟩ := h2
    obtain ⟨w, -, e⟩ := exists_shrinkFactor_smul_eq (z := z) fun h => hy (Or.inr (congrArg Q h))
    exact ⟨Q w, (shrinkMap_right hQ hd w).trans (congrArg Q e)⟩
  exact ⟨y, shrinkMap_of_far hP hQ fun h =>
    h.elim (fun h => h1 (image_subset_range _ _ h)) fun h => h2 (image_subset_range _ _ h)⟩

/-- The map is onto. -/
theorem surjective_shrinkMap (hP : Injective P) (hQ : Injective Q)
    (hd : Disjoint (range P) (range Q)) : Surjective (shrinkMap P Q) := fun y => by
  by_cases hy : y ∈ ({P 0, Q 0} : Set X)
  · rcases hy with rfl | rfl
    · exact ⟨P 0, by rw [shrinkMap_left hP, smul_zero]⟩
    · exact ⟨Q 0, by rw [shrinkMap_right hQ hd, smul_zero]⟩
  · obtain ⟨x, -, e⟩ := exists_shrinkMap_eq hP hQ hd hy
    exact ⟨x, e⟩

/-- The map is continuous for two disjoint open embeddings of the plane. -/
theorem continuous_shrinkMap [TopologicalSpace X] [T2Space X] (hP : IsOpenEmbedding P)
    (hQ : IsOpenEmbedding Q) (hd : Disjoint (range P) (range Q)) :
    Continuous (shrinkMap P Q) :=
  (continuous_shrinkDiscs hP hQ hd).comp (continuous_const.prodMk continuous_id)

end FarTopology.ConformalBlocks

end
