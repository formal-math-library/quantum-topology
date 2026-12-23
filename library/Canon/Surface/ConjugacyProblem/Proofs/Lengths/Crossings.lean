/-
Crossings of a curve are bounded by the walls between a point and its translate.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Walls

/-!
# Crossings against displacements

Let a path of a simply connected covering be moved by one period by a deck transformation `g`,
let it meet every wall of a family over one set at most once and change sides there.  Then each
of its meetings in a period is with a wall which some power of `g` carries between any given
point and its translate by `g`, and different meetings give different walls.  So the crossings
of a curve with the set are no more than the walls between any point and its translate.

## Main results

* `NormalSurfaces.Conjugacy.exists_moveWall_mem_sepWalls`: the power for one meeting.
* `NormalSurfaces.Conjugacy.encard_times_le_sepWalls`: the bound.
-/

noncomputable section

open Set Filter Topology Canon

namespace NormalSurfaces.Conjugacy

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {F : TwoSidedFamily ι X E} [Finite ι]
  {γ : ℝ → E} {g : deckTransformations F.proj}

/-- Some power carries a wall met once, with a change of side, between a point off the sets and
its translate. -/
theorem exists_moveWall_mem_sepWalls (hγg : ∀ s, γ (s + 1) = g • γ s) {D : F.Wall} {t : ℝ}
    (htD : γ t ∈ D.1.2) (honce : ∀ s, γ s ∈ D.1.2 → s = t)
    (hflip : ∀ a b, a < t → t < b →
      F.configuration.side D (γ a) ≠ F.configuration.side D (γ b))
    {q : E} (hq : F.proj q ∉ ⋃ i, F.set i) :
    ∃ j : ℤ, moveWall (g ^ (-j)) D ∈ sepWalls F q (g • q) := by
  have hW : ∀ j : ℤ, j ≠ 0 → g ^ j • γ t ∉ D.1.2 := fun j hj h => hj <| by
    rw [← deckTransformations_apply_add_int g hγg] at h
    have := honce _ h
    exact_mod_cast (by linarith : (j : ℝ) = 0)
  obtain ⟨M, hM⟩ :=
    ((TwoSidedFamily.finite_setOf_side_ne g D htD hW (γ 0) q).image Int.natAbs).bddAbove
  set K : ℕ := max (M + 1) (⌈|t|⌉₊ + 1) with hK
  have hKt : |t| < (K : ℝ) := lt_of_le_of_lt (Nat.le_ceil |t|)
    (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hKt
  have hfar : ∀ j : ℤ, j.natAbs = K →
      F.configuration.side D (γ j) = F.configuration.side D (g ^ j • q) := fun j hj => by
    by_contra hne
    have hle := hM ⟨j, (show F.configuration.side D (g ^ j • γ 0) ≠ _ by
      rwa [← deckTransformations_apply_add_int g hγg, zero_add]), rfl⟩
    have : M + 1 ≤ K := le_max_left _ _
    omega
  have hne : F.configuration.side D (g ^ (-(K : ℤ)) • q) ≠
      F.configuration.side D (g ^ (K : ℤ) • q) := by
    rw [← hfar _ (by omega), ← hfar _ (by omega)]
    exact hflip _ _ (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, F.configuration.side D (g ^ j • q) ≠
      F.configuration.side D (g ^ (j + 1) • q) := by
    by_contra! h
    refine hne ?_
    suffices ∀ n : ℕ, F.configuration.side D (g ^ (-(K : ℤ)) • q) =
        F.configuration.side D (g ^ (-(K : ℤ) + n) • q) by
      rw [this (2 * K), show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring]
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, h, show -(K : ℤ) + n + 1 = -(K : ℤ) + (n + 1 : ℕ) by push_cast; ring]
  refine ⟨j, ?_⟩
  have hoff : ∀ k : ℤ, F.proj (g ^ k • q) ∉ ⋃ i, F.set i := fun k => by
    rwa [show F.proj (g ^ k • q) = F.proj q from (g ^ k).2 q]
  have := moveWall_mem_sepWalls (g ^ (-j)) (hoff j) (hoff (j + 1)) hj
  rwa [smul_smul, smul_smul, ← zpow_add, ← zpow_add, neg_add_cancel, neg_add_cancel_left,
    zpow_zero, zpow_one, one_smul] at this

/-- **Crossings against displacements.**  A path moved one period by `g` which meets each wall
once, changing sides, meets the set at no more times in a period than there are walls between a
point and its translate by `g`. -/
theorem encard_times_le_sepWalls (hγg : ∀ s, γ (s + 1) = g • γ s)
    (honce : ∀ (D : F.Wall) s t, γ s ∈ D.1.2 → γ t ∈ D.1.2 → s = t)
    (hflip : ∀ (D : F.Wall) a t b, γ t ∈ D.1.2 → a < t → t < b →
      F.configuration.side D (γ a) ≠ F.configuration.side D (γ b))
    {q : E} (hq : F.proj q ∉ ⋃ i, F.set i) (i : ι) :
    (Ico (0 : ℝ) 1 ∩ (fun s => F.proj (γ s)) ⁻¹' F.set i).encard ≤
      (sepWalls F q (g • q)).ncard := by
  have hwall : ∀ t ∈ Ico (0 : ℝ) 1 ∩ (fun s => F.proj (γ s)) ⁻¹' F.set i,
      ∃ D : F.Wall, γ t ∈ D.1.2 := fun t ht =>
    let ⟨D, _, hD⟩ := TwoSidedFamily.exists_wall (F := F) (y := γ t) (i := i) ht.2
    ⟨D, hD⟩
  rcases eq_empty_or_nonempty (Ico (0 : ℝ) 1 ∩ (fun s => F.proj (γ s)) ⁻¹' F.set i) with
    h0 | ⟨t₀, ht₀⟩
  · simp [h0]
  have : Nonempty F.Wall := ⟨(hwall t₀ ht₀).choose⟩
  choose! wall hwall using hwall
  have hpow : ∀ t ∈ Ico (0 : ℝ) 1 ∩ (fun s => F.proj (γ s)) ⁻¹' F.set i,
      ∃ j : ℤ, moveWall (g ^ (-j)) (wall t) ∈ sepWalls F q (g • q) := fun t ht =>
    exists_moveWall_mem_sepWalls hγg (hwall t ht) (fun s hs => honce _ s t hs (hwall t ht))
      (fun a b => hflip _ a t b (hwall t ht)) hq
  choose! pow hpow using hpow
  rw [(finite_sepWalls q (g • q)).cast_ncard_eq]
  refine encard_le_encard_of_injOn (f := fun t => moveWall (g ^ (-pow t)) (wall t)) hpow
    fun t ht u hu e => ?_
  have h1 := smul_mem_moveWall (g ^ (-pow t)) (hwall t ht)
  have h2 := smul_mem_moveWall (g ^ (-pow u)) (hwall u hu)
  rw [← deckTransformations_apply_add_int g hγg] at h1 h2
  have heq := honce _ _ _ (show γ _ ∈ (moveWall (g ^ (-pow u)) (wall u)).1.2 by
    rw [← show moveWall (g ^ (-pow t)) (wall t) = moveWall (g ^ (-pow u)) (wall u) from e]
    exact h1) h2
  have hint : ((pow t - pow u : ℤ) : ℝ) = t - u := by push_cast at heq ⊢; linarith
  have : |((pow t - pow u : ℤ) : ℝ)| < 1 := by
    rw [hint, abs_lt]
    constructor <;> linarith [ht.1.1, ht.1.2, hu.1.1, hu.1.2]
  have h0 : pow t - pow u = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [h0, Int.cast_zero] at hint
  linarith

end NormalSurfaces.Conjugacy

end
